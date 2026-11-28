import argparse
from pathlib import Path

import numpy as np
import torch
from common import write_table
from scipy.linalg import eigh
from scipy.spatial.distance import cdist

from .angular import BOUNDS, contrasts, direction, log_prior
from .data import SUBSETS, observed
from .geometry import observed_T, target_design, utility_grid
from .posterior import (
    coefficients,
    features,
    field_evidence,
    polynomial,
    probability,
    quantiles,
    rule,
)

PRIORS = ("P0", "P_short", "P_long", "P_nugget")


def prediction(group, target, pairs, masses, x, y, draws, seed):
    gen = np.random.default_rng(seed)
    p = np.array([m.ravel() for m in masses.values()])
    proposal = p.mean(0)
    cells = gen.choice(len(proposal), size=draws, p=proposal / proposal.sum())
    rows, cols = np.unravel_index(cells, (len(x), len(y)))
    s = group["s"][target]
    h = contrasts(len(s))
    d = cdist(s, s)
    z = gen.normal(size=(draws, len(s) - 1))
    samples = np.empty(draws)
    for i in np.unique(rows):
        t = np.sqrt(3) * d / np.exp(x[i])
        val, u = eigh(h.T @ ((1 + t) * np.exp(-t)) @ h)
        sel = rows == i
        realization = (z[sel] * np.sqrt(val + np.exp(y[cols[sel], None]))) @ (h @ u).T
        samples[sel] = observed_T(realization, pairs)
    observation = observed_T(np.log(group["y"][target]), pairs)
    ix = np.argsort(samples)
    v = samples[ix]
    for name, raw_weights in zip(masses, p[:, cells] / proposal[cells]):
        w = raw_weights[ix] / raw_weights.sum()
        cdf = np.cumsum(w)
        lo, hi = v[np.searchsorted(cdf, [0.025, 0.975])]
        crps = w @ abs(v - observation) - np.sum(w * v * (2 * cdf - w - 1))
        yield {
            "field": group["id"],
            "method": name,
            "observed": observation,
            "lower": lo,
            "upper": hi,
            "covered": lo <= observation <= hi,
            "CRPS": crps,
        }


def analyze(groups, order, out, draws):
    x, y, wx, wy = rule(order)
    evidence = field_evidence(groups, x, y)
    codes = coefficients(features(groups))
    designs = [target_design(g["s"], g["plot_ids"]) for g in groups]
    utility = np.array(
        [
            utility_grid(g["s"][ix], pairs, x, y).ravel()
            for g, (ix, pairs) in zip(groups, designs)
        ]
    )
    sorted_utility = utility[0].argsort()
    cases = {
        "full": np.arange(24),
        **{f"J{j}": np.array(ids) - 1 for j, ids in SUBSETS.items()},
    }
    for i, g in enumerate(groups):
        cases["omit_" + g["id"]] = np.delete(np.arange(24), i)
    rows = []
    predict = []
    for case, ix in cases.items():
        omitted = int(case[-2:]) - 1 if case.startswith("omit_") else None
        exact = evidence[ix].sum(0)
        co = {
            k: (a.sum(0) - a[omitted] if omitted is not None else a[ix].sum(0))
            for k, a in codes.items()
        }
        values = {"exact": exact, **{k: polynomial(v, x, y) for k, v in co.items()}}
        for prior in PRIORS:
            lp = log_prior(x, y, BOUNDS, prior)
            masses = {k: probability(v + lp, wx, wy) for k, v in values.items()}
            reference = masses["exact"]
            for method, m in masses.items():
                error = utility @ (m - reference).ravel()
                rho = quantiles(x, m.sum(1) / wx, BOUNDS[0])
                lam = quantiles(y, m.sum(0) / wy, BOUNDS[1])
                cdf = m.ravel()[sorted_utility].cumsum()
                re = np.exp(
                    utility[
                        0, sorted_utility[np.searchsorted(cdf, [0.025, 0.5, 0.975])]
                    ]
                )
                rows.append(
                    {
                        "case": case,
                        "J": len(ix),
                        "prior": prior,
                        "method": method,
                        "tv": 0.5 * abs(m - reference).sum(),
                        "max_g_error": max(abs(error)),
                        "rho_lower": rho[0],
                        "rho": rho[1],
                        "rho_upper": rho[2],
                        "lam_lower": lam[0],
                        "lam": lam[1],
                        "lam_upper": lam[2],
                        "RE_lower": re[0],
                        "RE": re[1],
                        "RE_upper": re[2],
                        "mean_rho_log": m.sum(1) @ x,
                        "mean_rho_metres": m.sum(1) @ np.exp(x),
                    }
                )
            if omitted is not None and prior == "P0" and draws:
                predict.extend(
                    prediction(
                        groups[omitted],
                        *designs[omitted],
                        masses,
                        x,
                        y,
                        draws,
                        8400 + omitted,
                    )
                )
    raw = [dict(g, r=direction(g["y"])) for g in groups]
    mraw = probability(field_evidence(raw, x, y).sum(0), wx, wy)
    mlog = probability(evidence.sum(0), wx, wy)
    write_table(
        [
            {
                "tv": 0.5 * abs(mraw - mlog).sum(),
                "raw_rho": quantiles(x, mraw.sum(1) / wx, BOUNDS[0])[1],
                "raw_lambda": quantiles(y, mraw.sum(0) / wy, BOUNDS[1])[1],
            }
        ],
        out / "raw_yield.csv",
    )
    result = write_table(rows, out / "fields.csv")
    blocks = np.where(
        result.J == 24,
        "Full field set",
        np.where(result.J == 23, "Leave-one-field-out", "Nested field subsets"),
    )
    write_table(
        result.groupby(blocks, sort=False)[["tv", "max_g_error"]]
        .max()
        .rename_axis("analysis")
        .reset_index(),
        out / "field_reuse.csv",
    )
    if predict:
        write_table(predict, out / "prediction.csv")
    from .figures import overview, reuse

    overview(groups, out / "field_overview.pdf")
    reuse(result, out / "field_reuse.pdf")


def main():
    p = argparse.ArgumentParser(
        description="Evaluate the agricultural field reanalyses and leave-one-field-out predictions."
    )
    p.add_argument("--data", type=Path, default=Path("data"))
    p.add_argument("--output", type=Path, default=Path("output"))
    p.add_argument("--order", type=int, default=513)
    p.add_argument(
        "--draws",
        type=int,
        default=8192,
        help="Predictive draws per omitted field. Zero skips prediction.",
    )
    a = p.parse_args()
    if a.order < 16 or a.draws < 0:
        p.error("order must be at least 16 and draws nonnegative")
    torch.set_num_threads(2)
    analyze(observed(a.data), a.order, a.output, a.draws)


if __name__ == "__main__":
    main()
