import argparse
from collections import defaultdict
from pathlib import Path

import numpy as np
import torch
from common import settings, write_table
from scipy.spatial.distance import cdist
from scipy.special import logsumexp

from .angular import sphere_constant
from .data import observed, simulated
from .posterior import (
    WEIGHTS,
    coefficients,
    features,
    field_evidence,
    polynomial,
    probability,
    rule,
)
from .ratio import Ratio


def exact_points(groups, points):
    buckets = defaultdict(list)
    for g in groups:
        buckets[len(g["s"])].append(g)
    values = np.zeros(len(points))
    for n, gs in buckets.items():
        dist = torch.tensor(np.stack([cdist(g["s"], g["s"]) for g in gs]))
        response = torch.tensor(np.stack([g["r"] for g in gs]))
        rhs = torch.stack([response, torch.ones_like(response)], -1)
        for start in range(0, len(points), 64):
            sl = slice(start, start + 64)
            rho, lam = torch.tensor(np.exp(points[sl])).T
            t = np.sqrt(3) * dist / rho[:, None, None, None]
            cov = (1 + t) * torch.exp(-t) + lam[:, None, None, None] * torch.eye(
                n, dtype=t.dtype
            )
            L = torch.linalg.cholesky(cov)
            v, u = torch.linalg.solve_triangular(
                L, rhs.expand(len(rho), -1, -1, -1), upper=False
            ).unbind(-1)
            a = u.square().sum(-1)
            q = (v - u * ((v * u).sum(-1) / a)[..., None]).square().sum(-1)
            logdet = (
                2 * L.diagonal(dim1=-2, dim2=-1).log().sum(-1) + a.log() - np.log(n)
            )
            values[sl] += (
                (sphere_constant(n - 1) - 0.5 * logdet - 0.5 * (n - 1) * q.log())
                .sum(-1)
                .numpy()
            )
    return values


def compare(groups, methods, order, draw_count):
    batch = features(groups)
    x, y, wx, wy = rule(order)
    exact = field_evidence(groups, x, y).sum(0)
    ref = probability(exact, wx, wy)

    def tv(v):
        return 0.5 * abs(probability(v, wx, wy) - ref).sum()

    if "CAMEL" in methods:
        for k, c in coefficients(batch).items():
            yield "CAMEL", int(k.split("_")[1]), tv(polynomial(c.sum(0), x, y)), 0.0
    eta = np.stack(np.meshgrid(x, y, indexing="ij"), -1).reshape(-1, 2)
    for method, prefix in (("NRE-C", "R50C"), ("NRE-W", "R128")):
        if method not in methods:
            continue
        for path in sorted(WEIGHTS.glob(prefix + "_*.pt")):
            net = Ratio(torch.load(path, weights_only=True, map_location="cpu"), batch)
            yield (
                method,
                int(path.stem.split("_")[1]),
                tv(net.values(eta).reshape(ref.shape)),
                0.0,
            )
    if "BayesFlow" in methods:
        from .flow import create, draws

        logz = logsumexp(exact + np.log(wx)[:, None] + np.log(wy))
        for path in sorted(WEIGHTS.glob("BF60_*.npz")):
            seed = int(path.stem.split("_")[1])
            model = create(settings("weights/flow_normalization.json"), seed)
            with np.load(path) as a:
                model.set_weights([a[k] for k in a.files])
            points, logq = draws(model, batch, draw_count, seed)
            ratio = exact_points(groups, points) - logz - logq
            sample = -np.expm1(np.minimum(ratio, 0))
            yield (
                "BayesFlow",
                seed,
                sample.mean(),
                sample.std(ddof=1) / np.sqrt(draw_count),
            )


def main():
    p = argparse.ArgumentParser(
        description="Evaluate the fitted networks on common observed or simulated fields."
    )
    p.add_argument("--sample", choices=["observed", "simulated"], default="observed")
    p.add_argument(
        "--methods",
        nargs="+",
        choices=["CAMEL", "NRE-C", "NRE-W", "BayesFlow"],
        default=["CAMEL", "NRE-C", "NRE-W", "BayesFlow"],
    )
    p.add_argument(
        "--layouts", nargs="+", choices=["G0", "G1", "G2"], default=["G0", "G1", "G2"]
    )
    p.add_argument(
        "--truths", nargs="+", type=int, choices=range(24), default=range(24)
    )
    p.add_argument("--streams", nargs="+", type=int, choices=[0, 1], default=[0, 1])
    p.add_argument("--order", type=int, default=257)
    p.add_argument("--draws", type=int, default=32768)
    p.add_argument("--data", type=Path, default=Path("data"))
    p.add_argument("--output", type=Path)
    a = p.parse_args()
    if a.order < 16 or a.draws < 2:
        p.error("order must be at least 16 and draws at least 2")
    torch.set_num_threads(2)
    panels = (
        (("observed", None, None),)
        if a.sample == "observed"
        else ((l, t, s) for l in a.layouts for t in a.truths for s in a.streams)
    )
    rows = []
    for layout, truth, stream in panels:
        gs = (
            observed(a.data)
            if layout == "observed"
            else simulated(layout, truth, stream)
        )
        for method, seed, tv, mcse in compare(gs, a.methods, a.order, a.draws):
            rows.append(
                {
                    "method": method,
                    "seed": seed,
                    "layout": layout,
                    "truth": truth,
                    "stream": stream,
                    "tv": tv,
                    "MCSE": mcse,
                }
            )
    write_table(
        rows,
        a.output
        or Path("output")
        / (
            "comparison_real.csv"
            if a.sample == "observed"
            else "comparison_simulation.csv"
        ),
    )


if __name__ == "__main__":
    main()
