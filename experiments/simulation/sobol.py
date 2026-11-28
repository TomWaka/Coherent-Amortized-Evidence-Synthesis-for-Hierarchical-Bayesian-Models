import argparse
import gzip
import json
from pathlib import Path

import numpy as np
import torch
from common import INPUTS, write_table
from numpy.polynomial.chebyshev import chebval3d
from scipy.special import logsumexp, ndtri
from scipy.stats import chi2, multivariate_normal, multivariate_t, qmc

from .evaluate import shift_prediction, standard_polynomial
from .model import BOUNDS, EVALUATE, SIZES, TRUTH, Panel, fisher, generate, layouts


class Likelihood:
    def __init__(self, panel, device):
        active = panel.counts > 0
        self.dist = torch.as_tensor(panel.dist[active], device=device)
        self.cross = torch.as_tensor(panel.cross[active], device=device)
        self.count = torch.as_tensor(panel.counts[active], device=device)
        self.eye = torch.eye(self.dist.shape[-1], device=device, dtype=torch.float64)

    def __call__(self, points):
        values = []
        for e in torch.as_tensor(points, device=self.dist.device).split(64):
            u, rho, tau = e.exp().T
            d = np.sqrt(3) * self.dist / rho[:, None, None, None]
            cov = (
                u[:, None, None, None] * (1 + d) * torch.exp(-d)
                + tau[:, None, None, None] * self.eye
            )
            L = torch.linalg.cholesky(cov)
            solved = torch.cholesky_solve(self.cross.expand(len(e), -1, -1, -1), L)
            v = self.count * L.diagonal(dim1=-2, dim2=-1).log().sum(
                -1
            ) + 0.5 * solved.diagonal(dim1=-2, dim2=-1).sum(-1)
            values.append(-v.sum(-1).cpu().numpy())
        return np.concatenate(values)


def sample(components, power, seed):
    u = qmc.Sobol(5, scramble=True, seed=seed).random_base2(power)
    eps = np.finfo(float).eps
    u = np.clip(u, eps, 1 - eps)
    which = np.searchsorted(
        np.cumsum([c["weight"] for c in components]), u[:, 0], side="right"
    )
    x = np.empty((len(u), 3))
    for i, c in enumerate(components):
        selected = u[which == i]
        if c["kind"] == "uniform":
            x[which == i] = BOUNDS[:, 0] + selected[:, 1:4] * np.ptp(BOUNDS, axis=1)
        else:
            z = ndtri(selected[:, 1:4])
            if c["kind"] == "t":
                z /= np.sqrt(chi2.ppf(selected[:, 4], c["df"]) / c["df"])[:, None]
            x[which == i] = c["mean"] + z @ np.linalg.cholesky(c["cov"]).T
    inside = np.all((x >= BOUNDS[:, 0]) & (x <= BOUNDS[:, 1]), axis=1)
    logs = []
    for c in components:
        if c["kind"] == "uniform":
            v = np.where(inside, -np.log(np.ptp(BOUNDS, axis=1)).sum(), -np.inf)
        elif c["kind"] == "gaussian":
            v = multivariate_normal.logpdf(x, c["mean"], c["cov"])
        else:
            v = multivariate_t.logpdf(x, c["mean"], c["cov"], c["df"])
        logs.append(np.log(c["weight"]) + v)
    return x, inside, logsumexp(logs, axis=0)


def integrate(rule, likelihood, polynomial, center, cov, sqrt_info, J):
    rows = []
    for seed in rule["seeds"]:
        x, inside, proposal = sample(rule["proposal"], rule["power"], seed)
        exact = np.full(len(x), -np.inf)
        exact[inside] = likelihood(x[inside])
        pe = np.exp(exact - proposal - logsumexp(exact - proposal))
        pg = np.exp(multivariate_normal.logpdf(x, center, cov) - proposal) / len(x)
        if polynomial is None:
            rows.append([0.5 * abs(pe - pg).sum()])
        else:
            learned = np.full(len(x), -np.inf)
            t = 2 * (x[inside] - BOUNDS[:, 0]) / np.ptp(BOUNDS, axis=1) - 1
            learned[inside] = chebval3d(*t.T, polynomial)
            pl = np.exp(learned - proposal - logsumexp(learned - proposal))
            rows.append(
                [
                    0.5 * abs(pl - pe).sum(),
                    0.5 * abs(pl - pg).sum(),
                    np.sqrt(J) * np.linalg.norm(sqrt_info @ (pl @ x - center)),
                ]
            )
    return np.mean(rows, axis=0)


def main():
    p = argparse.ArgumentParser(
        description="Replay the published scrambled Sobol integrations."
    )
    p.add_argument("--groups", nargs="+", type=int, choices=SIZES, default=SIZES)
    p.add_argument(
        "--sequences", nargs="+", type=int, choices=range(40), default=range(40)
    )
    p.add_argument("--fits", nargs="+", type=int, choices=range(3), default=range(3))
    p.add_argument("--device", default="cuda" if torch.cuda.is_available() else "cpu")
    p.add_argument("--output", type=Path, default=Path("output/gaussian.csv"))
    a = p.parse_args()
    torch.set_num_threads(2)
    s = layouts()
    info, root = fisher(s)
    bank = np.load(INPUTS / "gaussian_coefficients.npz")["coefficients"]
    with gzip.open(INPUTS / "sobol_rules.json.gz", "rt") as f:
        rules = json.load(f)
    rows = []
    for seq in a.sequences:
        ids, y, _ = generate(s, 3000, EVALUATE, seq, truth=TRUTH)
        for J in a.groups:
            panel = Panel.from_groups(s, ids[:J], y[:J])
            score = panel.score(TRUTH)
            cov = np.linalg.inv(info) / J
            center = TRUTH + cov @ score
            case = rules[f"{J}/{seq}"]
            likelihood = Likelihood(panel, a.device)
            (d_eg,) = integrate(case["exact"], likelihood, None, center, cov, root, J)
            for fit in a.fits:
                for i, arm in enumerate(("dependent", "fixed")):
                    if J != 1000 or i == 0:
                        poly = standard_polynomial(bank[SIZES.index(J), seq, i, fit])
                        le, lg, err = integrate(
                            case[f"{arm}-fit{fit}"],
                            likelihood,
                            poly,
                            center,
                            cov,
                            root,
                            J,
                        )
                        shift = shift_prediction(poly, score, info, J)
                    rows.append(
                        {
                            "J": J,
                            "sequence": seq,
                            "arm": arm,
                            "fit_id": fit,
                            "d_EG": d_eg,
                            "d_LE": le,
                            "d_LG": lg,
                            "e_mu": err,
                            "shift": shift,
                        }
                    )
    write_table(rows, a.output)


if __name__ == "__main__":
    main()
