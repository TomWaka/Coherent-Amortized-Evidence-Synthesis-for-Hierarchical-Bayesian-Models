import argparse
from pathlib import Path

import numpy as np
from common import INPUTS, chebyshev_axis, settings, write_table
from numpy.polynomial import chebyshev
from scipy.special import logsumexp, ndtr, roots_legendre
from scipy.stats import multivariate_normal

from .model import (
    BOUNDS,
    EVALUATE,
    SIZES,
    TRUTH,
    Panel,
    fisher,
    generate,
    layouts,
    spectral_tensor,
)


def quadrature(center, covariance, order):
    z, w = roots_legendre(order)
    axes, weights = [], []
    for (low, high), mu, sd in zip(BOUNDS, center, np.sqrt(np.diag(covariance))):
        cuts = np.unique(
            np.clip(
                np.r_[low, mu + sd * np.array([-8, -4, -2, 0, 2, 4, 8]), high],
                low,
                high,
            )
        )
        intervals = np.diff(cuts)[:, None] / 2
        axes.append(((cuts[1:] + cuts[:-1])[:, None] / 2 + intervals * z).ravel())
        weights.append((intervals * w).ravel())
    return axes, weights


def standard_polynomial(coef):
    scale = np.full(8, np.sqrt(2.0))
    scale[0] = 1.0
    return np.r_[0.0, coef].reshape(8, 8, 8) * np.einsum(
        "a,b,c->abc", scale, scale, scale
    )


def shift_prediction(polynomial, score, info, J):
    x0 = 2 * (TRUTH - BOUNDS[:, 0]) / np.ptp(BOUNDS, axis=1) - 1
    grad = (
        np.array(
            [
                chebyshev.chebval3d(*x0, chebyshev.chebder(polynomial, axis=i))
                for i in range(3)
            ]
        )
        * 2
        / np.ptp(BOUNDS, axis=1)
    )
    bias = (grad - score) / np.sqrt(J)
    return 2 * ndtr(0.5 * np.sqrt(bias @ np.linalg.solve(info, bias))) - 1


def distances(panel, info, sqrt_info, coefficients, order):
    score = panel.score(TRUTH)
    covariance = np.linalg.inv(info) / panel.J
    center = TRUTH + covariance @ score
    axes, weights = quadrature(center, covariance, order)
    logw = sum(
        np.log(w.reshape([-1 if i == k else 1 for i in range(3)]))
        for k, w in enumerate(weights)
    )

    def normalize(v):
        return np.exp(v + logw - logsumexp(v + logw))

    exact = normalize(spectral_tensor(panel, axes))
    grids = np.meshgrid(*axes, indexing="ij", sparse=True)
    delta = [g - c for g, c in zip(grids, center)]
    precision = info * panel.J
    quadratic = sum(
        precision[i, j] * delta[i] * delta[j] for i in range(3) for j in range(3)
    )
    gaussian = np.exp(
        logw
        - 0.5 * (quadratic + 3 * np.log(2 * np.pi) + np.linalg.slogdet(covariance)[1])
    )
    outside = 1 - multivariate_normal.cdf(
        BOUNDS[:, 1],
        mean=center,
        cov=covariance,
        lower_limit=BOUNDS[:, 0],
        rng=np.random.default_rng(1),
    )
    d_eg = 0.5 * (np.abs(exact - gaussian).sum() + outside)
    basis = [chebyshev_axis(x, bounds, 7) for x, bounds in zip(axes, BOUNDS)]
    for coef in coefficients:
        tensor = np.r_[0.0, coef].reshape(8, 8, 8)
        learned = normalize(
            np.einsum("ia,jb,kc,abc->ijk", *basis, tensor, optimize=True)
        )
        mean = np.array([(learned * g).sum() for g in grids])
        yield {
            "d_EG": d_eg,
            "d_LE": 0.5 * np.abs(learned - exact).sum(),
            "d_LG": 0.5 * (np.abs(learned - gaussian).sum() + outside),
            "e_mu": np.linalg.norm(sqrt_info @ (mean - center)) * np.sqrt(panel.J),
            "shift": shift_prediction(standard_polynomial(coef), score, info, panel.J),
        }


def encode(folder, J, ids, y):
    import torch

    from .bank import Catalogue
    from .train import network

    torch.set_num_threads(2)
    cat = Catalogue(layouts())
    norm = settings("gaussian_calibration.json")["normalization"]
    values = {}
    with torch.no_grad():
        for size in {J, 1000}:
            for fit in range(3):
                model = network().eval()
                model.load_state_dict(
                    torch.load(
                        folder / f"J{size}-fit{fit}.pt",
                        weights_only=True,
                        map_location="cpu",
                    )
                )
                pieces = [
                    cat.encode(
                        model,
                        torch.tensor(ids[i : i + 128]),
                        torch.tensor(y[i : i + 128]),
                        norm,
                    )
                    .double()
                    .numpy()
                    for i in range(0, J, 128)
                ]
                values[size, fit] = np.concatenate(pieces).sum(0)
    return [values[size, fit] for size in [J, 1000] for fit in range(3)]


def main():
    p = argparse.ArgumentParser(
        description="Integrate the Gaussian and CAMEL posteriors on the full parameter box."
    )
    p.add_argument("--groups", type=int, nargs="+", choices=SIZES, default=SIZES)
    p.add_argument(
        "--sequences", type=int, nargs="+", choices=range(40), default=range(40)
    )
    p.add_argument(
        "--weights", type=Path, help="Use newly trained encoders in this directory."
    )
    p.add_argument("--output", type=Path, default=Path("output/gaussian.csv"))
    a = p.parse_args()
    s = layouts()
    info, root = fisher(s)
    bank = (
        None
        if a.weights
        else np.load(INPUTS / "gaussian_coefficients.npz")["coefficients"]
    )
    rows = []
    for seq in a.sequences:
        ids, y, _ = generate(s, 3000, EVALUATE, seq, truth=TRUTH)
        for J in a.groups:
            panel = Panel.from_groups(s, ids[:J], y[:J])
            co = (
                encode(a.weights, J, ids[:J], y[:J])
                if a.weights
                else bank[SIZES.index(J), seq].reshape(6, 511)
            )
            prev = None
            for order in (8, 12, 16, 24):
                current = list(distances(panel, info, root, co, order))
                if prev and all(
                    abs(x[k] - y0[k]) < tol
                    for x, y0 in zip(current, prev)
                    for k, tol in [
                        ("d_EG", 0.001),
                        ("d_LE", 0.001),
                        ("d_LG", 0.001),
                        ("e_mu", 0.01),
                    ]
                ):
                    break
                prev = current
            else:
                raise ArithmeticError(
                    f"Quadrature did not converge for J={J}, sequence={seq}"
                )
            for k, res in enumerate(current):
                rows.append(
                    dict(
                        J=J,
                        arm=("dependent", "fixed")[k // 3],
                        sequence=seq,
                        fit_id=k % 3,
                        **res,
                    )
                )
    write_table(rows, a.output)


if __name__ == "__main__":
    main()
