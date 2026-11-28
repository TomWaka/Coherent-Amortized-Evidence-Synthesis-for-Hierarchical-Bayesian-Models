import argparse
from pathlib import Path

import torch
from common import write_table

from .angular import BOUNDS, log_prior
from .data import simulated
from .fields import PRIORS
from .posterior import (
    coefficients,
    features,
    field_evidence,
    polynomial,
    probability,
    rule,
)


def main():
    p = argparse.ArgumentParser(
        description="Compare original-layout and design-augmented CAMEL fits."
    )
    p.add_argument(
        "--layouts", nargs="+", choices=["G0", "G1", "G2"], default=["G0", "G1", "G2"]
    )
    p.add_argument(
        "--truths", type=int, nargs="+", choices=range(16), default=range(16)
    )
    p.add_argument("--streams", type=int, nargs="+", choices=[0, 1], default=[0, 1])
    p.add_argument("--order", type=int, default=257)
    p.add_argument("--output", type=Path, default=Path("output/ablation.csv"))
    a = p.parse_args()
    if a.order < 16:
        p.error("order must be at least 16")
    torch.set_num_threads(2)
    x, y, wx, wy = rule(a.order)
    rows = []
    for layout in a.layouts:
        for truth in a.truths:
            for stream in a.streams:
                groups = simulated(layout, truth, stream, ablation=True)
                batch = features(groups)
                exact = field_evidence(groups, x, y).sum(0)
                co = coefficients(batch, "A") | coefficients(batch, "C")
                grids = {name: polynomial(c.sum(0), x, y) for name, c in co.items()}
                for prior in PRIORS:
                    lp = log_prior(x, y, BOUNDS, prior)
                    ref = probability(exact + lp, wx, wy)
                    for method, g in grids.items():
                        tv = 0.5 * abs(probability(g + lp, wx, wy) - ref).sum()
                        rows.append(
                            {
                                "layout": layout,
                                "truth": truth,
                                "stream": stream,
                                "method": method,
                                "prior": prior,
                                "tv": tv,
                            }
                        )
    write_table(rows, a.output)


if __name__ == "__main__":
    main()
