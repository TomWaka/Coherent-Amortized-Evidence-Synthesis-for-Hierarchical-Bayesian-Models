import json
from pathlib import Path

import numpy as np
import pandas as pd

INPUTS = Path(__file__).resolve().parent / "inputs"


def settings(name):
    return json.loads((INPUTS / name).read_text())


def write_table(rows, path):
    path = Path(path)
    path.parent.mkdir(parents=True, exist_ok=True)
    table = pd.DataFrame(rows)
    table.to_csv(path, index=False)
    return table


def chebyshev_axis(points, bounds, degree):
    x = 2 * (points - bounds[0]) / (bounds[1] - bounds[0]) - 1
    table = np.polynomial.chebyshev.chebvander(x, degree)
    table[:, 1:] *= np.sqrt(2)
    return table
