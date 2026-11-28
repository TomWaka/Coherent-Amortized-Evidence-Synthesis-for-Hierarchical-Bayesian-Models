import hashlib
import json
from pathlib import Path
from urllib.request import urlopen

import numpy as np
import pandas as pd
from common import INPUTS, settings
from scipy.spatial.distance import cdist

from .angular import direction, kernel
from .geometry import UNITS, coordinates, thin

COMMIT = "17b7566e7daee00392204669c864c6de7315b9fe"
SUBSETS = {4: [4, 2, 5, 15], 8: [4, 2, 5, 15, 23, 8, 20, 17]}


def observed(folder):
    folder = Path(folder)
    folder.mkdir(exist_ok=True, parents=True)
    groups = []
    for field in settings("fields.json"):
        name = field["dataset"] + ".txt"
        path = folder / name
        if path.exists():
            data = path.read_bytes()
        else:
            url = (
                f"https://raw.githubusercontent.com/kwstat/agridat/{COMMIT}/data/{name}"
            )
            with urlopen(url, timeout=60) as response:
                data = response.read()
        if hashlib.sha256(data).hexdigest() != field["sha256"]:
            raise ValueError(f"Unexpected agridat file contents: {name}")
        if not path.exists():
            path.write_bytes(data)
        frame = pd.read_csv(path, sep=r"\s+", na_values=["NA", "."])
        spec = field["geometry"].copy()
        for key in ("special_gap_x", "special_gap_y"):
            if key in spec:
                spec[key] = {int(k): v for k, v in spec[key].items()}
        for key, value in spec.get("filter", {}).items():
            frame = frame[frame[key].astype(str) == str(value)]
        frame = frame[np.isfinite(frame[field["response"]])]
        y = frame[field["response"]].to_numpy(float)
        xy = coordinates(frame, spec)
        ids = np.array(
            [
                f"{int(r):05d}:{int(c):05d}"
                for r, c in zip(
                    frame[spec.get("row", "row")], frame[spec.get("col", "col")]
                )
            ]
        )
        ix = thin(xy, ids, 96)
        if len(ix) != field["n"] or np.any(y <= 0):
            raise ValueError(f"Unexpected retained observations for {name}")
        s = xy[ix] - xy[ix].mean(0)
        groups.append(
            {
                "id": field["field"],
                "dataset": field["dataset"],
                "s": s,
                "r": direction(y[ix], log=True),
                "y": y[ix],
                "plot_ids": ids[ix],
                "full_s": xy,
                "full_log_y": np.log(y),
                "plot_size": np.array(spec["spacing"]) * UNITS[spec["unit"]],
            }
        )
    return groups


def panel_rng(*parts):
    h = hashlib.sha256(
        json.dumps(["amortized_comparison_v11", "bayesflow_v14_final", *parts]).encode()
    )
    return np.random.default_rng(np.frombuffer(h.digest()[:16], dtype="<u4"))


def ablation_rng(role, truth, stream, group):
    label = "design" if role == "panel_design" else "innovation"
    key = [
        "design_augmentation_v8",
        "v9_fresh_cancellation_responses",
        label,
        truth,
        stream,
        group,
    ]
    digest = hashlib.sha256(json.dumps(key, separators=(",", ":")).encode()).digest()
    return np.random.default_rng(int.from_bytes(digest[:8], "little") % (2**63 - 1))


def simulated(tier, truth, stream, ablation=False):
    random_stream = ablation_rng if ablation else panel_rng
    filename = "ablation_layouts.npz" if ablation else "layouts.npz"
    with np.load(INPUTS / filename) as layouts:
        eta = layouts["truths"][truth]
        ids = layouts["base_ids"]
        groups = []
        for j in range(24):
            gen = random_stream("panel_design", truth, stream, j)
            gid = ids[gen.integers(len(ids))]
            variant = 0 if tier == "G0" else gen.integers(2)
            key = f"{tier}_{gid}_{variant}"
            s = layouts[key]
            base = layouts[f"G0_{gid}_0"]
            coords = s if tier == "G1" else base
            z = random_stream("innovations", truth, stream, j).normal(size=len(base))
            y = np.linalg.cholesky(kernel(cdist(coords, coords), eta)) @ z
            if tier != "G1":
                y = y[layouts[key + "_indices"]]
            groups.append({"s": s, "r": direction(y)})
    return groups
