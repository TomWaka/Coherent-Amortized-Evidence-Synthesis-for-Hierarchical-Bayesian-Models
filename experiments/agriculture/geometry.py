import numpy as np
from scipy.spatial.distance import cdist

UNITS = {"metre": 1.0, "foot": 0.3048, "link": 0.201168}


def edges_centroids(count, width, gap=0, special=None):
    special = special or {}
    gaps = np.array([special.get(i, gap) for i in range(1, count)], dtype=float)
    if count < 1 or width <= 0 or (gaps < 0).any():
        raise ValueError("invalid edges")
    left = np.r_[0, np.cumsum(width + gaps)]
    return left + width / 2


def coordinates(frame, spec):
    nr, nc = spec["shape"]
    sx, sy = spec["spacing"]
    unit = UNITS[spec["unit"]]
    x = edges_centroids(nc, sx, spec.get("gap_x", 0), spec.get("special_gap_x")) * unit
    y = edges_centroids(nr, sy, spec.get("gap_y", 0), spec.get("special_gap_y")) * unit
    col = frame[spec.get("col", "col")].to_numpy(dtype=int) - spec.get("col_offset", 1)
    row = frame[spec.get("row", "row")].to_numpy(dtype=int) - spec.get("row_offset", 1)
    if (col < 0).any() or (row < 0).any() or (col >= nc).any() or (row >= nr).any():
        raise ValueError("unmapped raw plot indices")
    s = np.column_stack([x[col], y[row]])
    if len(np.unique(s, axis=0)) != len(s):
        raise ValueError("duplicate plot coordinates")
    return s


def thin(s, ids, limit):
    s = np.asarray(s)
    ids = np.asarray(ids)
    order = np.argsort(ids, kind="stable")
    s0 = s[order]
    n = len(s)
    if n <= limit:
        return order
    dist = cdist(s0, s0)
    selected = []
    for axis in range(2):
        for extreme in (np.argmin(s0[:, axis]), np.argmax(s0[:, axis])):
            if int(extreme) not in selected:
                selected.append(int(extreme))
    chosen = np.zeros(n, dtype=bool)
    chosen[selected] = True
    minimum = dist[:, selected].min(axis=1)
    while len(selected) < n:
        remaining = np.flatnonzero(~chosen)
        best = remaining[np.argmax(minimum[remaining])]
        selected.append(int(best))
        chosen[best] = True
        minimum = np.minimum(minimum, dist[:, best])
        remaining = np.flatnonzero(~chosen)
        if len(remaining):
            neighbor = remaining[np.argmin(dist[remaining, best])]
            selected.append(int(neighbor))
            chosen[neighbor] = True
            minimum = np.minimum(minimum, dist[:, neighbor])
    return order[np.array(selected[:limit])]


def target_design(s, ids):
    s = np.asarray(s, float)
    ids = np.asarray(ids, dtype=str)
    if len(np.unique(ids)) != len(ids) or not np.isfinite(s).all():
        raise ValueError("Nonunique IDs/nonfinite geometry")
    ix = np.arange(len(s))
    if len(ix) % 2:
        ix = ix[ids != max(ids)]
    pids = ids[ix]
    d = cdist(s[ix], s[ix])
    edges = []
    for i in range(len(ix)):
        for j in range(i):
            a, b = (i, j) if pids[i] < pids[j] else (j, i)
            edges.append((d[a, b], pids[a], pids[b], a, b))
    used = set()
    pairs = []
    for _, _, _, i, j in sorted(edges):
        if i not in used and j not in used:
            pairs.append((i, j))
            used.update((i, j))
    if len(used) != len(ix):
        raise ValueError("Incomplete matching")
    return (ix, np.array(pairs, dtype=int))


def utility_grid(s, pairs, x, y):
    s = np.asarray(s)
    n = len(s)
    d = cdist(s, s)
    p = np.asarray(pairs)
    lam = np.exp(y)
    t = np.sqrt(3) * d[None] / np.exp(x)[:, None, None]
    cor = (1 + t) * np.exp(-t)
    tr = n - cor.sum((1, 2)) / n
    a = np.sum(2 - 2 * cor[:, p[:, 0], p[:, 1]], axis=1)
    cr = 4 / (n * (n - 1)) * (tr[:, None] + (n - 1) * lam[None])
    pair = 4 / n**2 * (a[:, None] + n * lam[None])
    if min(cr.min(), pair.min()) <= 0:
        raise ArithmeticError("Invalid utility variance")
    return np.log(cr / pair)


def observed_T(response, pairs):
    r = np.asarray(response, float)
    one = r.ndim == 1
    r = np.atleast_2d(r)
    n = r.shape[1]
    p = np.asarray(pairs)
    a = 4 / (n * (n - 1)) * np.square(r - r.mean(1, keepdims=True)).sum(1)
    b = 4 / n**2 * np.square(r[:, p[:, 0]] - r[:, p[:, 1]]).sum(1)
    out = np.full(len(r), np.nan)
    ok = np.isfinite(a) & np.isfinite(b) & (a > 0) & (b > 0)
    out[ok] = np.log(a[ok] / b[ok])
    return float(out[0]) if one else out
