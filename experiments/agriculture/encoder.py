import numpy as np
import torch
from scipy.spatial.distance import cdist
from torch import nn


class GeometryFeatures:
    def __init__(self, s, spec):
        self.s = np.asarray(s, dtype=float)
        n = len(s)
        self.n = n
        d = cdist(s, s)
        off = d.copy()
        np.fill_diagonal(off, np.inf)
        self.thresholds = np.sort(off, axis=1)[:, np.array(spec["neighbor_ranks"]) - 1]
        self.neighbors = off[None, :, :] <= self.thresholds.T[:, :, None] + 1e-10
        self.neighbor_weights = self.neighbors / self.neighbors.sum(-1, keepdims=True)
        self.ij = np.triu_indices(n, 1)
        pd = d[self.ij]
        edges = np.array([float(v) for v in spec["bin_edges"]])
        self.bin_id = np.searchsorted(edges, pd, side="right") - 1
        self.bin_weights = np.array([self.bin_id == b for b in range(12)], dtype=float)
        self.counts = self.bin_weights.sum(1)
        self.bin_weights /= np.maximum(self.counts[:, None], 1)
        self.coord = (self.s - self.s.mean(0)) / spec["L0"]
        widths = np.ptp(self.s, axis=0)
        if np.any(widths <= 0):
            raise ValueError("Two-dimensional extent required")
        self.global_static = np.r_[n, np.log(n), widths, np.log(widths[0] / widths[1])]
        self.distance_quantiles = (
            np.quantile(pd, [0.05, 0.25, 0.5, 0.75, 0.95]) / spec["L0"]
        )
        self.distances = self.thresholds / spec["L0"]

    def compute(self, r):
        r = np.asarray(r)
        one = r.ndim == 1
        if one:
            r = r[None]
        if r.shape[-1] != self.n:
            raise ValueError("geometry-response mismatch")
        t = np.sqrt(self.n) * r
        sq = (t[:, :, None] - t[:, None, :]) ** 2
        local = np.einsum("bij,kij->bik", sq, self.neighbor_weights)
        tok = np.concatenate(
            [
                t[:, :, None],
                t[:, :, None] ** 2,
                np.broadcast_to(self.coord, (len(t), self.n, 2)),
                np.broadcast_to(self.distances, (len(t), self.n, 4)),
                local,
            ],
            axis=-1,
        )
        semi = sq[:, self.ij[0], self.ij[1]] / 2 @ self.bin_weights.T
        glob = np.concatenate(
            [
                np.broadcast_to(self.global_static, (len(t), 5)),
                semi,
                np.broadcast_to(np.log1p(self.counts), (len(t), 12)),
                np.broadcast_to(self.distance_quantiles, (len(t), 5)),
            ],
            axis=1,
        )
        return (tok[0], glob[0]) if one else (tok, glob)


class SetBlock(nn.Module):
    def __init__(self, width, heads, ff):
        super().__init__()
        self.n1 = nn.LayerNorm(width)
        self.n2 = nn.LayerNorm(width)
        self.attn = nn.MultiheadAttention(width, heads, batch_first=True, dropout=0)
        self.ff = nn.Sequential(nn.Linear(width, ff), nn.GELU(), nn.Linear(ff, width))

    def forward(self, x, mask):
        q = self.n1(x)
        x = x + self.attn(q, q, q, key_padding_mask=~mask, need_weights=False)[0]
        return x + self.ff(self.n2(x))


class Encoder(nn.Module):
    def __init__(
        self, k, normalizers, width=192, heads=6, ff=384, blocks=3, strict_sign=True
    ):
        super().__init__()
        self.strict_sign = strict_sign
        self.k = k
        for name in ("token_mean", "token_scale", "group_mean", "group_scale"):
            self.register_buffer(
                name, torch.tensor(normalizers[name], dtype=torch.float32)
            )
        self.input = nn.Linear(12, width)
        self.blocks = nn.ModuleList([SetBlock(width, heads, ff) for _ in range(blocks)])
        self.seed = nn.Parameter(torch.zeros(1, 1, width))
        nn.init.normal_(self.seed, std=0.02)
        self.norm = nn.LayerNorm(width)
        self.pma = nn.MultiheadAttention(width, heads, batch_first=True, dropout=0)
        self.readout = nn.Sequential(
            nn.Linear(width + 34, ff), nn.GELU(), nn.Linear(ff, k)
        )
        nn.init.zeros_(self.readout[-1].weight)
        nn.init.zeros_(self.readout[-1].bias)

    def base(self, t, g, mask):
        x = self.input((t - self.token_mean) / self.token_scale)
        for b in self.blocks:
            x = b(x, mask)
        x = self.norm(x)
        pooled = self.pma(
            self.seed.expand(len(x), -1, -1),
            x,
            x,
            key_padding_mask=~mask,
            need_weights=False,
        )[0][:, 0]
        return self.readout(
            torch.cat([pooled, (g - self.group_mean) / self.group_scale], dim=-1)
        )

    def forward(self, t, g, mask):
        a = self.base(t, g, mask)
        if not self.strict_sign:
            return a
        flipped = t.clone()
        flipped[:, :, 0] = -flipped[:, :, 0]
        return 0.5 * (a + self.base(flipped, g, mask))
