import math

import numpy as np
import torch

from .model import BOUNDS, distances, rng, seed, uniform_parameters


def torch_basis(eta):
    bounds = torch.as_tensor(BOUNDS, dtype=eta.dtype, device=eta.device)
    x = 2 * (eta - bounds[:, 0]) / (bounds[:, 1] - bounds[:, 0]) - 1
    products = None
    for j, degree in enumerate((7, 7, 7)):
        ts = [torch.ones_like(x[..., j])]
        if degree:
            ts.append(x[..., j])
        for k in range(2, degree + 1):
            ts.append(2 * x[..., j] * ts[-1] - ts[-2])
        v = torch.stack([ts[0]] + [t * math.sqrt(2) for t in ts[1:]], dim=-1)
        products = (
            v
            if products is None
            else (products[..., :, None] * v[..., None, :]).flatten(-2)
        )
    return products[..., 1:]


class Catalogue:
    def __init__(self, locations, device="cpu"):
        self.s = np.array(locations)
        self.device = device
        self.n = locations.shape[1]
        dist = distances(locations)
        self.dist = torch.tensor(dist, device=device, dtype=torch.float64)
        self.bounds = torch.tensor(BOUNDS, device=device, dtype=torch.float64)
        self.eye = torch.eye(self.n, device=device, dtype=torch.float64)
        off = dist.copy()
        for d in off:
            np.fill_diagonal(d, np.inf)
        kth = np.sort(off, axis=-1)[:, :, [0, 1, 3, 7]]
        nw = off[:, None, :, :] <= kth.transpose(0, 2, 1)[:, :, :, None] + 1e-12
        nw = nw / nw.sum(-1, keepdims=True)
        coords = locations - locations.mean(1, keepdims=True)
        extents = np.ptp(locations, axis=1)
        gs = np.column_stack(
            [np.full(len(locations), self.n), extents, extents[:, 0] / extents[:, 1]]
        )
        ij = np.triu_indices(self.n, 1)
        edges = np.linspace(0, np.sqrt(2) + 1e-12, 13)
        bin_id = np.digitize(dist[:, ij[0], ij[1]], edges) - 1
        bw = np.zeros((len(locations), 12, self.n, self.n))
        count = np.zeros((len(locations), 12))
        for r in range(len(locations)):
            for b in range(12):
                use = bin_id[r] == b
                count[r, b] = use.sum()
                bw[r, b, ij[0][use], ij[1][use]] = 1 / max(use.sum(), 1)
        for name, value in {
            "nw": nw,
            "coords": coords,
            "kth": kth,
            "gs": gs,
            "bw": bw,
            "counts": count / len(ij[0]),
        }.items():
            setattr(self, name, torch.tensor(value, device=device, dtype=torch.float64))

    @torch.no_grad()
    def features(self, ids, y):
        sq = (y[:, :, None] - y[:, None, :]).square()
        local = torch.einsum("bij,bkij->bik", sq, self.nw[ids])
        tokens = torch.cat(
            [
                y[:, :, None],
                y.square()[:, :, None],
                self.coords[ids],
                self.kth[ids],
                local,
            ],
            -1,
        )
        semi = torch.einsum("bij,bkij->bk", sq / 2, self.bw[ids])
        group = torch.cat([self.gs[ids], semi, self.counts[ids]], -1)
        return (tokens.float(), group.float())

    @torch.no_grad()
    def exact(self, ids, y, eta, chunk=2048):
        if eta.dtype != torch.float64 or y.dtype != torch.float64:
            raise ValueError("Reference labels require float64")
        out = torch.empty(len(eta), device=self.device, dtype=torch.float64)
        for start in range(0, len(eta), chunk):
            sl = slice(start, start + chunk)
            e = eta[sl]
            a = math.sqrt(3) * self.dist[ids[sl]] / e[:, 1, None, None].exp()
            k = (
                e[:, 0, None, None].exp() * (1 + a) * (-a).exp()
                + e[:, 2, None, None].exp() * self.eye
            )
            l, info = torch.linalg.cholesky_ex(k)
            if torch.any(info):
                raise ArithmeticError("Covariance must be positive definite")
            v = torch.linalg.solve_triangular(l, y[sl, :, None], upper=False)[:, :, 0]
            out[sl] = (
                -0.5 * v.square().sum(-1)
                - l.diagonal(dim1=-2, dim2=-1).log().sum(-1)
                - self.n / 2 * math.log(2 * math.pi)
            )
        return out

    @torch.no_grad()
    def pairs(self, ids, y, q, role, *keys):
        gen = torch.Generator(device=self.device).manual_seed(seed(role, *keys))
        x = torch.cos(
            math.pi
            * torch.rand(
                (len(y), q, 2, 3),
                generator=gen,
                device=self.device,
                dtype=torch.float64,
            )
        )
        e = self.bounds[:, 0] + (x + 1) / 2 * (self.bounds[:, 1] - self.bounds[:, 0])
        vals = self.exact(
            ids[:, None, None].expand(-1, q, 2).reshape(-1),
            y[:, None, None, :].expand(-1, q, 2, -1).reshape(-1, self.n),
            e.reshape(-1, 3),
        )
        vals = vals.reshape(len(y), q, 2)
        return (e, vals[:, :, 0] - vals[:, :, 1])

    def encode(self, model, ids, y, normalization):
        t, g = self.features(ids, y)
        if normalization:
            t = (t - t.new_tensor(normalization["token_mean"])) / t.new_tensor(
                normalization["token_scale"]
            )
            g = (g - g.new_tensor(normalization["group_mean"])) / g.new_tensor(
                normalization["group_scale"]
            )
        mask = torch.ones(y.shape, device=self.device, dtype=torch.bool)
        return model(t, mask, g, self.dist[ids].float())


def precision(device):
    torch.set_num_threads(2)
    if device.startswith("cuda"):
        if not torch.cuda.is_available():
            raise RuntimeError("CUDA requested but unavailable")
        torch.backends.cuda.matmul.allow_tf32 = False
        torch.backends.cudnn.allow_tf32 = False
    torch.use_deterministic_algorithms(True)


@torch.no_grad()
def generate_bank(cat, count, role, *keys, chunk=2048):
    gen = rng(role, *keys)
    ids = gen.integers(len(cat.s), size=count)
    eta = uniform_parameters(gen, (count,))
    y = np.empty((count, cat.n), dtype=np.float64)
    for start in range(0, count, chunk):
        sl = slice(start, start + chunk)
        e = torch.tensor(eta[sl], device=cat.device)
        r = torch.tensor(ids[sl], device=cat.device)
        z = torch.tensor(gen.normal(size=y[sl].shape), device=cat.device)
        a = math.sqrt(3) * cat.dist[r] / e[:, 1, None, None].exp()
        k = (
            e[:, 0, None, None].exp() * (1 + a) * (-a).exp()
            + e[:, 2, None, None].exp() * cat.eye
        )
        l, info = torch.linalg.cholesky_ex(k)
        if torch.any(info):
            raise ArithmeticError("Simulation covariance must be positive definite")
        y[sl] = (l @ z[:, :, None])[:, :, 0].cpu().numpy()
    return (ids, y, eta)


def pair_objective(prediction, basis_difference, target, scale):
    residual = (
        torch.einsum("bk,bqk->bq", prediction.double(), basis_difference) - target
    ) / scale
    return residual.square().mean(1).mean()
