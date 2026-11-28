import hashlib
import json
from dataclasses import dataclass

import numpy as np
from scipy.linalg import cho_solve

BOUNDS = np.log([[0.25, 4], [0.08, 0.8], [0.02, 0.5]])
TRUTH = np.log([1.0, 0.25, 0.10])
ROOT_SEED = 20261004
SIZES = (10, 30, 100, 300, 1000, 3000)
TRAIN = "improvement-01-final"
EVALUATE = "improvement-01-final-evaluation-sequence"


def seed(role, *ids):
    msg = json.dumps([ROOT_SEED, role, *ids], separators=(",", ":")).encode()
    return int.from_bytes(hashlib.sha256(msg).digest()[:8], "little") % 2**32


def rng(role, *ids):
    return np.random.default_rng(seed(role, *ids))


def uniform_parameters(gen, shape):
    return gen.uniform(BOUNDS[:, 0], BOUNDS[:, 1], size=(*shape, 3))


def layouts():
    return rng("layouts").uniform(size=(32, 48, 2))


def distances(s):
    return np.linalg.norm(s[..., :, None, :] - s[..., None, :, :], axis=-1)


def covariance(eta, dist):
    eta = np.asarray(eta, dtype=np.float64)
    a = np.sqrt(3) * dist / np.exp(eta[..., 1, None, None])
    r = (1 + a) * np.exp(-a)
    return np.exp(eta[..., 0, None, None]) * r + np.exp(
        eta[..., 2, None, None]
    ) * np.eye(dist.shape[-1])


def derivatives(eta, dist):
    u, rho, tau = np.exp(eta)
    a = np.sqrt(3) * dist / rho
    return np.array(
        [u * (1 + a) * np.exp(-a), u * a * a * np.exp(-a), tau * np.eye(len(dist))]
    )


def generate(s, count, role, *ids, truth=None):
    gen = rng(role, *ids)
    r = gen.integers(len(s), size=count)
    eta = (
        uniform_parameters(gen, (count,))
        if truth is None
        else np.tile(truth, (count, 1))
    )
    d = distances(s)
    y = np.empty((count, s.shape[1]), dtype=np.float64)
    for start in range(0, count, 256):
        sl = slice(start, start + 256)
        chol = np.linalg.cholesky(covariance(eta[sl], d[r[sl]]))
        y[sl] = np.einsum("bij,bj->bi", chol, gen.normal(size=y[sl].shape))
    return (r, y, eta)


@dataclass
class Panel:
    dist: np.ndarray
    counts: np.ndarray
    cross: np.ndarray

    @classmethod
    def from_groups(cls, s, r, y):
        counts = np.bincount(r, minlength=len(s))
        c = np.zeros((len(s), s.shape[1], s.shape[1]), dtype=np.float64)
        np.add.at(c, r, np.einsum("bi,bj->bij", y, y))
        return cls(distances(s), counts, c)

    @property
    def J(self):
        return int(self.counts.sum())

    def score(self, eta):
        out = np.zeros(3)
        for r in np.flatnonzero(self.counts):
            l = np.linalg.cholesky(covariance(eta, self.dist[r]))
            kc = cho_solve((l, True), self.cross[r])
            for a, dk in enumerate(derivatives(eta, self.dist[r])):
                kd = cho_solve((l, True), dk)
                out[a] += 0.5 * (np.trace(kd @ kc) - self.counts[r] * np.trace(kd))
        return out


def fisher(s, eta=TRUTH):
    information = np.zeros((3, 3))
    for d in distances(s):
        l = np.linalg.cholesky(covariance(eta, d))
        kd = np.array([cho_solve((l, True), a) for a in derivatives(eta, d)])
        information += 0.5 * np.einsum("aij,bji->ab", kd, kd) / len(s)
    eigenvalues, vectors = np.linalg.eigh(information)
    if np.any(eigenvalues <= 0):
        raise ValueError(
            "Fisher is not positive definite; eigenvalues are never floored"
        )
    w = vectors * np.sqrt(eigenvalues) @ vectors.T
    return (information, w)


def spectral_tensor(panel, axes):
    us, rhos, taus = map(np.exp, axes)
    out = np.zeros((len(us), len(rhos), len(taus)))
    for j, rho in enumerate(rhos):
        for r in np.flatnonzero(panel.counts):
            a = np.sqrt(3) * panel.dist[r] / rho
            ev, vec = np.linalg.eigh((1 + a) * np.exp(-a))
            cdiag = np.einsum("ik,ij,jk->k", vec, panel.cross[r], vec)
            eig = us[:, None, None] * ev[None, None, :] + taus[None, :, None]
            if np.any(eig <= 0):
                raise ValueError("Nonpositive covariance eigenvalue")
            out[:, j, :] -= 0.5 * (
                panel.counts[r] * np.log(eig).sum(-1) + (cdiag / eig).sum(-1)
            )
    return out
