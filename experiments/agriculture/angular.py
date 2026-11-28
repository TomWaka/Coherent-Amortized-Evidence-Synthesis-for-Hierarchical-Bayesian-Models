import numpy as np
from scipy.linalg import eigh
from scipy.spatial.distance import cdist
from scipy.special import gammaln, ndtr

BOUNDS = np.log([[0.5, 300.0], [0.02, 20.0]])


def contrasts(n: int) -> np.ndarray:
    if n < 3:
        raise ValueError("at least three observations required")
    h = np.zeros((n, n - 1), dtype=np.float64)
    for k in range(1, n):
        h[:k, k - 1] = 1 / np.sqrt(k * (k + 1))
        h[k, k - 1] = -k / np.sqrt(k * (k + 1))
    return h


def direction(x, *, log=False):
    x = np.asarray(x, dtype=np.float64)
    if x.ndim != 1 or len(x) < 3 or (not np.isfinite(x).all()):
        raise ValueError("finite one-dimensional response with n>=3 required")
    if log:
        if (x <= 0).any():
            raise ValueError("all observed raw yields must be positive")
        x = np.log(x)
    z = x - x.mean()
    norm = np.linalg.norm(z)
    if norm <= 32 * np.finfo(float).eps * max(np.linalg.norm(x), 1):
        raise ValueError("constant or numerically degenerate response")
    return z / norm


def validate_input(s, r):
    s, r = (np.asarray(s, dtype=np.float64), np.asarray(r, dtype=np.float64))
    if s.ndim != 2 or s.shape[1] != 2 or r.shape != (len(s),) or (len(s) < 3):
        raise ValueError("expected S[n,2], r[n], n>=3")
    if not np.isfinite(s).all() or not np.isfinite(r).all():
        raise ValueError("nonfinite observations")
    if abs(r.sum()) > 2e-10 or abs(r @ r - 1) > 2e-10:
        raise ValueError("response must be a centered unit direction")
    return (s, r)


def kernel(dist, eta, nu=1.5):
    eta = np.asarray(eta, dtype=np.float64)
    if eta.shape != (2,) or not np.isfinite(eta).all():
        raise ValueError("two finite log parameters required")
    rho, lam = np.exp(eta)
    if not np.isfinite([rho, lam]).all() or min(rho, lam) <= 0:
        raise ValueError("invalid covariance parameters")
    t = (np.sqrt(3) if nu == 1.5 else 1) * np.asarray(dist) / rho
    if nu not in (0.5, 1.5):
        raise ValueError("unsupported smoothness")
    cor = (1 + t) * np.exp(-t) if nu == 1.5 else np.exp(-t)
    return cor + lam * np.eye(len(dist))


def sphere_constant(d):
    return gammaln(d / 2) - np.log(2) - d / 2 * np.log(np.pi)


class SpectralEvidence:
    def __init__(self, s, r):
        self.s, self.r = validate_input(s, r)
        self.h = contrasts(len(r))
        self.w = self.h.T @ r
        self.dist = cdist(s, s)
        self.cache = {}

    def at_rho(self, log_rho):
        key = np.float64(log_rho).tobytes()
        if key not in self.cache:
            t = np.sqrt(3) * self.dist / np.exp(log_rho)
            a = self.h.T @ ((1 + t) * np.exp(-t)) @ self.h
            vals, u = eigh(a)
            self.cache[key] = (vals, (u.T @ self.w) ** 2)
        return self.cache[key]

    def grid(self, log_rho, log_lambda):
        out = np.empty((len(log_rho), len(log_lambda)))
        for i, x in enumerate(log_rho):
            vals, z2 = self.at_rho(x)
            den = vals[:, None] + np.exp(log_lambda)[None, :]
            if (den <= 0).any() or not np.isfinite(den).all():
                raise ArithmeticError("spectral covariance not positive definite")
            q = (z2[:, None] / den).sum(axis=0)
            out[i] = (
                sphere_constant(len(self.w))
                - 0.5 * np.log(den).sum(axis=0)
                - len(self.w) / 2 * np.log(q)
            )
        return out


def log_prior(x, y, bounds, prior="P0"):
    a = np.full((len(x), len(y)), -np.log(np.diff(bounds, axis=1)).sum())
    if prior == "P0":
        return a
    j, mu, sd = {
        "P_short": (0, np.log(5), 0.75),
        "P_long": (0, np.log(50), 0.75),
        "P_nugget": (1, np.log(3), 0.7),
    }[prior]
    z = np.asarray(x if j == 0 else y)
    lo, hi = bounds[j]
    lp = (
        -0.5 * ((z - mu) / sd) ** 2
        - np.log(sd * np.sqrt(2 * np.pi))
        - np.log(ndtr((hi - mu) / sd) - ndtr((lo - mu) / sd))
    )
    return a + np.log(hi - lo) + (lp[:, None] if j == 0 else lp[None, :])
