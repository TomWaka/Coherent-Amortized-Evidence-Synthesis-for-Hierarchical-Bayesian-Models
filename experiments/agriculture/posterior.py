import numpy as np
import torch
from common import INPUTS, chebyshev_axis, settings
from scipy.interpolate import PchipInterpolator
from scipy.optimize import brentq
from scipy.special import logsumexp, roots_legendre

from .angular import BOUNDS, SpectralEvidence
from .encoder import Encoder, GeometryFeatures

WEIGHTS = INPUTS / "weights"


def features(groups):
    spec = settings("angular_features.json")
    tokens = np.zeros((len(groups), 96, 12), np.float32)
    global_features = np.empty((len(groups), 34), np.float32)
    mask = np.zeros(tokens.shape[:2], bool)
    for i, g in enumerate(groups):
        t, global_features[i] = GeometryFeatures(g["s"], spec).compute(g["r"])
        tokens[i, : len(t)] = t
        mask[i, : len(t)] = True
    return tuple(map(torch.from_numpy, (tokens, global_features, mask)))


def coefficients(batch, family="A"):
    result = {}
    for path in sorted(WEIGHTS.glob(f"{family}_*.pt")):
        state = torch.load(path, weights_only=True, map_location="cpu")
        norm = {
            k: state[k].numpy()
            for k in ("token_mean", "token_scale", "group_mean", "group_scale")
        }
        net = Encoder(440, norm).eval()
        net.load_state_dict(state)
        with torch.no_grad():
            result[path.stem] = net(*batch).double().numpy()
    return result


def rule(order):
    z, w = roots_legendre(order)
    axes = [(lo + hi) / 2 + (hi - lo) * z / 2 for lo, hi in BOUNDS]
    weights = [(hi - lo) * w / 2 for lo, hi in BOUNDS]
    return (*axes, *weights)


def field_evidence(groups, x, y):
    return np.stack([SpectralEvidence(g["s"], g["r"]).grid(x, y) for g in groups])


def polynomial(co, x, y):
    a = np.r_[0.0, co].reshape(21, 21)
    return chebyshev_axis(x, BOUNDS[0], 20) @ a @ chebyshev_axis(y, BOUNDS[1], 20).T


def probability(log_density, wx, wy):
    logs = log_density + np.log(wx)[:, None] + np.log(wy)
    return np.exp(logs - logsumexp(logs))


def quantiles(knots, marginal, bounds):
    x = np.r_[bounds[0], knots, bounds[1]]
    y = np.r_[marginal[0], marginal, marginal[-1]]
    with np.errstate(over="ignore"):
        cdf = PchipInterpolator(x, y).antiderivative()
    lo = cdf(x[0])
    total = cdf(x[-1]) - lo
    return np.exp(
        [
            brentq(lambda t, q=q: cdf(t) - lo - q * total, x[0], x[-1])
            for q in (0.025, 0.5, 0.975)
        ]
    )
