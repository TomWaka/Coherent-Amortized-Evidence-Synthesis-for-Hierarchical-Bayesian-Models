import math
import os

os.environ.setdefault("KERAS_BACKEND", "torch")
import bayesflow as bf
import keras
import numpy as np
import torch

from .angular import BOUNDS

LOGIT_SCALE = math.pi / math.sqrt(3)


def v_to_eta(v):
    from scipy.special import expit

    e = BOUNDS[:, 0] + np.diff(BOUNDS, axis=1).ravel() * expit(
        np.asarray(v, dtype=np.float64) * LOGIT_SCALE
    )
    return e


class NestedSummary(bf.networks.SummaryNetwork):
    def __init__(self, normalizers, strict_sign=True, **kwargs):
        kwargs.pop("base_distribution", None)
        super().__init__(base_distribution=None, **kwargs)
        self.supports_masking = True
        self.normalizers = normalizers
        self.strict_sign = bool(strict_sign)
        self.group_encoder = bf.networks.SetTransformer(
            summary_dim=384,
            embed_dims=(192, 192, 192),
            num_heads=(6, 6, 6),
            dropout=0.0,
        )
        self.context_network = keras.Sequential(
            [
                keras.layers.Dense(256, activation="swish"),
                keras.layers.Dense(256, activation="swish"),
            ]
        )

    def build(self, input_shape):
        self.group_encoder.build((None, input_shape[-2], 46))
        self.context_network.build((None, 385))
        self.built = True

    def compute_output_shape(self, input_shape):
        return (input_shape[0], 256)

    def compute_mask(self, inputs, mask=None):
        return None

    def get_config(self):
        return super().get_config() | {
            "normalizers": self.normalizers,
            "strict_sign": self.strict_sign,
        }

    def _normalized(self, x):
        mean = torch.as_tensor(
            self.normalizers["token_mean"] + self.normalizers["group_mean"],
            dtype=x.dtype,
            device=x.device,
        )
        scale = torch.as_tensor(
            self.normalizers["token_scale"] + self.normalizers["group_scale"],
            dtype=x.dtype,
            device=x.device,
        )
        return (x - mean) / scale

    def encode_groups(self, x, mask, training=False):
        if x.ndim != 3 or x.shape[-1] != 46:
            raise ValueError("Expected valid-group point features")
        if torch.any(mask.sum(-1) < 2):
            raise ValueError("All-padded/invalid group reached group encoder")
        normalized = self._normalized(x)
        if self.strict_sign:
            flipped = x.clone()
            flipped[:, :, 0] = -flipped[:, :, 0]
            both = torch.cat([normalized, self._normalized(flipped)], 0)
            h = self.group_encoder(
                both, mask=torch.cat([mask, mask], 0), training=training
            )
            h = (h[: len(x)] + h[len(x) :]) * 0.5
        else:
            h = self.group_encoder(normalized, mask=mask, training=training)
        return h

    def from_sum(self, total, J, training=False):
        j = torch.as_tensor(J, dtype=total.dtype, device=total.device).reshape(-1, 1)
        if torch.any(j <= 0):
            raise ValueError("At least one field is required")
        return self.context_network(
            torch.cat([total / j, torch.log(j)], -1), training=training
        )

    def call(self, x, training=False, mask=None, attention_mask=None):
        if mask is None:
            raise ValueError("Nested point/group padding mask is mandatory")
        if x.ndim != 4 or mask.shape != x.shape[:-1]:
            raise ValueError("Nested features/mask shape mismatch")
        B, J, N, P = x.shape
        flat = x.reshape(B * J, N, P)
        m = mask.reshape(B * J, N).bool()
        valid = m.any(-1)
        h = self.encode_groups(flat[valid], m[valid], training=training)
        slots = torch.zeros((B * J, 384), device=h.device, dtype=h.dtype)
        slots = slots.index_copy(0, torch.nonzero(valid, as_tuple=True)[0], h)
        total = slots.reshape(B, J, 384).sum(1)
        counts = valid.reshape(B, J).sum(-1)
        return self.from_sum(total, counts, training=training)


def _create(normalizers, seed, device="cpu"):
    keras.utils.set_random_seed(int(seed))
    summary = NestedSummary(normalizers)
    flow = bf.networks.CouplingFlow(
        depth=6,
        transform="affine",
        base_distribution="normal",
        subnet_kwargs={"widths": (128, 128), "dropout": 0.0},
    )
    model = bf.approximators.ContinuousApproximator(
        inference_network=flow, summary_network=summary, standardize=None
    )
    model.build(
        {
            "inference_variables": (None, 2),
            "summary_variables": (None, 24, 96, 46),
            "summary_mask": (None, 24, 96),
        }
    )
    model.to(device)
    return model


def create(normalizers, seed, device="cpu"):
    with keras.device(device):
        return _create(normalizers, seed, device)


def draws(model, batch, count, seed):
    tokens, features, mask = batch
    data = torch.cat([tokens, features[:, None].expand(-1, 96, -1)], dim=-1)
    with torch.no_grad():
        h = model.summary_network.encode_groups(data, mask, False)
        context = model.summary_network.from_sum(
            h.sum(0, keepdim=True), [len(h)], False
        )
        native = model.inference_network.sample(
            (1, count),
            conditions=context[:, None, :].expand(1, count, -1),
            seed=keras.random.SeedGenerator(seed),
        )[0]
        log_q = (
            model.inference_network.log_prob(
                native, conditions=context.expand(count, -1)
            )
            .double()
            .numpy()
        )
    v = native.double().numpy()
    z = LOGIT_SCALE * v
    jacobian = (
        np.logaddexp(0, z)
        + np.logaddexp(0, -z)
        - np.log(np.ptp(BOUNDS, axis=1) * LOGIT_SCALE)
    ).sum(-1)
    return v_to_eta(v), log_q + jacobian
