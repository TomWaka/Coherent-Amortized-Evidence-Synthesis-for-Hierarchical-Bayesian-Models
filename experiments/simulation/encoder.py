import math
from collections.abc import Sequence

import torch
from torch import nn
from torch.nn import functional as F


def _mlp(input_dim: int, widths: Sequence[int], output_dim: int) -> nn.Sequential:
    layers: list[nn.Module] = []
    current = int(input_dim)
    for width_value in widths:
        width = int(width_value)
        layers.extend((nn.Linear(current, width), nn.GELU()))
        current = width
    layers.append(nn.Linear(current, int(output_dim)))
    return nn.Sequential(*layers)


class RelativeSelfAttentionBlock(nn.Module):
    def __init__(
        self, hidden_dim: int, heads: int, ff_dim: int, relative_bins: int
    ) -> None:
        super().__init__()
        if hidden_dim % heads:
            raise ValueError("hidden_dim must be divisible by heads")
        if relative_bins < 2:
            raise ValueError("relative_bins must be at least two")
        self.hidden_dim = int(hidden_dim)
        self.heads = int(heads)
        self.head_dim = hidden_dim // heads
        self.norm_attention = nn.LayerNorm(hidden_dim)
        self.qkv = nn.Linear(hidden_dim, 3 * hidden_dim)
        self.output = nn.Linear(hidden_dim, hidden_dim)
        self.relative_weights = nn.Parameter(torch.zeros(heads, relative_bins))
        centers = torch.linspace(0.0, math.sqrt(2.0), relative_bins)
        spacing = float(centers[1] - centers[0])
        self.register_buffer("relative_centers", centers, persistent=True)
        self.relative_log_inverse_width = nn.Parameter(
            torch.full((heads,), math.log(1.0 / max(spacing, 1e-06)))
        )
        self.norm_feed_forward = nn.LayerNorm(hidden_dim)
        self.feed_forward = nn.Sequential(
            nn.Linear(hidden_dim, ff_dim), nn.GELU(), nn.Linear(ff_dim, hidden_dim)
        )

    def _relative_bias(self, distances: torch.Tensor) -> torch.Tensor:
        centers = self.relative_centers.to(dtype=distances.dtype)
        radial = distances.unsqueeze(-1) - centers
        inverse_width = self.relative_log_inverse_width.exp().to(distances.dtype)
        radial = torch.exp(
            -0.5
            * radial.unsqueeze(1).square()
            * inverse_width[None, :, None, None, None].square()
        )
        return torch.einsum("bhnmk,hk->bhnm", radial, self.relative_weights)

    def forward(
        self, value: torch.Tensor, mask: torch.Tensor, pairwise_distances: torch.Tensor
    ) -> torch.Tensor:
        if pairwise_distances.shape != value.shape[:2] + (value.shape[1],):
            raise ValueError("pairwise distances must have shape (batch,n,n)")
        normalized = self.norm_attention(value)
        batch, locations = normalized.shape[:2]
        qkv = self.qkv(normalized).reshape(
            batch, locations, 3, self.heads, self.head_dim
        )
        query, key, content = qkv.unbind(dim=2)
        query = query.transpose(1, 2)
        key = key.transpose(1, 2)
        content = content.transpose(1, 2)
        scores = torch.matmul(query, key.transpose(-1, -2)) / math.sqrt(self.head_dim)
        scores = scores + self._relative_bias(pairwise_distances)
        scores = scores.masked_fill(~mask[:, None, None, :], -torch.inf)
        attention = F.softmax(scores, dim=-1)
        attended = (
            torch.matmul(attention, content)
            .transpose(1, 2)
            .reshape(batch, locations, self.hidden_dim)
        )
        updated = value + self.output(attended)
        updated = updated + self.feed_forward(self.norm_feed_forward(updated))
        return updated * mask.unsqueeze(-1).to(updated.dtype)


class SetTransformer(nn.Module):
    def __init__(
        self,
        *,
        token_dim: int,
        global_dim: int,
        output_dim: int,
        blocks: int,
        hidden_dim: int,
        heads: int,
        ff_dim: int,
        readout_widths: Sequence[int],
        relative_bins: int = 16,
    ) -> None:
        super().__init__()
        if blocks < 1 or not readout_widths:
            raise ValueError("blocks and readout widths must be nonempty")
        self.input_projection = nn.Linear(token_dim, hidden_dim)
        self.blocks = nn.ModuleList(
            RelativeSelfAttentionBlock(hidden_dim, heads, ff_dim, relative_bins)
            for _ in range(blocks)
        )
        self.pma_seed = nn.Parameter(torch.empty(1, 1, hidden_dim))
        nn.init.normal_(self.pma_seed, std=0.02)
        self.pma_query_norm = nn.LayerNorm(hidden_dim)
        self.pma_value_norm = nn.LayerNorm(hidden_dim)
        self.pma = nn.MultiheadAttention(hidden_dim, heads, batch_first=True)
        self.readout = _mlp(hidden_dim + global_dim, readout_widths, output_dim)
        self.token_dim = int(token_dim)
        self.global_dim = int(global_dim)
        self.output_dim = int(output_dim)

    def forward(
        self,
        tokens: torch.Tensor,
        mask: torch.Tensor,
        global_features: torch.Tensor,
        pairwise_distances: torch.Tensor | None = None,
    ) -> torch.Tensor:
        if tokens.ndim != 3 or tokens.shape[-1] != self.token_dim:
            raise ValueError("tokens must have shape (batch,locations,token_dim)")
        if mask.shape != tokens.shape[:2] or mask.dtype != torch.bool:
            raise ValueError("mask must be boolean with shape (batch,locations)")
        if global_features.shape != (tokens.shape[0], self.global_dim):
            raise ValueError("global_features have the wrong shape")
        if pairwise_distances is None:
            raise ValueError("full relative attention requires pairwise distances")
        value = self.input_projection(tokens)
        for block in self.blocks:
            value = block(value, mask, pairwise_distances)
        seed = self.pma_seed.expand(tokens.shape[0], -1, -1)
        pooled, _ = self.pma(
            self.pma_query_norm(seed),
            self.pma_value_norm(value),
            self.pma_value_norm(value),
            key_padding_mask=~mask,
            need_weights=False,
        )
        return self.readout(torch.cat((pooled[:, 0], global_features), dim=-1))
