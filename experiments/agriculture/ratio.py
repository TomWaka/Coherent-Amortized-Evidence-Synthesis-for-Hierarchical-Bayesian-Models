import torch
from torch.nn.functional import linear

from .encoder import Encoder


class Ratio:
    def __init__(self, state, batch):
        prefix = "embedding_net_x.encoder."
        weights = {
            k.removeprefix(prefix): v for k, v in state.items() if k.startswith(prefix)
        }
        norm = {
            k: weights[k].numpy()
            for k in ("token_mean", "token_scale", "group_mean", "group_scale")
        }
        encoder = Encoder(440, norm).eval()
        encoder.readout[-1] = torch.nn.Identity()
        encoder.load_state_dict(weights)
        self.z = encoder(*batch).detach()
        self.mean = state["embedding_net_theta.0._mean"]
        self.std = state["embedding_net_theta.0._std"]
        self.state = state

    def layer(self, x, name):
        return linear(
            x,
            self.state["net." + name + ".weight"],
            self.state["net." + name + ".bias"],
        )

    @torch.no_grad()
    def values(self, eta):
        scores = []
        for theta in torch.as_tensor(eta, dtype=torch.float32).split(512):
            t = (theta - self.mean) / self.std
            z = self.z.expand(len(t), -1, -1)
            value = self.layer(
                torch.cat((t[:, None, :].expand(-1, len(self.z), -1), z), dim=-1),
                "initial_layer",
            )
            for block in range(2):
                prefix = f"blocks.{block}.linear_layers."
                h = self.layer(value.relu(), prefix + "0")
                value = value + self.layer(h.relu(), prefix + "1")
            scores.append(self.layer(value, "final_layer").double().sum(1).flatten())
        return torch.cat(scores).numpy()
