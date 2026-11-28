import argparse
import math
import os
from pathlib import Path

import torch
from common import settings

from .bank import Catalogue, generate_bank, pair_objective, precision, torch_basis
from .encoder import SetTransformer
from .model import SIZES, TRAIN, layouts, rng, seed


def network():
    return SetTransformer(
        token_dim=12,
        global_dim=28,
        output_dim=511,
        blocks=3,
        hidden_dim=192,
        heads=6,
        ff_dim=384,
        readout_widths=[960, 960],
    )


def fit(cat, J, replicate, folder):
    count = 2000 * J
    updates = max(math.ceil(20 * count / 256), 30000)
    warmup = math.ceil(0.05115089514066496 * updates)
    label = f"J{J}-fit{replicate}"
    calibration = settings("gaussian_calibration.json")
    norm = calibration["normalization"]
    torch.manual_seed(seed("network-initialization", TRAIN, label))
    model = network().to(cat.device)
    optimizer = torch.optim.AdamW(
        [
            {
                "params": [p for p in model.parameters() if p.ndim >= 2],
                "weight_decay": 1e-4,
            },
            {
                "params": [p for p in model.parameters() if p.ndim < 2],
                "weight_decay": 0.0,
            },
        ],
        lr=0.001,
    )
    ids, y, _ = generate_bank(cat, count, TRAIN + "-training-data", label)
    val_ids, val_y, _ = generate_bank(cat, 10000, TRAIN + "-validation-data")
    validation = []
    for start in range(0, len(val_y), 64):
        group = torch.as_tensor(val_ids[start : start + 64], device=cat.device)
        response = torch.as_tensor(val_y[start : start + 64], device=cat.device)
        query, target = cat.pairs(
            group, response, 64, TRAIN + "-validation-queries", start
        )
        validation.append((query.cpu(), target.cpu()))

    def loss(group, response, query, target, scale):
        phi = torch_basis(query)
        prediction = cat.encode(model, group, response, norm)
        return pair_objective(prediction, phi[:, :, 0] - phi[:, :, 1], target, scale)

    best = math.inf
    checks = {math.ceil(i * updates / 10) for i in range(11)}
    folder.mkdir(exist_ok=True, parents=True)
    path = folder / f"{label}.pt"
    for step in range(updates + 1):
        if step in checks:
            model.eval()
            total = 0.0
            with torch.no_grad():
                for i, (query, target) in enumerate(validation):
                    block = slice(64 * i, 64 * (i + 1))
                    group = torch.as_tensor(val_ids[block], device=cat.device)
                    response = torch.as_tensor(val_y[block], device=cat.device)
                    total += (
                        len(group)
                        * loss(
                            group,
                            response,
                            query.to(cat.device),
                            target.to(cat.device),
                            1.0,
                        ).item()
                    )
            mse = total / len(val_y)
            if not math.isfinite(mse):
                raise ArithmeticError("Nonfinite validation loss")
            print(f"{label}  step={step}  validation_mse={mse:.6g}", flush=True)
            if mse < best:
                best = mse
                selected = {
                    k: v.detach().cpu().clone() for k, v in model.state_dict().items()
                }
        if step == updates:
            break
        model.train()
        rate = (
            0.001
            * min(1.0, (step + 1) / warmup)
            * (0.5 * (1 + math.cos(math.pi * step / updates)))
        )
        for group in optimizer.param_groups:
            group["lr"] = rate
        optimizer.zero_grad(set_to_none=True)
        batch = rng("minibatch-order", TRAIN, label, step).integers(count, size=256)
        for offset in range(0, 256, 64):
            ix = batch[offset : offset + 64]
            group = torch.as_tensor(ids[ix], device=cat.device)
            response = torch.as_tensor(y[ix], device=cat.device)
            query, target = cat.pairs(
                group,
                response,
                64,
                "loss-evaluation-points",
                TRAIN,
                label,
                step,
                offset,
            )
            (loss(group, response, query, target, calibration["s_pair"]) / 4).backward()
        torch.nn.utils.clip_grad_norm_(model.parameters(), 1.0, error_if_nonfinite=True)
        optimizer.step()
    tmp = path.with_suffix(".tmp")
    torch.save(selected, tmp)
    tmp.replace(path)


def main():
    p = argparse.ArgumentParser(description="Fit Gaussian-process CAMEL encoders.")
    p.add_argument("--groups", type=int, nargs="+", choices=SIZES, default=SIZES)
    p.add_argument("--fits", type=int, nargs="+", choices=range(3), default=range(3))
    p.add_argument("--device", default="cuda" if torch.cuda.is_available() else "cpu")
    p.add_argument("--output", type=Path, default=Path("output/weights"))
    a = p.parse_args()
    os.environ.setdefault("CUBLAS_WORKSPACE_CONFIG", ":4096:8")
    precision(a.device)
    cat = Catalogue(layouts(), a.device)
    for J in a.groups:
        for replicate in a.fits:
            fit(cat, J, replicate, a.output)


if __name__ == "__main__":
    main()
