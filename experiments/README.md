# CAMEL experiments

Reproduction code for *Coherent Amortized Evidence Synthesis for Hierarchical Bayesian Models*.

## Setup

```sh
python3.13 -m venv .venv
source .venv/bin/activate
python -m pip install -r requirements.txt
```

For comparisons with BayesFlow, also run `python -m pip install -r requirements-bayesflow.txt`.

## Run

| Output | Command |
| --- | --- |
| Paper tables and figures from saved estimates | `python paper.py` |
| Gaussian simulation with the original Sobol integration | `python -m simulation.sobol --device cuda` |
| Gaussian simulation with CPU quadrature | `python -m simulation.evaluate` |
| Agricultural field analysis, figures and leave-one-field-out predictions | `python -m agriculture.fields` |
| Layout ablation | `python -m agriculture.ablation` |
| Amortized methods on observed fields | `python -m agriculture.compare --sample observed` |
| Amortized methods on simulated fields | `python -m agriculture.compare --sample simulated` |

Results are written to `output/`. The field analysis downloads the [pinned agridat data](https://github.com/kwstat/agridat/tree/17b7566e7daee00392204669c864c6de7315b9fe) into `data/` on first use.

## Refit the Gaussian encoders

```sh
python -m simulation.train --device cuda
python -m simulation.evaluate --weights output/weights
```
