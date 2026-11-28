# Coherent Amortized Evidence Synthesis for Hierarchical Bayesian Models

Companion code for the paper by Tomoya Wakayama and Sudipto Banerjee.

## Experiments

The Python code covers the Gaussian simulation and the agricultural field analysis. To regenerate seven tables and two figures from the saved estimates, run the following from the repository root.

```sh
cd experiments
python3.13 -m venv .venv
source .venv/bin/activate
python -m pip install -r requirements.txt
python paper.py
```

The results are written to `experiments/output/paper/`. For commands to refit the Gaussian encoders, rerun the field analysis, or compare amortized methods, see the [experiment guide](experiments/README.md).

## Lean proofs

With Elan installed, run the following from the repository root to build the proofs and inspect their axiom dependencies.

```sh
cd lean
lake exe cache get
lake build
lake env lean Axioms.lean
```

The [theorem index](lean/VERIFICATION.md) maps the paper’s results to Lean declarations and states the assumptions and scope of verification.
