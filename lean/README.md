# CAMEL · Lean verification

Companion to *Coherent Amortized Evidence Synthesis for Hierarchical Bayesian Models* by Tomoya Wakayama and Sudipto Banerjee.

The main theorem proves that the exact and learned hyperposteriors approach one another in total variation and share the same Bernstein–von Mises Gaussian approximation. Part (ii) derives the required score bound for the specified Deep Sets learner with a measurable exact empirical risk minimizer and an exact auxiliary coefficient oracle. [Main proof](CamelVerify/VerifiedLearnerPosterior.lean#L42) · [Theorem index and verification scope](VERIFICATION.md)

## Reproduce the verification

With the Lean toolchain manager Elan installed, run these commands from the directory containing `lakefile.toml`.

```sh
lake exe cache get
lake build
lake env lean Axioms.lean
```

The project pins Lean 4.37.0-rc1 and Mathlib in [lean-toolchain](lean-toolchain) and [lake-manifest.json](lake-manifest.json). The 496 axiom checks report only `propext`, `Classical.choice` and `Quot.sound`. [Axiom checks](Axioms.lean)
