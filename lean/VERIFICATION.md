# Verification scope

Seventeen of the paper’s 19 labelled results are verified under their stated assumptions. The count treats each theorem as one result and excludes remarks. For the two Deep Sets results, Lean verifies the sharp parameter count given the scalar approximation theorem of Siegel et al. (Theorem 2), which enters as an explicit hypothesis. The polynomial bounded-weight construction and entropy bound used by the main theorem have independent Lean proofs. The separate joint bound on size, depth and log-weight in `lem:deep-sets-audit` has no standalone Lean proof.

| Manuscript result | Status | Lean declaration |
| --- | --- | --- |
| `thm:necessity` · Minimal Sufficiency for Coherent Modular Reanalysis | Verified | (i) [reconstruct_collection](CamelVerify/ModularReanalysis.lean#L51), (ii) [likelihood_reconstruction_iff](CamelVerify/ModularReanalysis.lean#L100), (iii) [merge_factor](CamelVerify/ModularReanalysis.lean#L111) |
| Appendix remark · Identification from a full-support hyperprior | Verified | [full_support_identification](CamelVerify/ModularReanalysis.lean#L125), [merge_factor](CamelVerify/ModularReanalysis.lean#L111) |
| `prop:linear-evidence-decoder` · Linear form of continuous additive reconstruction maps | Verified | [linear_reconstruction](CamelVerify/ModularReanalysis.lean#L152) |
| `lem:pairwise-pythagoras` | Verified | [pairwise_pythagoras](CamelVerify/Projection.lean#L122) |
| `thm:posterior-transfer` (i) | Verified | [gp_exact_shifted_bvm](CamelVerify/MaternBvM.lean#L69) |
| `thm:posterior-transfer` (ii) | Verified | [fitted_posterior_limit](CamelVerify/VerifiedLearnerPosterior.lean#L42) |
| `prop:score-discrepancy-shift` | Verified | [gp_exact_shifted_bvm](CamelVerify/MaternBvM.lean#L69) |
| `lem:gp-analytic` | Verified | [gp_analytic](CamelVerify/MaternRegularity.lean#L151) |
| `lem:chebyshev-tail` | Verified | [gp_chebyshev_tail](CamelVerify/MaternScoreTail.lean#L275) |
| `prop:gp-spectral-oracle` | Verified | [gp_spectral_oracle](CamelVerify/MaternScoreTail.lean#L394) |
| `thm:gp-zeta` | Verified | [gp_zeta](CamelVerify/MaternMoment.lean#L16) |
| `prop:learned-score-certificate` | Verified | [gp_certificate](CamelVerify/PhysicalCertificate.lean#L118) |
| `thm:clustered-oracle` | Verified | [covering_number_oracle](CamelVerify/ClusterExperiment.lean#L260) |
| `lem:coefficient-map` | Verified | [coefficient_map](CamelVerify/CoefficientMap.lean#L171) |
| `lem:bounded-weight-compilation` | Verified | [bounded_weight_compilation](CamelVerify/DeepSets.lean#L167) |
| `lem:deep-sets-audit` (sharp parameter count) | Verified (given Siegel et al., Theorem 2) | [physical_sharp_count](CamelVerify/SharpDeepSets.lean#L229) |
| `prop:deep-sets-approximation` | Verified (given Siegel et al., Theorem 2 for the sharp count) | [bounded_realization](CamelVerify/CountedPhysicalSieve.lean#L29), [parameterized_entropy](CamelVerify/SieveSensitivity.lean#L227), [physical_sharp_count](CamelVerify/SharpDeepSets.lean#L229) |
| `prop:deployment-centering` | Verified | [deployment_transfer](CamelVerify/Learning.lean#L109), [identities](CamelVerify/OracleCenter.lean#L30) |
| `lem:gaussian-transfer-tail` | Verified | [gp_gaussian_transfer_tail](CamelVerify/MaternTransfer.lean#L222) |
| `cor:deployment-coefficient-rate` | Verified | [coefficient_rate](CamelVerify/DeploymentCoefficientRate.lean#L14) |
| `cor:explicit-training-rate` | Verified | [physical_score_rate](CamelVerify/PhysicalTrainingRate.lean#L43) |


