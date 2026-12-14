# Errata and deviations

The [manuscript](../CITATION.md#paper) and the TeX source used for the original comparison agree on the statements and numbering of all 12 results.

- Current manuscript PDF (SHA-256) `afea4bdff481f58f7974bb9f5444848a74fc50477bddcb3c3437bbf6b2723be4`
- TeX source used for the original comparison (SHA-256) `79a6d185ee8ff92cc38f543081de94b3514d1e686260bc065373962a45e5223f`

We count an erratum only for an assertion found false under the stated conventions. We group repeated choices into one deviation each, including interpretations, supplementary arguments and different proof routes. Editorial differences are omitted. No confirmed erratum affects Theorems 1.1–1.3. Their Lean proofs use `propext`, `Classical.choice` and `Quot.sound`.

| Source | Errata | Deviations |
|---|---:|---:|
| Singular solutions: four dimensions suffice | 0 | 13 |

## Singular solutions: four dimensions suffice

### Errata

No confirmed mathematical errata.

### Deviations

| # | Location | Choice | Lean declaration |
|---|---|---|---|
| 1 | Theorems 1.1 and 1.3, Proposition 3.1, Remark 4.3, Lemma 5.1 | Shared witnesses | `common_threshold_revised` |
| 2 | §1.1, Theorems 1.1–1.3 | Regularity and contact tests | `viscosity`, `exists_lipschitz_gradient` |
| 3 | Propositions 2.1 and 6.1 | Charts, coefficients and norms | `chart_metric`, `symbol_bounds`, `holder_patch` |
| 4 | Sections 2–5 | Maxima and representatives | `criterion`, `base_signs`, `model_signs` |
| 5 | Proposition 2.1 | Extension and gluing | `smooth_extension` |
| 6 | Lemma 3.2 | Domain of the differential inequality | `disk_inequalities` |
| 7 | Lemma 4.1 | Sequential local limits | `profile_limits` |
| 8 | Proposition 4.2 and proof of Proposition 3.1 | Model identity and compactness | `model_relation`, `no_bad_sequence` |
| 9 | §5, (5.1) | Construction of the periodic profile | `periodicV_formula` |
| 10 | Lemma 5.1, (5.2) | Remainder estimates | `regularH_error` |
| 11 | §6.1, proof of Proposition 6.1 | Degenerate dimensions | `stereo_fderiv_bound` |
| 12 | Proposition 6.1 and Theorem 1.3 | Choice of reference operator and local inverse | `schauder_path`, `shifted_solvability` |
| 13 | Remark 4.3 | Extension on local charts, ellipticity by increments and sharpness | `power_solution` |

1. **Theorems 1.1 and 1.3, Proposition 3.1, Remark 4.3 and Lemma 5.1.** The manuscript reuses a₀. [`common_power_estimates`](../FourDimensions/Internal/Power/Threshold.lean) chooses one threshold and one positive constant for Proposition 3.1 before quantifying over smaller a. Theorem 1.1, Remark 4.3 and Lemma 5.1 use the same range. The frequency cutoff and lower bound in Lemma 5.1 may depend on a. [`common_threshold_revised`](../FourDimensions/Statements/CommonThresholdRevised.lean) adds the angular example for every such a. The second rational example is a separate existence assertion, proved at a₀/2. The operators may differ. For the angular solution, the [difference from the logarithmic profile](../FourDimensions/Internal/Stage/AngularRegularity.lean) has a globally Lipschitz gradient. This preserves all local Hölder exponents and the failure of Lipschitz regularity of the gradient on every positive-radius ball around zero.

2. **§1.1 and Theorems 1.1–1.3.** [`viscosity`](../FourDimensions/Statements/Viscosity.lean) spells out contact with C² tests at each point, including the origin. For the increasing convention (1.2), an upper test gives a nonnegative operator value and a lower test gives a nonpositive value. [`local_holder_gradient`](../FourDimensions/Statements/LocalHolderGradient.lean) uses every compact set. [`exists_lipschitz_gradient`](../FourDimensions/Statements/ExistsLipschitzGradient.lean) and its rational counterpart interpret twice differentiability at zero as Fréchet differentiability of the derivative there. No separate claim about second-order Taylor expansions is made.

3. **Propositions 2.1 and 6.1.** Compact smooth manifolds have fixed arbitrary finite dimension and no boundary. [`chart_metric`](../FourDimensions/Statements/ChartMetric.lean) gives two local bounds in each chart. The second-order affine action uses [smooth coefficients](../FourDimensions/Statements/Coefficients.lean) on scalar two-jets. [`symbol_bounds`](../FourDimensions/Statements/SymbolBounds.lean) uses positive bounds on compact coordinate patches. For arbitrary closeness in C²,α, [`holder_patch`](../FourDimensions/Statements/HolderPatch.lean) controls derivatives through order two and the Hölder seminorm of the second derivative. A single perturbation must work on any prescribed finite family of patches. A smaller tolerance gives a strict bound. [`rational_no_poles`](../FourDimensions/Statements/RationalNoPoles.lean) requires a polynomial denominator nonzero on the entire space of real symmetric matrices.

4. **Sections 2–5, (2.2), Propositions 3.1, 3.3 and 4.2, Lemma 5.1.** The matrix metric is induced by the [Frobenius inner product](../FourDimensions/Statements/Symmetric.lean). [`criterion`](../FourDimensions/Statements/Criterion.lean) and [`common_power_estimates`](../FourDimensions/Internal/Power/Threshold.lean) use attained greatest values. Proposition 3.1 tests unit vectors on the cone. Lemma 5.1 uses the Rayleigh maximum over all unit vectors. [`base_signs`](../FourDimensions/Statements/BaseSigns.lean) uses unit representatives modulo sign with tangent vectors orthogonal to the representative. [`model_signs`](../FourDimensions/Statements/ModelSigns.lean) uses a lifted real angle modulo π and a complex coordinate. The period in [`phaseDist`](../FourDimensions/Statements/PhaseDist.lean) is 2π. The pair and derivative exceptions are retained.

5. **Proposition 2.1, proof around (2.4).** The manuscript uses a tangent estimate and smoothing. Lean extends tangent functionals using [`SlopeControl.tangent_extension`](../FourDimensions/Internal/Operator/Slope.lean), glues [smooth local patches](../FourDimensions/Internal/Operator/Inverse.lean) and blends a capped extension with its mollification in [`smooth_extension`](../FourDimensions/Internal/Operator/Extension.lean). [`elliptic_of_slope`](../FourDimensions/Internal/Operator/Ellipticity.lean) proves the increment bounds. The embedding, operator formula and translated zeros are unchanged. The paper's intermediate mollification estimates are not separate claims.

6. **Lemma 3.2.** The second sentence continues with a point in the closed unit disk. [`disk_inequalities`](../FourDimensions/Statements/DiskInequalities.lean) imposes this restriction in both clauses. The differential inequality applies in the interior or when P is nonzero, for every nonzero ambient direction, including at eligible boundary points.

7. **Lemma 4.1, (4.1)–(4.3).** [`profile_limits`](../FourDimensions/Statements/ProfileLimits.lean) quantifies over arbitrary convergent parameter sequences, with both ratios taken on the same sequences. The scale interval includes both endpoints. The rotated chart uses the [plus sign](../FourDimensions/Statements/RotatedP.lean). [`local_ck`](../FourDimensions/Statements/LocalCk.lean) requires uniform convergence on compact subsets of all derivatives through the stated order, including the functions themselves. Total representatives are constrained by the formulas on the domains of the limits.

8. **Proposition 4.2, (4.5), and the compactness argument for Proposition 3.1.** The paper gives a linear PDE on the whole chart ξ ≠ 0. [`model_relation`](../FourDimensions/Internal/Model/Split.lean) proves the needed relation at lifted parameters. The formalization does not export a separate global PDE theorem. [`no_bad_sequence`](../FourDimensions/Internal/Estimate/Compactness.lean) keeps both scales on one ultrafilter during the compactness argument. The signed tests and the uniform lower bound are unchanged.

9. **§5, (5.1).** The manuscript defines the periodic profile using a rotation away from zero. [`periodic_formula`](../FourDimensions/Statements/PeriodicFormula.lean) specifies the graph of that rotation and the value zero at the origin. [`periodicV_formula`](../FourDimensions/Internal/Periodic/Profile.lean) verifies that the constructed function `periodicV` satisfies this formula. The estimate uses one function for all phases and directions at a fixed admissible frequency.

10. **Lemma 5.1, (5.2).** The paper gives a C¹ remainder bound proportional to ε. Lean uses [`phaseH_expansion`](../FourDimensions/Internal/Periodic/Expansion.lean) and [`regularH_error` and `regularH_lipschitz`](../FourDimensions/Internal/Periodic/Bounds.lean). The spatial Lipschitz error can be made arbitrarily small as ε tends to zero, and the regular part has a uniform Lipschitz bound on the chosen lifts. This proves the lemma without a separate full C¹ rate.

11. **§6.1, proof of Proposition 6.1.** For nonempty data, (2.2) forces E to have positive dimension. If E were zero, the only support matrix would be I/4, and the two strict signs would be incompatible. The argument can therefore use the stereographic derivative norm formula in positive dimension. Lean uses the vector identity and the sufficient bound ‖Dσ‖ ≤ 2 in [`stereo_fderiv_norm` and `stereo_fderiv_bound`](../FourDimensions/Internal/Rational/StereoDerivative.lean). It handles the empty manifold with [`perturbation_trace_free`](../FourDimensions/Internal/Rational/Zero.lean), keeping the profile and taking the trace. A nonempty zero-dimensional manifold has a [separate interpolation proof](../FourDimensions/Internal/Rational/Discrete.lean). This convention leaves the conclusion unchanged. The dimension of the manifold is a separate issue from the dimension of E.

12. **Proposition 6.1 and Theorem 1.3.** For the method of continuity, the manuscript uses a shifted Laplacian as reference operator. Lean removes multiplication by L(1) from the linearization L to form B. It [solves for B − κI](../FourDimensions/Internal/Stage/ManifoldShift.lean) with one κ > 0 for all data, by a Gaussian inverse for constant coefficients, small local perturbations and a partition of unity with a contracting error. For each μ > 0 it [takes D = (μ/κ)B](../FourDimensions/Internal/Stage/SchauderReduction.lean). This supplies the required endpoint and uniform path estimate. The [interior argument](../FourDimensions/Internal/Stage/InteriorIteration.lean) preserves the Hölder exponent through the difference quotient argument. [All five analysis inputs](../FourDimensions/Internal/Stage/CompleteAnalysis.lean) and [both geometries](../FourDimensions/Internal/Stage/Geometry.lean) are proved internally.

13. **Remark 4.3.** The [power profile](../FourDimensions/Statements/PowerProfile.lean) is zero at the origin. The [viscosity predicate](../FourDimensions/Statements/ViscosityBall.lean) uses interior tests on the open unit ball. The [proof](../FourDimensions/Internal/Power/Proof.lean) first chooses the smallness threshold and both ellipticity constants for each a. It uses an [integral formula for the divided difference](../FourDimensions/Internal/Power/Division.lean) through δ = 0 and [local inverses with smooth gluing](../FourDimensions/Internal/Power/Graph.lean) on the parameterized image. [Finite increments](../FourDimensions/Internal/Power/Operator.lean) give global trace bounds uniform in δ. The equation is required on the open ball. No separate boundary result or asymptotic estimate for the full operator derivative is claimed. [Sharpness](../FourDimensions/Internal/Power/Jets.lean) means that for every β greater than 1 − δ and every nonnegative C, arbitrarily small nonzero points violate the gradient bound with exponent β and constant C relative to the origin.

## Proof route

For the smooth examples, [`log_operator`](../FourDimensions/Internal/Log/Operator.lean) and [`periodic_solution`](../FourDimensions/Internal/Periodic/Equation.lean) work with compact images and representatives. [`log_solution`](../FourDimensions/Internal/Log/Proof.lean) uses the general [`viscosity_of_punctured`](../FourDimensions/Internal/Viscosity/Punctured.lean) argument at the origin. For the rational examples [`perturb_on_quotient`](../FourDimensions/Internal/Stage/Apply.lean) first applies Proposition 2.1, then applies the internal perturbation proof with the five analytic results. The [revised joint theorem](../FourDimensions/Internal/CommonThresholdRevised.lean) supplies the analytic and geometric results. Both applications use the same [general perturbation argument](../FourDimensions/Internal/Stage/Relative.lean) as Proposition 6.1.

## Outside scope

The scope is the eleven theorems, propositions and lemmas plus Remark 4.3, their definitions and the lemmas needed for these proofs. Numbered displays do not automatically have separate theorem declarations. The introductory literature, additional asymptotic observations and independent formalizations of cited works are outside this scope. The manuscript reports no numerical experiments.

## Sources used only as references

No other paper is a formalization target. The manuscript's bibliography provides context for the background mathematics. Entry 12 links the corresponding Lean proofs.
