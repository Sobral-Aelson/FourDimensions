# Guide to the proofs

[Result index](../README.md#find-a-result) · [Conventions and deviations](ERRATA-AND-DEVIATIONS.md) · [Further reading](../CITATION.md#further-reading-for-the-rational-examples)

The proofs follow two related constructions. The first produces smooth uniformly elliptic operators with singular solutions. The second perturbs both an operator and its solution to make the operator rational without introducing real poles.

## From Hessians to examples

[Proposition 2.1](../FourDimensions/Statements/ExistsOperator.lean) constructs a smooth operator from a family of symmetric matrices satisfying a [sign condition](../FourDimensions/Statements/Criterion.lean). The proof extends tangent functionals, combines smooth local patches and [proves ellipticity by finite increments](../FourDimensions/Internal/Operator/Ellipticity.lean).

The [logarithmic example](../FourDimensions/Internal/Log/Proof.lean) uses the two limiting profiles of Lemma 4.1 and the signs in Propositions 3.3 and 4.2. A [compactness argument](../FourDimensions/Internal/Estimate/Compactness.lean) leads to the uniform estimate in Proposition 3.1. The [second example](../FourDimensions/Internal/Periodic/Equation.lean) adds a phase variable. The estimate in Lemma 5.1 controls the change in both direction and phase.

[Remark 4.3](../FourDimensions/Internal/Power/Proof.lean) treats the power family on the open unit ball. With a fixed, sufficiently small positive a, one pair of ellipticity constants works for all sufficiently small positive δ. [The gradient estimate](../FourDimensions/Internal/Power/Jets.lean) has exponent 1 − δ. Every larger exponent fails at arbitrarily small scales around zero.

## Rational perturbation

In [Proposition 6.1](../FourDimensions/Statements/ExistsRationalPerturbation.lean), the compact smooth manifold can lie in any universe. First fix the Hölder exponent and a finite family of compact coordinate patches. For every positive tolerance, one smooth corrected profile must meet the C²,α bound on **all** those patches. The corrected operator vanishes at zero and on every prescribed translate. Its polynomial denominator is nonzero on the entire real space of symmetric matrices.

The proof handles the [empty manifold](../FourDimensions/Internal/Rational/Zero.lean) and [dimension zero](../FourDimensions/Internal/Rational/Discrete.lean) separately. For positive dimension, the [perturbation argument](../FourDimensions/Internal/Stage/Relative.lean) takes five analytic results as an argument. The [proof of Proposition 6.1](../FourDimensions/Internal/ExistsRationalPerturbation.lean) supplies their [complete proof](../FourDimensions/Internal/Stage/CompleteAnalysis.lean).

| Analytic result | Construction in Lean |
| --- | --- |
| [Differentiation on the sphere](../FourDimensions/Internal/Stage/SphereCalculus.lean) | Complete the arrays of rotation derivatives and obtain a twice continuously differentiable evaluation map into the dual. |
| [Hölder space action](../FourDimensions/Internal/Stage/HolderAction.lean) | Use the two-jet realization and closed graph argument to bound the linear part of the affine operator. |
| [Extension to the sphere](../FourDimensions/Internal/Stage/TubularExtension.lean) | Extend evaluations by composing with local smooth left inverses. Glue the extensions with cutoffs, enforce vanishing at the marked point and bound the rotation derivatives. |
| [Schauder path](../FourDimensions/Internal/Stage/ManifoldShift.lean) | Solve one shifted equation, then construct a reference operator and an estimate uniform along the path. |
| [Interior regularity](../FourDimensions/Internal/Stage/CompleteAnalysis.lean) | Obtain the first derivative gain by difference quotients and iterate the differentiated equation. |

### Solving the shifted equation

For constant coefficients, [Gaussian estimates](../FourDimensions/Internal/Stage/GaussianEstimates.lean) and the [time integral of the heat evolution](../FourDimensions/Internal/Stage/HeatSolution.lean) control the solution and its derivatives. Splitting the integral at the squared separation of two points preserves the Hölder exponent of the Hessian. The [resulting estimate](../FourDimensions/Internal/Stage/FrozenSchauder.lean) is uniform over shifts κ ≥ 1 for the fixed symbol.

On a chart, a [small Hölder extension](../FourDimensions/Internal/Stage/SmallExtension.lean) and a contraction give a [local inverse](../FourDimensions/Internal/Stage/LocalPrincipal.lean). The [cutoff error](../FourDimensions/Internal/Stage/PatchCommutator.lean) decays as 1/√κ. The [partition of unity argument](../FourDimensions/Internal/Stage/PatchSolver.lean) selects one shift before the right-hand side is given. Removing the zeroth-order term from the linearization gives an operator B. For each μ > 0, the [path argument](../FourDimensions/Internal/Stage/SchauderReduction.lean) uses D = (μ/κ)B.

### Gaining regularity

The [interior estimate](../FourDimensions/Internal/Stage/LinearInterior.lean) controls solutions on smaller balls. Integrating the derivative of the nonlinear operator along a segment gives an [equation for the difference quotients](../FourDimensions/Internal/Stage/ChartQuotientEstimates.lean). A [common limit of the jets](../FourDimensions/Internal/Stage/HolderJetLimit.lean) retains the exponent α. Reconstructing the derivative gives the [iteration to smoothness](../FourDimensions/Internal/Stage/InteriorIteration.lean).

## The two rational examples

Theorem 1.3 also uses two quotient spaces. The [geometric construction](../FourDimensions/Internal/Stage/Geometry.lean) proves the required metric and chart properties for each.

- [Real projective space](../FourDimensions/Internal/Stage/Projective.lean) identifies antipodal unit vectors. The distance between classes is the shorter of the two chord lengths.
- [The product with a phase circle](../FourDimensions/Internal/Stage/CylinderAtlas.lean) also records the phase ε log ‖x‖ modulo 2π. Its distance adds the shortest phase distance divided by ε to the projective distance.

[Both applications](../FourDimensions/Internal/Stage/Apply.lean) use the same perturbation argument. The [angular correction](../FourDimensions/Internal/Stage/AngularRegularity.lean) changes the logarithmic profile by a function with globally Lipschitz gradient. The [joint theorem](../FourDimensions/Internal/CommonThresholdRevised.lean) supplies the analysis and geometry proofs, keeps the common threshold including Remark 4.3, and combines the angular conclusion with the [second rational example](../FourDimensions/Internal/Stage/Periodic.lean).
