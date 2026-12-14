# FourDimensions

This repository contains [Aelson Sobral’s Lean 4 formalization](CITATION.md#lean-formalization) of Seunghyun Kim’s paper [*Singular solutions for fully nonlinear elliptic PDE: four dimensions suffice*](CITATION.md#paper).

How regular must a viscosity solution of a uniformly elliptic equation be? In four dimensions the paper constructs two solutions that distinguish three levels of regularity.

- The first solution has a locally Hölder continuous gradient for every exponent between zero and one. Its gradient fails to be Lipschitz on the unit ball.
- The second has a globally Lipschitz gradient that fails to be differentiable at the origin.

[Theorem 1.3](FourDimensions/Statements/CommonThresholdRevised.lean) realizes both behaviors with rational operators having no real poles. The angular example has a gradient that fails to be Lipschitz on **every** ball centered at the origin.

**All 12 results below are proved under their stated hypotheses.** The proofs include the analytic estimates and both quotient constructions needed for the rational examples. There are no proof holes or project axioms.

[Build and verify](#build-and-verify) · [Find a result](#find-a-result) · [Mathematical blueprint (PDF)](blueprint/blueprint.pdf) · [Guide to the proofs](docs/PROOFS.md) · [Errata and deviations](#errata-and-deviations) · [Citation](CITATION.md)

The [blueprint](blueprint/) follows all 12 results from their mathematical definitions to the Lean proofs. The [PDF](blueprint/blueprint.pdf) links each step to earlier arguments and Lean source files.

**[Interactive dependency graph (HTML)](blueprint/dependency-graph.html)** — On GitHub, select **Download raw file** (↓) and open the downloaded file in your browser. Select any of the 43 steps to read its statement and follow its dependencies. MathJax needs an internet connection to render the formulas. You can also [build the full web edition](blueprint/#build-the-web-edition).

## Build and verify

Use Git, [elan](https://github.com/leanprover/elan) and Python 3.10 or later. The [toolchain](lean-toolchain) selects Lean **4.35.0**. The [Lake configuration](lakefile.toml) pins [Mathlib](https://github.com/leanprover-community/mathlib4/tree/56a005855ea17e0b0958f73ec801ae140b0a1679) at `56a005855ea17e0b0958f73ec801ae140b0a1679`. The [manifest](lake-manifest.json) pins the remaining dependencies.

First, clone the repository and enter the project directory.

```sh
git clone https://github.com/Sobral-Aelson/FourDimensions.git
cd FourDimensions
```

From the repository root, fetch the precompiled dependencies, build the library and run the [verification script](scripts/check.py).

```sh
lake exe cache get
lake build +FourDimensions +FourDimensions.Internal.Stage.Joint
python3 scripts/check.py
```

`lake exe cache get` needs network access on a new installation. You can skip it if the pinned dependencies are already built. The second target covers one additional compatibility module outside the public import tree.

The checker verifies the Lean compiler revision, this snapshot’s source hashes, the Git revisions and tracked files of its dependencies, imports and build freshness. It inspects all **2,489 declarations in 372 modules**, including private declarations, and prints the axiom dependencies of the nine theorems in the index. The only allowed axioms are `propext`, `Classical.choice` and `Quot.sound`.

For a more thorough check, run the same audit with kernel replay enabled.

```sh
python3 scripts/check.py --replay
```

This also runs Lean's `leanchecker` against each module's imports and checks that the replay covers exactly the 372 expected modules. It can take several minutes. Both modes rely on the installed Lean toolchain and compiled dependencies. The source check identifies this specific snapshot, so it will flag local edits to the Lean files. Use Lake directly when developing changes.

## Find a result

Import the library in a Lean file to inspect the statements and their axiom dependencies.

```lean
import FourDimensions

#check FourDimensions.Internal.common_power_estimates
#check FourDimensions.exists_rational_perturbation
#check FourDimensions.common_threshold_revised
#print axioms FourDimensions.exists_rational_perturbation
#print axioms FourDimensions.common_threshold_revised
```

Four results share a single theorem so that they use the same smallness threshold. Declaration names below are relative to `FourDimensions`.

| Manuscript | Content | Lean declaration |
| --- | --- | --- |
| Theorem 1.1 | Logarithmic solution and regularity | [`Internal.common_power_estimates`](FourDimensions/Internal/Power/Threshold.lean), clause 2 |
| Theorem 1.2 | Singular solution with Lipschitz gradient | [`exists_lipschitz_gradient`](FourDimensions/Statements/ExistsLipschitzGradient.lean) |
| Theorem 1.3 | Both rational examples and sharp angular regularity | [`common_threshold_revised`](FourDimensions/Statements/CommonThresholdRevised.lean) |
| Proposition 2.1 | Embedding and operator construction | [`exists_operator`](FourDimensions/Statements/ExistsOperator.lean) |
| Proposition 3.1 | Uniform Hessian difference estimate on the cone | [`Internal.common_power_estimates`](FourDimensions/Internal/Power/Threshold.lean), clause 1 |
| Lemma 3.2 | Strict inequalities on the disk | [`disk_inequalities`](FourDimensions/Statements/DiskInequalities.lean) |
| Proposition 3.3 | Two signs for the limiting Hessians | [`base_signs`](FourDimensions/Statements/BaseSigns.lean) |
| Lemma 4.1 | Local convergence of both profiles | [`profile_limits`](FourDimensions/Statements/ProfileLimits.lean) |
| Proposition 4.2 | Two signs for the rescaled model | [`model_signs`](FourDimensions/Statements/ModelSigns.lean) |
| Remark 4.3 | Power profile, common ellipticity constants and sharp gradient exponent | [`Internal.common_power_estimates`](FourDimensions/Internal/Power/Threshold.lean), clause 4 |
| Lemma 5.1 | Periodic Hessian difference estimate | [`Internal.common_power_estimates`](FourDimensions/Internal/Power/Threshold.lean), clause 3 |
| Proposition 6.1 | Rational perturbation of the equation | [`exists_rational_perturbation`](FourDimensions/Statements/ExistsRationalPerturbation.lean) |

The [joint proof](FourDimensions/Internal/Stage/Regularity.lean) uses the same threshold a₀ for the angular example. It supplies a single angular profile and operator for all Hölder exponents and all positive radii at each admissible a. The second rational example is a separate existence claim. Its proof takes a = a₀/2.

For definitions, start with [uniform ellipticity](FourDimensions/Statements/Elliptic.lean), [viscosity solutions](FourDimensions/Statements/Viscosity.lean), [the logarithmic profile](FourDimensions/Statements/LogProfile.lean) and [rational operators without poles](FourDimensions/Statements/RationalNoPoles.lean). Mathlib supplies the underlying calculus, topology, geometry, algebra and measure theory. The [proof guide](docs/PROOFS.md) explains the constructions specific to this paper.

## Errata and deviations

The [comparison with the manuscript](docs/ERRATA-AND-DEVIATIONS.md) records **0 confirmed mathematical errata and 13 deviations** for the 12 results. It identifies the current PDF and the TeX source used for the original comparison.

- Theorem 1.2 expresses twice differentiability at zero as Fréchet differentiability of the derivative there.
- Lemma 5.1 uses spatial difference bounds to prove the estimate without a separate proof of the full quantitative remainder bound in (5.2).
- For the method of continuity in Proposition 6.1, Lean removes the zeroth-order term from the linearization and rescales the resulting operator.

## Credits and license

Aelson Sobral is responsible for the Lean formalization. He used OpenAI Codex to translate the mathematical statements into Lean, develop proofs, review their correspondence with the manuscript, prepare the blueprint and run verification checks. See the [citation guidance](CITATION.md) for the manuscript, the formalization and Mathlib.

The Lean code, verification script and documentation are licensed under [Apache-2.0](LICENSE). The manuscript is not distributed here. Dependencies retain their own licenses.
