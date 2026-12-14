# FourDimensions blueprint

[Read the PDF](blueprint.pdf) · [LaTeX source](src/blueprint.tex) · [Result index](../README.md#find-a-result) · [Comparison with the paper](../docs/ERRATA-AND-DEVIATIONS.md)

This blueprint traces the Lean proofs of the 12 results in [Seunghyun Kim’s paper](../CITATION.md#paper) through 43 definitions, lemmas and results. Each subsection has a [source file](src/nodes/) named after its principal Lean declaration. The **Uses** links lead to earlier arguments. **Lean** links open the corresponding files on the repository's main branch. The paper numbers in the subsection headings follow the manuscript.

For the common threshold, start with [the cone estimate](src/nodes/cone_hessian_estimate.tex), [the four simultaneous conclusions](src/nodes/common_power_estimates.tex) and [Theorem 1.3](src/nodes/common_threshold_revised.tex). For Proposition 6.1, follow [the five analytic inputs](src/nodes/classical_analysis.tex) through [the corrected pair](src/nodes/corrected_pair.tex) to [rational perturbation](src/nodes/exists_rational_perturbation.tex). The two applications use [the quotient geometries](src/nodes/classical_geometry.tex).

## Rebuild the PDF

From the repository root, with a TeX distribution including pdfLaTeX, the AMS classes, mathtools, mathrsfs, geometry, hyperref and latexmk, run

~~~sh
latexmk -cd -pdf -outdir=../print blueprint/src/blueprint.tex
~~~

The result is `blueprint/print/blueprint.pdf`. The PDF builds independently of Lean.

## Build the web edition

[Build the Lean library](../README.md#build-and-verify) first. Use Python 3.10 or later with the TeX tools above. These commands use a virtual environment and a POSIX shell.

~~~sh
python3 -m venv .lake/blueprint-venv
. .lake/blueprint-venv/bin/activate
python3 -m pip install -r blueprint/requirements.txt
python3 blueprint/build.py
python3 -m http.server 8000 --bind 127.0.0.1 --directory blueprint/web
~~~

Open [the local blueprint](http://127.0.0.1:8000/) and select **Dependency graph**. Select a node to see its statement and links. Click a proof heading in the text to expand it. The browser loads MathJax from jsDelivr. Stop the server with Ctrl+C. If pip needs to build PyGraphviz from source, install [Graphviz and its development files](https://pygraphviz.github.io/documentation/stable/install.html) first.

The web and PDF editions share the same statements and proofs. The builder uses [Lean Blueprint](https://github.com/PatrickMassot/leanblueprint) with plasTeX. It asks Lean for the defining module of each of the 68 cited declarations, checks the printed links and dependency order, and builds both editions without changing the Lake manifest. The graph displays mathematical dependencies, including shared constructions. Dashed edges refer to statements and solid edges to proofs. The graph omits redundant paths. For kernel and axiom checks use the [repository verifier](../README.md#build-and-verify).
