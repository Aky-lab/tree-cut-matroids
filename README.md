# Tree-cut matroids from polynomial correlations

[Read the paper](paper.pdf) · [TeX source](paper.tex) · [Lean checks](Checks.lean) · [Change log](CHANGELOG.md)

The two block inequalities characterize generic independence in arbitrary characteristic. Section 8 gives finite-field obstructions, a projective specialization argument and a minimum-cut independence algorithm.

The field lower bound applies to every representation. Its exponential dependence is on leaf count. Simultaneous representation of all queries is stronger than realizing any one basis. Generic independence can disappear for ordinary integer ranks.

## Reproduce the checks

From the repository root, use Python 3.11 or later with assertions enabled and Lean 4.36.0 via elan. The Python scripts use only the standard library. The Lean file imports Std. No private research checkout is needed.

```sh
python check.py
lean -DwarningAsError=true Checks.lean
tectonic paper.tex
```

The last command rebuilds the PDF with Tectonic. An initial build may download TeX resources. The verification commands are independent of TeX.

## Scope of verification

The block replacement and merging budgets, contraction slack, homogeneous degree estimate, centroid inequality, distance-three rectangle arithmetic and four-cycle kernel identity are checked. Polynomial independence, the rank theorem and general coloring argument remain written proofs. Each exported theorem has an axiom report. No claim of full formalization or independent human review is made.

[Proof audit and literature boundaries](AUDIT.md) gives the checks behind this version.

## Contact

Akram Younso directed this project. AI agents developed the proofs, implementation and exposition. The [version 1.0 archive](https://github.com/Aky-lab/tree-cut-matroids/releases/tag/v1.0) includes the verification files. The manuscript and TeX source are available under [CC BY-SA 4.0](https://creativecommons.org/licenses/by-sa/4.0/).

## Research support

We welcome access to computation and research tools for independent verification and formalization. Interested laboratories can reach [Akram Younso](mailto:AkramYounso@protonmail.com).
