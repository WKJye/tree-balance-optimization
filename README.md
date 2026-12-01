# Optimizing a Universal Tree Balance Index under Mass and Topology Constraints

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.24726789.svg)](https://doi.org/10.5281/zenodo.24726789)

**KJye Wang · Technical Report — Version 0.1 · December 2026**

[Read the report (PDF)](manuscript/manuscript.pdf) · [LaTeX source](manuscript/main.tex)

## Abstract

A tree balance index can be evaluated on a single rooted tree even when internal vertices carry mass, but incomplete observations may admit many trees with different scores. We determine exact score ranges by decomposing labelled trees into unordered partitions and observed trees into independent local refinements. We characterize when a partially resolved topology has zero score range and give algorithms for positive rooted triples, clade observations and leaves of unknown position. A heavy internal vertex selects a specific class of extremal configurations. Deciding whether some arrangement of positive vertex masses attains score one is strongly NP-complete, even on trees of height three or on a prescribed family of binary shapes. With unit leaf masses and compatible positive triples, full-score feasibility remains NP-complete. Finding a minimum under triples with a common reference leaf is strongly NP-hard. Explicit gaps rule out fully polynomial approximation schemes in these restricted families.

## Contents

- Section 2 defines the entropy numerator and weighted depth with positive leaf mass and nonnegative internal mass.
- Section 3 gives the labelled-tree optimization algorithm, the degree-dependent arithmetic certificates, extremal two-layer arrangements and the effect of a dominant internal vertex.
- Section 4 treats independent polytomy resolutions, their common optimization parameter and the exact zero-width criterion.
- Section 5 treats clades, positive triples, missing leaf positions and labelled tie counts.
- Section 6 proves strong NP-completeness of integer full-score feasibility and separates the complexity of tree existence from the complexity of optimizing over compatible trees.

The [theorem map](verification/theorem_mapping.md) identifies the written proof, concrete Lean declaration and relevant program for each result. The [provenance](verification/provenance.md) and [literature record](verification/literature.md) describe the research snapshot, source attribution and verification limits.

## Reproduce

The supplied Python programs require Python 3.10 or later and use the standard library. From the repository root run

```sh
sh verification/check-computation.sh
python3 -B computation/E02/optimize.py 0 2 2 3 4 --internal 1,2 --degrees 2 --exact-base 2
python3 -B computation/E03/placement.py '[[1,2],3]' 1 7 6 4
python3 -B computation/E03/refinement.py 5 4 1 2 1 2 3 --parents 0,1,1,1,2,2,2 --bits 40
```

The first command regenerates the reported checks and compares the table source against all sixteen resolutions of the seven-vertex example. [Recorded computation output](verification/computation.txt)

With Tectonic installed, rebuild the PDF from the repository root:

```sh
cd manuscript
tectonic main.tex
cp main.pdf manuscript.pdf
```

The LaTeX source also uses only standard AMS, geometry, booktabs and hyperref packages. The Lean package, toolchain and dependency revisions are in [formalization](formalization/). With the pinned Lean toolchain installed use

```sh
cd formalization
sh verify.sh
```

The build may fetch pinned dependencies and their binary caches. See the [formal audit](verification/formal-audit.md) for the tested invocation and scope. Computation counts refer to the supplied examples. Running times in the report distinguish unit-cost exact real arithmetic from rational bit operations.

## Citation

KJye Wang. *Optimizing a Universal Tree Balance Index under Mass and Topology Constraints*. Technical Report, Version 0.1, December 2026. Citation metadata is provided in [CITATION.cff](CITATION.cff).

AI-assisted exploration, coding, formalization, manuscript preparation and verification are documented in [provenance](verification/provenance.md). This version is a research archive. Independent human mathematical review remains pending.

## Archive and rights

GitHub maintains the report and its reproducible materials. Stable editions are archived on Zenodo. Cite the version DOI for the edition used. Substantive revisions use Zenodo’s new-version feature and receive a version DOI in the same series. The paper and research documentation use CC BY 4.0 and original software uses MIT. Third-party material retains its original terms. [Full rights notice](LICENSE) · [Citation metadata](CITATION.cff)

Wang, KJye (2026). *Optimizing a Universal Tree Balance Index under Mass and Topology Constraints* (Version 0.1). Zenodo. [Version DOI](https://doi.org/10.5281/zenodo.24726789) · [All versions](https://doi.org/10.5281/zenodo.24726788) · [Archived files](https://zenodo.org/records/24726789)
