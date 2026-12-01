# Provenance and release verification

The mathematical source is the committed E02 and E03 work in WKJye/broom-tree-proofs at **d351da7e89af23a164b573d0624170869d1a4b00**. Paths below refer to that commit. The English text reorganizes those arguments by the object being optimized. Positive vertex masses, leaf-only masses, prescribed roles and full versus induced clades are distinguished explicitly. Uncommitted work and independent research topics are outside this report.

## Original records

| Research record | Material used |
|---|---|
| E02/精确算法与谱系细化.md | Vertex labels and roles, common-base comparisons and mixed-base error bounds, weighted-depth binary resolutions |
| E02/最小值的计算困难性.md | Two-layer extremizers, strict equality and quantitative 3-PARTITION reduction |
| E02/满分判定的强NP完全性.md | Numerical matching with repeated values, height-three and prescribed binary shapes, integer entropy gap |
| E02/优势祖先克隆.md | Leading and secondary asymptotic selection for a dominant internal vertex |
| E03/局部解析算法.md and E03/何时上下界相同.md | Local residuals, ternary thresholds, bounded-degree algorithms, width formula and cancellation |
| E03/部分拓扑观测.md | Positive triples, required and forbidden clades, arity-dependent recurrences, comb attainability, forbidden quartets |
| E03/未知叶的位置.md | Restriction semantics, relative insertion costs and missing-position dynamic programs |
| E03/复杂性边界.md | Promised compatibility, packing, common-reference scheduling and quantitative gaps |
| 研究整合/缺叶插入与计数.md, 研究整合/满分归约.md and 研究整合/三元组形式化.md | Rechecked against Lean for multiplicities, admissibility, generator semantics and endpoint examples |

The programs under computation/E02/ and computation/E03/ retain their original file contents. The sole file under computation/E01/ supplies common entropy and interval routines imported by two E03 solvers. computation/refinement_table.py and verification/check-computation.sh are release-specific. The sixteen-cell table is recalculated from local entropy and weighted depth with decimal precision 70. Its output is compared byte-for-byte with the LaTeX table. The interval verifier independently checks both true optimum witnesses. The [Lean import inventory](../formalization/sources.tsv) records the required transitive project sources. The integer matching reductions employ repeated entries as multisets throughout.

## Checks for this report

- Python 3.14.2 ran all seven solver and reduction comparison suites, followed by table regeneration. Exact combination counts and finite ranges appear in the [console record](computation.txt).
- Tectonic 0.17.0 compiled all LaTeX sections. The delivered PDF has searchable text and linked references. The manuscript draws a distinction between an exact-real algorithm, a product-of-rationals comparison and an interval certificate in mixed bases.
- The formal project build and axiom audit are recorded separately in [formal-audit.md](formal-audit.md). The [claim map](theorem_mapping.md) identifies theorem families whose complete algorithm, reduction or runtime proof remains in prose.

## AI use and review

AI systems assisted the project in proof exploration, development and revision of formal proofs, implementation of solvers and finite checks, English drafting, literature verification and preparation of this archive. The release was assembled from the fixed research snapshot. AI systems are not credited as authors. The author should review mathematical priority, all statements and proof details, and numerical and formal evidence before submission to a journal. This version documents no completed independent specialist peer review.

## Public archive

GitHub first published this repository on 2026-12-01T18:01:49Z (UTC). The archived edition uses [commit d22011eedb3e0245d9ddc0c4d4e8fec31e04b68b](https://github.com/WKJye/tree-balance-optimization/commit/d22011eedb3e0245d9ddc0c4d4e8fec31e04b68b). Zenodo published the record on 2026-12-01T18:21:49.313199+00:00 (UTC). The edition date 2026-12-02 uses the Asia/Tokyo calendar date of first GitHub availability. [Version DOI](https://doi.org/10.5281/zenodo.24726789) · [Concept DOI](https://doi.org/10.5281/zenodo.24726788)

| Public deposit file | SHA-256 | Bytes |
|---|---|---:|
| P02-v0.1.pdf | `14c7d2a8b3be3bbadc3f104a195eb604a7f14f18cd517f6801d5c46bfe98b075` | 143807 |
| RIGHTS.txt | `284174062c417716cdd25727d6d8ee51ca893f24a359386f62e506493685ac78` | 2333 |
| SHA256SUMS.txt | `e2af953ff4afe5d1ae625dee0b975c261fa5033c42bcdca7b0d3ec59ff46a1c0` | 257 |
| tree-balance-optimization-v0.1.zip | `01c7aa4abb51c7942202610e37e587f23c6568c547e3b96bc301d3267039aa78` | 364226 |

## Related research records

[Leaf-only global minimizers](https://doi.org/10.5281/zenodo.24726107)
