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
