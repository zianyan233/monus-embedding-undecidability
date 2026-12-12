# Undecidability of Embedding Finite Semirings in Semirings with Monus

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25130041.svg)](https://doi.org/10.5281/zenodo.25130041)

**Yuanhongde Wang** · [ORCID](https://orcid.org/0009-0002-0915-1481) · Research preprint · 12 December 2026

[Paper (PDF)](paper/main.pdf) · [LaTeX](paper/main.tex) · [Verified oracle reduction](lean/Query.lean) · [Infinite-target example](lean/Separation.lean) · [Result metadata](RESULT.json)

**There is no decision algorithm for general finite input tables.** Suppose a finite unital semiring is given by both operation tables and the two constants. Does it embed in some semiring with monus? Does it embed in a finite one? Both questions are undecidable, even on naturally ordered input satisfying `x+x+x = x+x`. The two answers can differ on the very same finite source.

This addresses the decision problem associated with [Paolo Aglianò’s subreduct question, Dagstuhl 25081, §4.3](https://drops.dagstuhl.de/storage/04dagstuhl-reports/volume15/issue02/25081/DagRep.15.2.89/DagRep.15.2.89.pdf#page=17). The earlier [finite obstruction characterization](https://github.com/zianyan233/monus-semiring-embedding) and this negative algorithmic result are compatible. A finite obstruction can always be found when the unrestricted answer is no, but there is no computable sufficient search cutoff in the input size.

## Scope

- A semiring has a commutative additive monoid, associative unital multiplication, two-sided distributivity and absorbing zero. **Multiplication may be noncommutative.** The finite commutative-only decision problem is not resolved here.
- In a target, `x ≤ y` means `y = x + z` for some z. This order is antisymmetric and `x ∸ y ≤ z` iff `x ≤ y + z`. No distribution over monus is assumed.
- An embedding is injective and preserves 0, 1, addition and multiplication. It need not reflect the natural order. It need not preserve any difference operation on the source.
- This is not the easy test for internal monus on the input carrier. Nor is the main result an undecidability statement about programs presenting countably infinite inputs. A separate paragraph in §8 treats the latter model, including commuting examples.

## The proof in brief

We invoke Hirsch and Jackson’s nonrecursive square partial group embedding problems, for all groups and for finite groups respectively ([published paper](https://doi.org/10.2178/jsl.7704090), [author version, Definition 3.1 and Lemma 3.4](https://discovery.ucl.ac.uk/id/eprint/1330692/1/InjUndecidJSLc.pdf#page=10)). Given a square with *n* product values, enumerate all full semiring tables of size at most

```text
W(n) = 3^169 + 13 (2n+1)^8       B(n) = 3^(9 W(n)).
```

Filter by finite laws and a finite system of markings. Query the embedding oracle on the **unmarked** surviving tables and take the disjunction. This is a computable bound on source sizes in a reduction, not on target sizes, and the enormous list is never materialized in our checks.

1. From any representing group we build a finite table of marked, capped kernels on three layers. A grading bounds the number of group letters that can survive. Three exceptional factors force the kernel to depend only on the colors.
2. Conversely, in an arbitrary monus target the unknown reverse arrows are recovered using two different upper masks. Additive decomposition selects a mask separately for each pair of colors. The reversed arrows become actual inverses on classes of sparse elements. This produces a faithful permutation representation, finite if the target is finite.
3. A concrete square built from permutations of the integer lattice obeying the Baumslag–Solitar relation separates the two target conventions. Its 21 values are **partial-group elements**, not the size of a semiring. The semiring is specified by the construction, not enumerated as a giant table.

## Lean 4 proof map

All declarations below are in the namespace `MonusDecision`.

| Part | Modules and checkpoint |
| --- | --- |
| Finite diagram and its preservation | [Diagram](lean/Diagram.lean): `Mark.lift` |
| Inverse recovery in arbitrary targets | [Hidden](lean/Hidden.lean), [Sparse](lean/Sparse.lean), [Decode](lean/Decode.lean): `strip`, `Arrow.bij`, `recover` |
| Capped sums over arbitrary sets | [Count](lean/Count.lean), [Kernel](lean/Kernel.lean): `Digit.transpose`, `Kernel.assoc` |
| Colors, hole and masks | [Colors](lean/Colors.lean), [Patterns](lean/Patterns.lean), [Defects](lean/Defects.lean): `Block.full`, `Block.field_mul`, `Block.token_long` |
| Finite source independent of group size | [Graded](lean/Graded.lean), [Pool](lean/Pool.lean), [FiniteSource](lean/FiniteSource.lean): `Block.span_times`, `Block.table_size` |
| Realizing all marks and internal witnesses | [KernelOps](lean/KernelOps.lean), [Layers](lean/Layers.lean), [Marks](lean/Marks.lean): `Block.label` |
| Semantic equivalence for both target conventions | [Transfer](lean/Transfer.lean): `reduction`, with `finiteOnly = False` or `True` |
| Numbering all input tables | [Tables](lean/Tables.lean), [Oracle](lean/Oracle.lean): `oracle_iff` |
| Finite law and marking predicates, Boolean survey | [Checks](lean/Checks.lean), [Query](lean/Query.lean): `search_correct` |
| One finite source requiring an infinite target | [Separation](lean/Separation.lean): `Example.infinite_required` |

The square record is deliberately more general than the published hard subclass: only its unit laws are needed for the reduction. The Lean project verifies the bounded reduction, the correctness of a finite Boolean search **relative to an oracle**, and the example. Hirsch–Jackson’s nonrecursiveness theorem and the algorithmic conclusion from composing it with the verified reduction are external mathematics. Section 8 is in prose. There is no claim that the external theorem was re-proved in Lean, or that an embedding oracle was implemented.

## Reproduction

Use Bash, Git, Python 3.9+, elan and the pinned Lean 4.33.1 / Mathlib revision `0df444a360eaa60ab8c11dca51a86af692955474`.

```sh
sha256sum -c SHA256SUMS
bash verification/python.sh
cd lean
lake exe cache get $(awk '/^import Mathlib[.]/{print $2}' *.lean | sort -u)
lake build
cd ..
bash verification/lean.sh
```

The replay script puts a fresh output directory first in the Lean path, treats warnings as errors and checks 98 axiom reports across 21 modules. The [Lean transcript](verification/lean-output.txt) contains only subsets of `propext`, `Classical.choice`, `Quot.sound`.

The [Python transcript](verification/python-output.txt) covers three independent arithmetic checks:

- [Cyclic groups](verification/capped_model.py): all designated identities on C₁, C₃, C₅ with four copies and 13 colors, plus 120 seeded intermediate-word samples per group.
- [Noncommuting group](verification/noncommutative.py): a separate capped-multiplication implementation checks S₃ including all 27 length-three exceptional words and the recovered composition orientation.
- [Concrete separating square](verification/bs_exact.py): exact displacement signatures on a 12-by-18 fundamental rectangle determine the [full 6-by-6 square](verification/bs_exact.json). Section 9 explains why these signatures imply equality on the entire lattice.

The tests reject optimized Python execution. These finite checks are supplements, not the argument for undecidability.

**Disclosure.** The mathematical work, code and manuscript were developed with substantial AI assistance. Kernel checks and independent computational replay do not establish priority or constitute peer review.
