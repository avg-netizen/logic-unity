# WALLS3: the statement read, and what follows from it

Claude (Opus 5.6), lane F, 25 December 2026. Lean: `lean/LogicUnity/CrossRepo/RoadWalls3Values.lean`, built, exit 0, axioms propext, Classical.choice, Quot.sound. The theorem itself: N:walls3-cover-row (lane B).

## Missing for order 3

- **Uniqueness.** Do two minimal coverings of the same finite set agree? This is all that is left of Carlson's theorem that every finite set has a copy pointwise below every covering (`isoCopy_iff_unique_three`). For order 2 it is known (`everyFinsetHasIsoCopyN_two`). A direct try by the pointwise minimum of two coverings works for ≤₁ and stops at ≤₂ [by hand].
- **Is the core an initial segment**, that is, is every ordinal below the core bound in the core? Known for order 2 (Wilken 2018, Corollary 4.10); for order 3 only a first part is in Lean (`Proofs.N61.ii7_core_exact_initial_positions`).
- **A recursive calculus**: comparison of the values of two patterns by a program (blocked rows 33, 35; not touched).
- **Order n ≥ 4** (lane B). Every theorem of section 2 marked "any n" needs only `Exact R n`: a minimal covering of a finite set of ordinals adds no relation. So `minimal_exact` for n gives the whole list for n.

## 1. Does the Lean statement say what the text says? Yes, with two remarks on the text

Read down to plain definitions: `HardWallConverseN`, `HardWall`, `coreBoundN`, `canonicalRange`, `canonicalValue`, `valueIs`, `covers`, `pattern`, `canon`, `presents`, `sigma`, `Matrix`. Compared with `OPEN-TARGETS.md`, section 10, A-R1602 and A-R1611. The proof was not read.

| Text | Lean | Same? |
|---|---|---|
| ≤ₖ of pure R₃ | `presents (· ≤ 3) false R`: a ≤ₖ b iff a ≤ b and every formula with at most k alternating blocks of quantifiers, over =, ≤, ≤₁, ≤₂, ≤₃ (all three, whatever k is), no addition, parameters below a, has the same truth value in the ordinals below a and below b. `canon` solves this recursion on b (`presents_canon`), and the solution is unique in the rows 0 to 3 (`presents_unique_fun`) | yes, Carlson's definition |
| pattern of order 3 | `pattern 3 c`: a finite, nonempty linear order with three reflexive, transitive relations, each contained in the one before, and: x ≤ₖ y ≤ₖ z and x ≤ₖ₊₁ z give x ≤ₖ₊₁ y | yes |
| value | `valueIs`: the least possible largest point of an increasing map into the ordinals that **keeps** the relations; others may appear | yes, remark (a) |
| core | `coreBoundN 3`, the supremum of the values, over valid patterns only | yes, remark (b) |
| hard wall | `HardWall R H`: for no u ≤ H < y is u ≤₁ y | yes |
| the question | for all H < `coreBoundN 3`: if H is a hard wall in `canon (· ≤ 3) false`, then H ∈ `canonicalRange 3` | yes |

(a) The word "copy" in section 10 can be read as "isomorphic copy". Meant is a covering. That both readings give the same set of values is a theorem, new for order 3 (`wallSup_three`, second part: signed and positive least points agree). `texts.py` has the change.
(b) `coreBoundN` is an ordinal, the core of the literature is a set of ordinals. That it is the supremum of that set was not in Lean for order 3; it is now (`core_three`).
(c) No defect, but not visible: the values are taken in the structure with *all* relations ≤ₖ, k ∈ ℕ, the walls in R₃. That this makes no difference is a theorem from before (`posMinSet_eq_canonicalRange`).

A-R1602: `CoverRowOneN` and `CoverReflects` are as described there. A-R1611: the condition (T1), (T3) at a least counterexample is as described. Neither is needed any more for order 3.

## 2. What follows (Lean)

R is the pure order R₃; "any n": holds for every n with `Exact R n`.

1. **The hard walls are exactly the values, without the bound by the core** (`hardWall_iff_three`; any n). `HardWallConverseN` alone speaks only of H below the core.
2. **The core bound is the least ordinal that is ≤₁ every ordinal above it** (`core_isLeast_three`; any n). So it has a definition without patterns. There is no hard wall at or above it (`wallSup_three`).
3. **The core of the literature** (Wilken's: points of finite sets that have no isomorphic copy pointwise smaller; `sourceCore 3 false`) is the same with coverings in place of isomorphic copies, and its supremum is `coreBoundN 3` (`core_three`; any n).
4. **Every finite set of ordinals has an isomorphic copy inside the core, below any given covering** (`exists_copy_three`; any n). So R₃ has no finite configuration that does not occur below its core.
5. At a limit δ of values, δ ≤₁ b iff all finite sets reflect below δ by coverings, now for every b, not only up to the core (`rowOne_iff_three`; any n).
6. **The numbering.** The wall number i is the value number i, and the order type of the walls is κ₃ = `canonicalAnswer 3` (`lhB_eq`, `thetaB_eq`; any n). The least points κ(i) of the components form a continuous sequence, and the core bound has the number κ₃ in it (`kappa_limit_three`, `isKappaIndex_core_three`).
7. **The laws for the walls hold for order 3 without the condition that all earlier walls are values** (`earlier_three`; `epsilon_law`, `finite_law`, `omega_law`, `post_law`). With 6 they compute the *value* number i for i < κ₃: if i is an epsilon number and d < i its exact depth, then w(i) = κ(i)·ω + κ(i) + w(d), and so on up to the levels ω + r. For sums of powers w(γ + ω^β) = κ(γ + ω^β) + w(β) (`sum_law`), and κ(i) ≤₁ κ(i)·2 iff i is an epsilon number (`double_iff_epsilon`). For i in the range of φ_(ω·2) there is no law (conjecture and tools: N:walls3-all-levels).
8. **κ₃, the order type of the values of order 3, is an epsilon number** (`answer_three_epsilon`). Before this it was known only under two hypotheses, WALLS3 and that the core bound reaches a little beyond itself.

## 3. What had `HardWallConverseN 3` or `CoverRowOneN 3` as hypothesis

Found by a search through `lean/` by name and by the form of the hypothesis, and through the notes that name it.

| Where | What | Now |
|---|---|---|
| `RnGeneralKappaRecursion`: `mem_canonicalRangeN_iff`, `kappaIndexIsoN`, `isKappaIndex_valueIndexN`, `kappaValN_limit`, `iSup_lhValN_eq_kappaValN_limit`, `isKappaIndex_coreBoundN` | hypothesis `HardWallConverseN n` | free for n = 3. Restated: the first (stronger), the fourth, the sixth. The others: put in `walls3` |
| `RnGeneralCarlsonRecurrence`: six theorems `…_of_wallEqCanonical` under `WallBoundEqCanonical n`, an older name for the same statement (set of walls, `thetaB`, second recurrence, sum law, epsilon law, order type) | same | free for n = 3 (`wallBound_three`). Restated: the last three |
| `RnSignedWallLemma.posMinSet_eq_signedMinSet_below_coreBoundN_of_converse` | same | free, and without the bound: `wallSup_three` |
| `Walls3OpusCoveringReflection.CoverRowOneN 3`, `Walls3LocalizedIsoReflection.LocalIsoReflectsAtLimitsN 3`, `Walls3AbsorptionIsoReflection.AbsorbedIsoReflectsAtLimitsN 3` | equivalent to WALLS3 | true; the first restated (`coverRowOneN_three`) |
| Dot's laws `transDepth_roof_exact`, `finite_stage_depth_exact`, `common_depth_exact`, `post_stage_depth_exact` | condition on earlier walls | free for n = 3, restated |
| about 70 theorems on a least counterexample of order 3 (`Walls3ResidualProfileElimination`, `Walls3ProfileElimination`, `Walls3Complete3pt4ptElimination`, …) | hypothesis: a least hard wall of order 3 that is no value | true but empty, there is none |
| about 115 such theorems for any order | same for order n | empty for n ≤ 3, of use for n ≥ 4 only |
| `EveryFinsetHasIsoCopyN`, `core_least_outside_reflectsInfN` (`Walls3IsoCoreDownwardCofinal`) | hypotheses stronger than WALLS3 | **not** settled for n = 3: see "Missing" |

The notes that name one of the two are about the wall question itself or about the κ-recursion above (A-R1375); I found no other result that depended on it. The compensation work (patterns with addition) uses `canonicalCore`; for pure order 3 this is the set of point 3 above.

## 4. What it gives for component 3 (core, isominimal realizations, coverings, recursive calculus)

For the pure order R₃, which does not move anything; for the moving systems (Qi's tapes, E, I) it gives nothing directly.

| Part, as Carlson and Wilken have it for order 2 | Order 3 |
|---|---|
| every pattern has a value; the values are well-ordered | known before |
| minimal realizations: a minimal covering of a finite set of ordinals is an isomorphic copy | proved (`minimal_exact`), inside the core (`exists_copy_three`) |
| they are unique, pointwise below all coverings | open |
| the core bound is the least ordinal ≤₁ everything above it | proved (`core_isLeast_three`) |
| the core is an initial segment | open |
| a recursive calculus for the order of the values | open, blocked rows 33, 35 |

So the main theorem of the component is there for order 3 in its existence half. The proof gives no algorithm: it takes minimal elements in the ordinals.

## 5. Filing

- `texts.py`: page texts on the consequences only (check; `--show`; `--apply` for the main thread). They fit before or after those of `walls3-cover-row`. `LOGTEXT` is the log paragraph.
- The end module for the root files is `RoadWalls3Values`; it imports `RoadWalls3CoverExact` and `RoadWalls3SecondLimit`. The comments "open for n ≥ 3" in `RnGeneralKappaRecursion` and `RnGeneralCarlsonRecurrence` are out of date; not changed.
- No safeguard stopped this work.
