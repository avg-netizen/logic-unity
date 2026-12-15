# Row-one exactness at coordinate-minimal covers (draft)

2026-12-14 · Track A · **PROVED** (Lean, standard axioms) · Source blueprint: `_Inbox/gemini/logic-unity/processed/2026-12-14-rn-universal-row1-exactness-and-horizon.md` §1 (hand proof checked by the main thread).

Lean: [`RnRow1Exactness.lean`](../../../../lean/LogicUnity/CrossRepo/RnRow1Exactness.lean), 439 lines. `lake env lean` and `lake build LogicUnity.CrossRepo.RnRow1Exactness` both pass. Every `#print axioms` lists only `propext`, `Classical.choice` and `Quot.sound`. The file has no `sorry` and no `native_decide`.

## Setting

The setting is any `presents allowed additive rows` with every row `1 ≤ k ≤ n` allowed. This covers pure and additive presentations, every `n ≥ 1`, and any extra admitted labels. Take a valid code `pattern n c` (`OriginalProblems.Patterns`) and a positive cover `covers rows n c μ`. Let `r(i) = rightmost c i` be the largest `x` with `rel c 1 i x`.

## Results (all PROVED)

| Lean name | Statement |
|---|---|
| `segment_reflect` | **General law.** Suppose `μ` is strictly increasing, `i ≤ r`, `rows 1 (μ i) b` and `μ r < b`. Then the segment `[i, r]` can be moved below `μ i`. Every coordinate outside it stays fixed. Every order atom and every row-`k` atom (`k ≤ n`, `allowed k`) among the coordinates `≤ r` keeps its truth value. |
| `no_escape` | Lemma 1. If `r` is the rightmost row-one target of `i`, no required row-`k` edge (`1 ≤ k ≤ n`) leaves `[i, r]`. |
| `not_rows1_succ_of_min` (`…'` takes any maximal `r`) | **Theorem 1.** If `μ` is coordinate-minimal at `i`, then `¬ rows 1 (μ i) (μ (r i) + 1)`. |
| `rows1_iff_le_of_min` | For `μ i ≤ b`: `rows 1 (μ i) b ↔ b ≤ μ (r i)`. |
| `hor_eq_of_min` | `RnExactHorizon.Bounded (rows 1) (μ i)` holds and `RnExactHorizon.hor (rows 1) (μ i) = μ (r i) + 1`. The horizon is finite and tight. |
| `no_accidental_of_min` | Corollary 2. For `i < j` with `¬ rel c 1 i j`, `¬ rows k (μ i) (μ j)` holds for all `1 ≤ k ≤ n`. |
| `row1_exact_of_isLeast` | For every `n ≥ 1`, a pointwise least positive cover is row-one exact: `rel c 1 i j ↔ rows 1 (μ i) (μ j)`. |
| `exact_of_isLeast_one` | Corollary 3(1). For `n = 1` (pure or additive), a pointwise least positive cover is an exact signed realization at rows 0 and 1. No `R1Calculator` is used. |
| `not_exact_iff_of_isLeast_two` | Corollary 3(2). For `n = 2`, `¬ ExactThrough rows 2 c μ` holds iff there are `i < j` with `rel c 1 i j`, `¬ rel c 2 i j` and `rows 2 (μ i) (μ j)`. |

## Proof route (differs from the blueprint in one place)

The blueprint reflects a hand-built formula Φ containing only the required edges. The Lean proof instead reflects the **full signed atomic diagram** of `μ[0..r]`. It uses `Proofs.N61.atomList`/`signedLit`/`andMatrix`, as in `RnTopTargetMinima.cover_reflect_below`. The coordinates below `i` are parameters and the block `[i, r]` is the witness tuple. The diagram is reflected from `μ r + 1` down to `μ i` through `RnFiniteDiagramCap.finite_diagram_iff`. The result is the reusable law `segment_reflect`.

Theorem 1 then follows by gluing:
- **Strict monotonicity.** On `[0, r]` it holds by atom agreement. Across `r` it holds because the moved points lie below `μ i ≤ μ r < μ y`.
- **Required edges.** Edges inside `[0, r]` hold by atom agreement. Edges entirely outside `[i, r]` are untouched. An edge from `[i, r]` to above `r` is impossible by `no_escape`.

The glued cover has `f i < μ i`, which contradicts minimality.

## Not done

The blueprint's one-line discharges of `RnTopPoint.K0_exact` and `A1_exact` were not attempted. Those statements are about specific ordinals under the hypotheses `LeastPair`/`PairsFrom`. Instantiating Theorem 1 there would need a pattern code for each configuration and a proof that the witnessing realization is coordinate-minimal. That is not a one-liner in the current API.

Blueprint §2 (`WithTop Ord` horizon, exact serial composition) is also not formalized. Only the link to the existing `RnExactHorizon.hor` is made.

## Relation to `CoreConverse` (I1-RN-CARLSON-313)

**PROVED part.** By `RnWilken313.presents_rows`, Wilken's signed relations are rows 1–2 of a presentation with language `(· ≤ 2)` and addition off. Every theorem here therefore applies to them. A pointwise least positive copy of a valid order-two code is automatically row-one exact. Its only possible failure of exactness is an accidental row-two edge inside a required row-one edge that is not required at row two (`not_exact_iff_of_isLeast_two`).

**CONJECTURE part.** For the row-one half of "refine a positive copy to an exact one", no `FiniteReflection` argument should be needed: the least copy already is the refinement. What remains is the row-two half, which matches the `FiniteExtensionReflection` target. This narrows the refinement question. It does not prove `CoreConverse`, which compares the signed relations with Carlson's recursively defined pair below `coreBound`. `RnCarlson313` already gives exact least copies for Carlson's own relations, so the two sides would meet if the least copies coincide.
