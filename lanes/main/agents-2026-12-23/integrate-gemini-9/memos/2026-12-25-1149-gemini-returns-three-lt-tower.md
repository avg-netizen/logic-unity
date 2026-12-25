# Row 11 (`MIXED-MINIMA`): Exact `Triple 3 4 t` Threshold, Proof of `Returns 256 3`, and Unconditional Classification of `Returns y 3` Below `2^(2^2059)`

**Module:** `LogicUnity.CrossRepo.GeminiMixedReturnsThreeLtTower`
**File:** `/srv/vault/_Inbox/gemini/logic-unity/GeminiMixedReturnsThreeLtTower.lean`
**Status:** `DONE` (checked with `/srv/vault/projects/gemini-mcp/bin/lean -j2`, exit code 0; zero warnings, no `sorry`, no `native_decide`, no `RoadFiniteProofOrder`, imports only repository modules `RoadStem256` and `RoadMixedMinimaResidualColumns`).

## Exact Lean Statements (with all hypotheses)

```lean
theorem orbit8 :
    sigN 257 (W 8) = 3 ∧ actN 257 (W 8) 3 = 4 ∧ actN 257 (W 8) 4 = 256

theorem triple_three_four_256 : Triple 3 4 256

theorem triple_three_four_iff {t : ℕ} : Triple 3 4 t ↔ 256 ≤ t

theorem returns_256_three : Returns 256 3

theorem not_returns_16_three : ¬ Returns 16 3

theorem returns_three_gt_256_far {y : ℕ} (hy : 256 < y) (hret : Returns y 3) :
    2 ^ (2 ^ 2059) ≤ y

theorem returns_three_iff_lt_tower {y : ℕ} (hy : y < 2 ^ (2 ^ 2059)) :
    Returns y 3 ↔ y = 4 ∨ y = 256
```

## Scope Verdict

This settles the claimed narrow question completely — proving `Triple 3 4 256` (hence the sharp threshold `Triple 3 4 t ↔ 256 ≤ t`), proving `Returns 256 3` unconditionally, and establishing the exact classification `Returns y 3 ↔ y = 4 ∨ y = 256` for all `y < 2 ^ (2 ^ 2059)` — while settling only a bounded-height `r = 3` slice of Row 11 (`MIXED-MINIMA`) overall. [Lean]

## What Is Still Open

- Whether `Returns y 3` holds for any `y ≥ 2 ^ (2 ^ 2059)` (or whether `Triple 3 j y` with `256 ≤ j` is realized at or above `2 ^ (2 ^ 2059)`). [conj]
- Exact classification of `Returns y r` below `2 ^ (2 ^ 2059)` for `4 ≤ r < 256` (in particular, which `y ∈ (5, 16)` satisfy `Returns y 4`, and which `r ∈ [4, 256)` satisfy `Returns 256 r`). [hand]
- Row 11 (`MIXED-MINIMA`) itself (`∃ ys, Least BOGainLimit.gainLimit ys` and the threshold for least copies in `RoadMixedLeastSix`). [source]

## Method Summary

- **Eighth left power at height 257 (`orbit8`, `triple_three_four_256`, `triple_three_four_iff`):** Tracing `RoadStem256Base.succ_act` and `succ_sig` backward from `RoadStem256.orbit12` (`W 12`: `2 ↦ 4 ↦ 256`) through `W 11, W 10, W 9` to `W 8 = shiftWord 7` (the same chain used inside `RoadStem256.left_powers` for Dougherty 1995, §8) yields `sigN 257 (W 8) = 3`, `actN 257 (W 8) 3 = 4`, and `actN 257 (W 8) 4 = 256`. Combining `Triple 3 4 256` with `Triple.raise` gives `256 ≤ t → Triple 3 4 t`; left-composition with `Triple 2 3 4` (`Slide.pow 1`) and `RoadMixedMinima.triple_256` gives the sharp converse `Triple 3 4 t → 256 ≤ t`. [Lean][source]
- **Unconditional `Returns 256 3` (`returns_256_sixteen`, `returns_256_four`, `returns_256_three`):** Transporting `Reaches 16 1 8` (from `half_route 2`) along `pairWord 1 16` via `Width.pair_square` and finishing with `(returns_pow 7).upper` yields `Returns 256 16`; prepending `Triple 4 16 256` (from `RoadStem256.top_row` on `W 65520`) yields `Returns 256 4`; prepending `Triple 3 4 256` yields `Returns 256 3`. [Lean]
- **Exact `< 2 ^ (2 ^ 2059)` classification (`not_returns_16_three`, `returns_three_gt_256_far`, `returns_three_iff_lt_tower`):** Values `y ∈ (4, 16) ∪ (16, 256)` are excluded by `Returns.no_square_cross` at `2^2` and `2^4`; `y = 16` is excluded because a first step `3 ↦ x ↦ 16` forces either `x = 4` (contradicting `triple_three_four_ge_256`) or `4 < x` (contradicting `Slide.square` at `2^2`). For `y > 256`, the first `256`-crossing step `Triple i j y` (`3 ≤ i < 256 ≤ j`) pulls back either via `triple_pullback_below` on `Triple 2 4 256` (case `i = 3`, feeding `Chain 2 4 2 t` into `RoadMixedMinima.Chain.column_count`, Dougherty 1993, Ann. Pure Appl. Logic 65, §2, Lemmas 2–5) or via `returns_pullback_ge` on `Returns 256 4` (case `4 ≤ i < 256`, feeding `RoadMixedMinima.four_far`), both yielding `2 ^ (2 ^ 2059) ≤ y`. [Lean][source]

## `#print axioms` Output (verbatim)

```text
'LogicUnity.CrossRepo.GeminiMixedReturnsThreeLtTower.orbit8' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.GeminiMixedReturnsThreeLtTower.triple_three_four_256' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiMixedReturnsThreeLtTower.triple_three_four_ge_256' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiMixedReturnsThreeLtTower.triple_three_four_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiMixedReturnsThreeLtTower.returns_256_sixteen' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiMixedReturnsThreeLtTower.triple_four_sixteen_256' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiMixedReturnsThreeLtTower.returns_256_four' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiMixedReturnsThreeLtTower.returns_256_three' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiMixedReturnsThreeLtTower.not_returns_16_three' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiMixedReturnsThreeLtTower.triple_pullback_below' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiMixedReturnsThreeLtTower.returns_pullback_ge' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiMixedReturnsThreeLtTower.triple_three_ge_256_far' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiMixedReturnsThreeLtTower.triple_four_to_256_far' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiMixedReturnsThreeLtTower.returns_three_gt_256_far' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiMixedReturnsThreeLtTower.returns_three_iff_lt_tower' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
```
