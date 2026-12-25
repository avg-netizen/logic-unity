# Row 11 / Row 30 (`MIXED-MINIMA`): Exact Classification of `Returns y 1` and Barrier on `Returns y 4`

**Date:** 2026-12-25 · **Module:** `LogicUnity.CrossRepo.GeminiMixedReturnsBarrier` (`/srv/vault/_Inbox/gemini/logic-unity/GeminiMixedReturnsBarrier.lean`) · **Status:** DONE (compiles cleanly with `/srv/vault/projects/gemini-mcp/bin/lean -j2`, EXIT=0, no `sorry`, no `native_decide`).

## Exact Lean statements of the main theorems (all hypotheses shown)

```lean
theorem returns_one_iff {y : ℕ} :
    Returns y 1 ↔ ∃ k : ℕ, y = 2 ^ (2 ^ k)

theorem Returns.square_barrier {n c y : ℕ} (hq : Returns (2 ^ n) 1)
    (hc : 0 < c) (hcq : c < 2 ^ n) (hqy : 2 ^ n < y) (hy : Returns y c) :
    2 ^ n * 2 ^ n ≤ y

theorem returns_gt_16_double_exp {c y : ℕ} (hc : 0 < c) (hc16 : c < 16) (hy16 : 16 < y)
    (hy : Returns y c) : ∃ k : ℕ, 3 ≤ k ∧ y = 2 ^ (2 ^ k)

theorem returns_256_four : Returns 256 4

theorem not_returns_512_four : ¬ Returns 512 4

theorem returns_four_ge_65536 {y : ℕ} (h512 : 512 ≤ y) (hy : Returns y 4) :
    65536 ≤ y ∧ ∃ k : ℕ, 4 ≤ k ∧ y = 2 ^ (2 ^ k)
```

**Verdict:** This settles the narrow question completely (`Returns y 1` is classified for all `y : ℕ`, `Returns 256 4` holds, `Returns y 4` fails for all `256 < y < 65536` including `y = 512`, and every `y > 16` with `Returns y 4` must be `2 ^ (2 ^ k)` with `k ≥ 3`), and settles only a partial obstruction to the `Returns`-descent route (`GeminiSeedTransport.no_least_of_returns`) for Row 11 / Row 30 (`MIXED-MINIMA`) without deciding whether the seed has a pointwise-least admitted chart [Lean].

## What is still open

- **Row 11 (`MIXED-MINIMA`):** Whether `∃ ys, Least BOGainLimit.gainLimit ys` (and `MixedLeast`) holds under `Leveled`, and all five `Step` conditions of `RoadMixedSeedCriterion.seed_criterion` [source: `ROW-11-LEAST-COPIES.md`].
- **Higher `Returns y 4`:** Whether `Returns (2 ^ (2 ^ k)) 4` holds for `k ≥ 4` (first open case: `y = 65536`), and whether any witness `u` of `Triple 4 256 v` satisfies `65536 ≤ actN (v + 1) u 8` (required to instantiate `GeminiSeedTransport.no_least_of_returns` now that `y < 65536` is excluded) [Lean].

## Summary of results

1. **Double-exponential `Returns` from `1` (`returns_one_of_double_exp`, `triple_one_double_exp`, `returns_one_iff`) [Lean]:** Unconditionally (no `Leveled`), `Returns y 1 ↔ ∃ k : ℕ, y = 2 ^ (2 ^ k)`, matching `RealizeTapePointwise.returns_iff` (`Returns y 0 ↔ ∃ n : ℕ, y = 2 ^ n`). The forward direction lifts power-of-two return chains `PowChain (2 ^ k) 0` inductively via `Width.pair_square` and exact power-of-two action (`pair_square_pow_act`), giving `Triple 1 (2 ^ (2 ^ k)) (2 ^ (2 ^ (k + 1)))` for all `k : ℕ`.
2. **General square barrier (`Returns.square_barrier`) [Lean]:** Whenever `Returns (2 ^ n) 1` and `0 < c < 2 ^ n < y`, any chain witnessing `Returns y c` must cross `2 ^ n` via a `Triple x_i x_{i+1} y` with `0 < x_i < 2 ^ n ≤ x_{i+1}`, to which `Slide.square (Slide.zero (2 ^ n))` applies and forces `2 ^ n * 2 ^ n ≤ y`.
3. **Consequences for `c = 4` and Row 11 / Row 30 (`triple_four_16_256`, `returns_256_four`, `returns_gt_16_double_exp`, `not_returns_four_between_16_256`, `not_returns_four_between_256_65536`, `not_returns_512_four`, `returns_four_ge_65536`) [Lean]:**
   - `Returns 256 4` holds unconditionally, combining `Triple 4 16 256` (extracted from `RoadStem256.top_row`) with `Returns 256 16` (from lifting `PowChain 4 0`).
   - For any `0 < c < 16 < y`, `Returns y c` forces `y = 2 ^ (2 ^ k)` with `k ≥ 3`.
   - Consequently `¬ Returns y 4` for all `16 < y < 256` and all `256 < y < 65536`; in particular `¬ Returns 512 4`. Any instantiation of `GeminiSeedTransport.no_least_of_returns` (which asks for `512 ≤ y ≤ actN (v + 1) u 8` and `Returns y 4`) therefore cannot fire at the `finite_gap` floor `y = 512` and requires `65536 ≤ y ≤ actN (v + 1) u 8` with `y = 2 ^ (2 ^ k)`, `k ≥ 4`.

## `#print axioms` output

```text
'LogicUnity.CrossRepo.GeminiMixedReturnsBarrier.PowChain.toReturns' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.GeminiMixedReturnsBarrier.pair_square_pow_act' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.GeminiMixedReturnsBarrier.PowChain.lift' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.GeminiMixedReturnsBarrier.returns_one_of_double_exp' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.GeminiMixedReturnsBarrier.triple_one_double_exp' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.GeminiMixedReturnsBarrier.Returns.square_barrier' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.GeminiMixedReturnsBarrier.returns_one_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.GeminiMixedReturnsBarrier.triple_four_16_256' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.GeminiMixedReturnsBarrier.returns_256_four' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.GeminiMixedReturnsBarrier.returns_gt_16_double_exp' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.GeminiMixedReturnsBarrier.not_returns_four_between_16_256' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.GeminiMixedReturnsBarrier.not_returns_four_between_256_65536' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.GeminiMixedReturnsBarrier.not_returns_512_four' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.GeminiMixedReturnsBarrier.returns_four_ge_65536' depends on axioms: [propext, Classical.choice, Quot.sound]
```
