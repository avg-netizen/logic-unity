# Row 11 / Row 30 (`MIXED-MINIMA`): Exact Minima of `actN M u 8` and `actN M u 16` for `4 ↦ 2^(2^k)` and the `pairWord 4 256` Barrier

**Deliverable**: `/srv/vault/_Inbox/gemini/logic-unity/GeminiMixedPairWordFourMinima.lean` (module `LogicUnity.CrossRepo.GeminiMixedPairWordFourMinima`, checked with `/srv/vault/projects/gemini-mcp/bin/lean -j2`, `EXIT=0`, zero warnings, no `sorry`, no `native_decide`, no `RoadFiniteProofOrder`).

## Exact Lean Statements (all hypotheses shown)

```lean
theorem pairWord_four_minima {k : ℕ} (hk : 2 ≤ k) :
    (∀ M, 2 * tower k < M →
      sigN M (pairWord 4 (tower k)) = 4 ∧
      actN M (pairWord 4 (tower k)) 4 = tower k ∧
      actN M (pairWord 4 (tower k)) 8 = 2 * tower k ∧
      ∀ u, sigN M u = 4 → actN M u 4 = tower k → actN M u 8 < M →
        2 * tower k ≤ actN M u 8) ∧
    (∀ M, tower k * tower k < M →
      actN M (pairWord 4 (tower k)) 16 = tower k * tower k ∧
      ∀ u, sigN M u = 4 → actN M u 4 = tower k → actN M u 16 < M →
        tower k * tower k ≤ actN M u 16)

theorem pairWord_four_256_minima :
    (∀ M, 512 < M →
      sigN M (pairWord 4 256) = 4 ∧
      actN M (pairWord 4 256) 4 = 256 ∧
      actN M (pairWord 4 256) 8 = 512 ∧
      ∀ u, sigN M u = 4 → actN M u 4 = 256 → actN M u 8 < M →
        512 ≤ actN M u 8) ∧
    (∀ M, 65536 < M →
      actN M (pairWord 4 256) 16 = 65536 ∧
      ∀ u, sigN M u = 4 → actN M u 4 = 256 → actN M u 16 < M →
        65536 ≤ actN M u 16)

theorem pairWord_four_256_blocks_returns_descent {M : ℕ} (hM : 512 < M) :
    ¬ ∃ y, 512 ≤ y ∧ y ≤ actN M (pairWord 4 256) 8 ∧ Returns y 4
```

where `tower k := 2 ^ (2 ^ k)` and `pairWord x y := shiftWord (2 ^ y - 2 ^ x - 1)` [source].

## Scope Verdict

This **settles the claimed narrow question completely** (answering **NO** to whether `sigN M u = 4 ∧ actN M u 4 = 256` forces `65536 ≤ actN M u 8`, and determining the exact unconditional minima `2 * tower k` at index `8` and `tower k * tower k` at index `16` for all `k ≥ 2`) [Lean], which settles **one part** of Row 11 / Row 30 (`MIXED-MINIMA`) without settling whether `∃ ys, Least BOGainLimit.gainLimit ys` fails.

## What Is Still Open

- Whether the **specific** witness `u` realizing the minimal sixth entry `Triple 4 256 v` (where `v` is the least `t` with `Triple 4 256 t`, rather than an arbitrary word with `4 ↦ 256`) satisfies `actN (v + 1) u 8 = 512` or `65536 ≤ actN (v + 1) u 8`, and whether `pairWord 4 256` itself realizes `Triple 4 256 t` at any finite `t` without `Leveled` [conj].
- The overarching Row 11 question: whether `BOGainLimit.gainLimit` admits a pointwise-least chart `Least seed ys` (under `Leveled` or unconditionally) [source].

## Proof Summary & General Law

1. **Linear dyadic action of `pairWord 1 (tower k)` (`pairWord_one_pow_act`, `pairWord_one_act_two`)** [Lean]: Starting from `Width.pair_square` (Dougherty, *Critical points in an algebra of elementary embeddings, II*, Theorem 7.2(c)) [source], downward induction from `j = 2 ^ k` using `RealizeTapePointwise.stretch` and `stretch_step` proves `actN (Width.level (tower k)) (pairWord 1 (tower k)) (2 ^ j) = 2 ^ j * tower k` for all `j ≤ 2 ^ k`, and in particular `actN (Width.level (tower k)) (pairWord 1 (tower k)) 2 = 2 * tower k`.
2. **Generalizing `RoadStem256.top_row` from `k = 2` (`q = 16`) to all `k ≥ 2` (`pairWord_four_act_eight`, `pairWord_four_act_sixteen`)** [Lean]: At `N = Width.level (tower k) = tower k * tower k + 1`, applying `RoadStem256.chase` and `RoadStem256.row` at `b = 0`, `k = 2 ^ q - 16` (analogous to Dougherty, Section 8) [source] yields `Width.cell N (2 ^ q - 16) 14 = 2 ^ q - 2`. Combining `RoadStem256.prod_act` with `RoadStem256.w14` (`W 14` sends `2 ↦ 8`, `4 ↦ 16`) and `actN_fix` (`pairWord 4 q` fixes `2`) gives `actN N (pairWord 4 q) 8 = 2 * q` and `actN N (pairWord 4 q) 16 = q * q`, which transfer to every `M > 2 * q` and `M > q * q` via `actN_project`.
3. **Sharp unconditional lower bounds (`act_eight_lower_bound`, `act_sixteen_lower_bound`)** [Lean]: Any `u` with `sigN M u = 4`, `actN M u 4 = q` satisfies `2 * q ≤ actN M u 8` (when `< M`) by `stretch_step` at `n = 2`, and `q * q ≤ actN M u 16` (when `q = tower k`, `k ≥ 2`, `< M`) by transporting `jump_tower 1 : Triple 1 4 16` and applying `(Slide.zero (tower k)).square (returns_tower k)`.
4. **Obstruction to `Returns`-descent (`no_returns_four_between_tower_and_double`, `pairWord_four_256_blocks_returns_descent`)** [Lean]: For `k ≥ 3`, `Returns.no_square_cross` forbids `Returns y 4` on `(tower k, 2 * tower k]`. At `k = 3`, `pairWord 4 256` attains `512` at index `8` for every `M > 512`, so `GeminiSeedTransport.no_least_of_returns` cannot fire on `pairWord 4 256` (or any index-8 minimizer).

## `#print axioms` Output (verbatim)

```text
'LogicUnity.CrossRepo.GeminiMixedPairWordFourMinima.pairWord_one_pow_act' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiMixedPairWordFourMinima.pairWord_four_act_eight' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiMixedPairWordFourMinima.pairWord_four_act_sixteen' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiMixedPairWordFourMinima.act_eight_lower_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiMixedPairWordFourMinima.act_sixteen_lower_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiMixedPairWordFourMinima.pairWord_four_minima' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiMixedPairWordFourMinima.no_returns_four_between_tower_and_double' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiMixedPairWordFourMinima.pairWord_four_256_minima' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiMixedPairWordFourMinima.pairWord_four_256_blocks_returns_descent' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
```
