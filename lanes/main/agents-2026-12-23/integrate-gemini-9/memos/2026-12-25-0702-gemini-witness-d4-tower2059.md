# WITNESSES (F) (`d = 4`): Unconditional `Fork q 4` Lower Bound `2^(2^2059)` and Raised-Family Closure for `q + n < 2^2059`

**File**: `/srv/vault/_Inbox/gemini/logic-unity/GeminiWitnessForwardD4Tower2059.lean` (`LogicUnity.CrossRepo.GeminiWitnessForwardD4Tower2059`)
**Check**: `/srv/vault/projects/gemini-mcp/bin/lean -j2 /srv/vault/_Inbox/gemini/logic-unity/GeminiWitnessForwardD4Tower2059.lean` → exit 0, 0 warnings, 0 `sorry`, 0 `native_decide`, no `RoadFiniteProofOrder` [Lean].

## Main Theorems (exact Lean statements, all hypotheses)

```lean
-- Unconditional (no Leveled) scaled four_far lower bound:
theorem d4_triple_ge_tower2059 {q y z : ℕ} (hdvd : 8 ∣ q)
    (hy : 2 ^ (q + 8) ≤ y) (hyz : y < z)
    (htr : Triple (2 ^ (q + 4)) y z) :
    2 ^ (2 ^ 2059) ≤ z

theorem no_fork_d4_lt_tower2059 {q n : ℕ} (hdvd : 8 ∣ q) (hqn : q + n < 2 ^ 2059) :
    ¬ Fork q 4 n

theorem firstFork_d4_ge_tower2059 {q z₀ : ℕ} (hdvd : 8 ∣ q) (hf : FirstFork q 4 z₀) :
    2 ^ (2 ^ 2059) ≤ z₀

-- Conditional on Leveled (RealizeCompletion.Raised.Every):
theorem four_every_lt_tower2059 {q n : ℕ} (h : Range q 4 n) (H : Leveled)
    (hqn : q + n < 2 ^ 2059) :
    Every H q 4 n

theorem four_every_of_base_lt_pow2058 {q n : ℕ} (h : Range q 4 n) (H : Leveled)
    (hq : q < 2 ^ 2058) :
    Every H q 4 n
```

**Scope**: This settles the claimed narrow question completely — closing `¬ Fork q 4 n` unconditionally for all `8 ∣ q` with `q + n < 2^2059` and closing `Every H q 4 n` under `Leveled` for all `Range q 4 n` with `q + n < 2^2059` (extending `d = 4` from `n ≤ 32` to `q + n < 2^2059`, including `n = 33, 34, …` and all bases `q < 2^2058`) — while settling only a bounded `d = 4` slice of the full `WITNESSES (F)` open target (`BLOCKED-OPUS56.md` Rows 2, 8, 27) [Lean].

## What Is Still Open

1. **`d = 4` at or above `2^2059`**: `Fork q 4 n` and `Every H q 4 n` for `q + n ≥ 2^2059` remain open [Lean]. Note that Dougherty (1993) [source] constructs `A_4` at level `q_4` far above `2^(2^2059)` (giving `Triple 16 256 z` for some finite `z ≥ 2^(2^2059)` if `q_4` exists in the free algebra), so `¬ Fork q 4 n` cannot hold for *all* `n` without hitting `FirstFork q 4 z₀` [hand]; closing `Every H q 4 n` past `z₀` would require handling actual forks rather than ruling them out [conj].
2. **Higher `d ≥ 8`**: `d = 8` for `n ≥ 65` and general `d ≥ 16` for `n ≥ 4d` remain open (`GeminiWitnessForwardD4ThirtyTwo.lean` / `DotWitnessForkRecordBoundaryEvery.lean` still cover only `n < 4d`, plus `d = 4` now up to `q + n < 2^2059`) [source][Lean].
3. **Removing `Leveled`**: All `Every H q d n` results (including `four_every_lt_tower2059`) remain conditional on `H : Leveled`; removing `Leveled` is still open [source][Lean].

## Proof Mechanism (General Law)

- **Zero-fixing dyadic scaling (`Scale0`)**: Every constructor of `RealizeTapePointwise.Scale` (`zero`, `restrict`, `add`, `pow`, `mul`, `divides`) preserves `0` (`actN N f 0 = 0`), giving `Scale0.divides : 2 ^ n ∣ p → Scale0 p (2 ^ n)` [Lean].
- **Scaled column-4 seed (`quad_zero_pow`)**: Applying `Scale0 q 4` (`4 ∣ q`) to `.gen` (`0 ↦ 1 ↦ 2 ↦ 4` via `generator_small`) produces `Quad 0 (2^q) (2^(q+1)) (2^(q+2))` unconditionally [Lean].
- **Transport + `Triple.raise` + `Chain.column_count`**: Given `8 ∣ q`, `2^(q+8) ≤ y < z`, and `Triple (2^(q+4)) y z`, raising `Fork q 2 8` (`2^(q+2) ↦ 2^(q+4) ↦ 2^(q+8)`) and `triple_q1_q2_q8` (`2^(q+1) ↦ 2^(q+2) ↦ 2^(q+8)`, lifted from `RoadStem256.triple_two_four`) to `y` via `Triple.raise` and transporting twice yields `Triple (2^(q+1)) y z`, forming a length-2 `Chain (2^(q+1)) (2^(q+2)) 2 z` [Lean]. Applying `Chain.column_count` (`RoadMixedMinimaResidualColumns.lean`, `C2 (2^2) = 2059`) against `jump_pow q` and `quad_zero_pow` yields `2^(2^2059) ≤ z` for **all** `y ≥ 2^(q+8)` at once [Lean].
- **Closing `d = 4` (`big_cross_d4_ge_tower2059`, `not_tight_d4_ge_tower2059`)**: The same `Triple.raise` + `back_interval` + `back_exp` transport reduces any `Cross (4 * 2^(q+4)) (2^(q+8)) z` to `Triple (2^(q+4)) y z` with `2^(q+8) ≤ y < z`, forcing `2^(2^2059) ≤ z` and hence `Tight H q 4 f` and `Every H q 4 n` for all `Range q 4 n` with `q + n < 2^2059` [Lean].

## Verbatim `#print axioms` Output

```text
'LogicUnity.CrossRepo.GeminiWitnessForwardD4Tower2059.Scale0.divides' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.GeminiWitnessForwardD4Tower2059.quad_zero_pow' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.GeminiWitnessForwardD4Tower2059.triple_q1_q2_q8' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.GeminiWitnessForwardD4Tower2059.d4_triple_ge_tower2059' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.GeminiWitnessForwardD4Tower2059.fork_d4_ge_tower2059' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.GeminiWitnessForwardD4Tower2059.no_fork_d4_lt_tower2059' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.GeminiWitnessForwardD4Tower2059.no_fork_0_d4_lt_tower2059' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.GeminiWitnessForwardD4Tower2059.firstFork_d4_ge_tower2059' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.GeminiWitnessForwardD4Tower2059.big_cross_d4_ge_tower2059' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.GeminiWitnessForwardD4Tower2059.no_big_cross_d4_lt_tower2059' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.GeminiWitnessForwardD4Tower2059.not_tight_d4_ge_tower2059' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.GeminiWitnessForwardD4Tower2059.tight_d4_lt_tower2059' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.GeminiWitnessForwardD4Tower2059.four_every_lt_tower2059' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.GeminiWitnessForwardD4Tower2059.four_every_of_base_lt_pow2058' depends on axioms: [propext, Classical.choice, Quot.sound]
```
