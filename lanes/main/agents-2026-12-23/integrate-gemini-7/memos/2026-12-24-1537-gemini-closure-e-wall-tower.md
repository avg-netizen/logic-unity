# CLOSURE on `E`: Exact First Wall Above `l_ω = ε₀ · ω³`, Complete Finite-Exponent Wall-Step Tower, and Limit Breakdown at `ε₀ · ω^ω`

- **Date:** 2026-12-24
- **Target:** Row 5 of `/srv/vault/projects/logic-unity/lanes/main/BLOCKED-OPUS56.md` (`CLOSURE on E`, `S_E = C_E`), immediately beyond `2026-12-24-1512-gemini-closure-e-limit-walls.md` (`GeminiClosureELimitWalls.lean`)
- **Claim file:** `/srv/vault/_Inbox/gemini/logic-unity/claims/2026-12-24-1537-gemini-closure-e-wall-tower.md`
- **Lean module:** `LogicUnity.CrossRepo.GeminiClosureEWallTower`
- **Lean file:** `/srv/vault/_Inbox/gemini/logic-unity/GeminiClosureEWallTower.lean` (standalone against the repo as it is; compiles cleanly with `/srv/vault/projects/gemini-mcp/bin/lean -j2`, exit code 0, zero warnings, zero `sorry`, zero `native_decide`)

---

## 1. Executive Summary

The prior memo (`2026-12-24-1512-gemini-closure-e-limit-walls.md`) proved that the `+ D` wall-step law breaks down at the second limit `l_ω = ε₀ · ω³` (`Reach l_ω (l_ω + D + 1)` and `¬ Guard (l_ω + D) (l_ω + D)`), and conjectured that the first wall above `l_ω` would be `l_ω + W₁ = ε₀ · ω³ + ε₀ · ω² + ε₀ · ω + 3`.

**That conjecture is false.** The actual first wall above `l_ω = ε₀ · ω³` is just one step past `l_ω + D`:
$$W_2 = l_\omega + D + 1 = \varepsilon_0 \cdot \omega^3 + \varepsilon_0 \cdot \omega + 4.$$
More generally, we prove unconditionally in ZFC (and check in Lean) the **complete finite-exponent wall-step tower** for all `k : ℕ`:
- `δ k := ε₀ · ω + 2 + k`
- `WT 0 := ε₀ · ω + 2`, `DT k := WT k + 1`, `LT k := DT k · ω = ε₀ · ω^(k + 2)`
- `WT (k + 1) := LT k + δ (k + 1) = ε₀ · ω^(k + 2) + ε₀ · ω + 2 + (k + 1)`

For every `k : ℕ`:
1. `Wall (WT k)` holds unconditionally (`wall_WT`).
2. Wall periodicity `Wall (DT k · n + r) ↔ Wall r` holds for all `n : ℕ` and ordinals `r` (`wall_DT_mul_add_iff`).
3. `Reach (LT k) (WT (k + 1))` holds (`reach_LT_WT`), and no ordinal `t ∈ [LT k, WT (k + 1))` is guarded (`not_guard_LT_lt_WT`, `not_wall_LT_lt_WT`). Thus `WT (k + 1)` is the **exact first wall** above `LT k = ε₀ · ω^(k + 2)`.

Passing to the supremum `L_ω := ε₀ · ω^ω = ⨆ k : ℕ, LT k`:
4. `ClosedUnderD L_ω` holds (`closedUnderD_LOmTower`).
5. `Reach L_ω (L_ω + δ (k + 1))` holds for every `k : ℕ` (`reach_LOmTower_add_delta`), and taking the finite-set supremum yields `Reach L_ω (L_ω + (ε₀ · ω + ω))` (`reach_LOmTower_add_omega`).
6. No ordinal `t ∈ [L_ω, L_ω + (ε₀ · ω + ω))` is guarded or a wall (`not_guard_LOmTower_lt_add_omega`, `not_wall_LOmTower_lt_add_omega`).

### Plain Statement of Scope and Limitations

This result is **strictly weaker than full Row 5 (`S_E = C_E`)**:
- It settles the exact wall-step law across the entire finite-exponent tower `ε₀ · ω^(k+2)` (`k < ω`) and proves reachability/unguardedness up to `L_ω + (ε₀ · ω + ω)` where `L_ω = ε₀ · ω^ω`.
- It does **not** prove `S_E = C_E` across all ordinals, nor does it yet decide whether `L_ω + (ε₀ · ω + ω)` itself is a `Wall` (see Section 4 for the exact next frontier).
- No numerical values below `ε₀` or Wilken paper table entries were used; all ordinal arithmetic is symbolic above `ε₀`.

---

## 2. Graded Claims Table

| # | Claim | Grade | Lean Theorem / Location |
|---|---|---|---|
| 1 | `LT k = ε₀ · ω^(k+2)` and `WT (k+1) = ε₀ · ω^(k+2) + ε₀ · ω + 2 + (k+1)` for all `k : ℕ` | **Lean-checked** | `LT_eq`, `WT_succ_eq` |
| 2 | General wall theorem: for any `ClosedUnderD L` and `1 ≤ k`, `GuardBoth L (L + δ k) → Wall (L + δ k)` | **Lean-checked** | `wall_of_guardBoth` |
| 3 | `ShiftChain` inductive lower bound: `Wall (WT k)` + `ShiftChain k` lower bound + `Reach (LT k) (WT (k+1))` implies `GuardBoth (LT k) (WT (k+1))` | **Lean-checked** | `shiftChain_step_lower`, `guardBoth_of_shiftChain` |
| 4 | Symmetric `E`-transfer `AgreeBelow A B R`: base `AgreeBelow A B D`, successor step `AgreeBelow A B R → AgreeBelow A B (R + 1)` under `Reach A (A + R)` and `Reach B (B + R)`, and block-embedding `reach_of_blocks` | **Lean-checked** | `agreeBelow_base`, `agreeBelow_succ`, `reach_of_blocks` |
| 5 | Infinite finite-exponent wall tower: `∀ k : ℕ, Wall (WT k)` | **Lean-checked** | `wall_WT` |
| 6 | Exact periodicity at every level: `∀ k n : ℕ, ∀ r : O, Wall (DT k * n + r) ↔ Wall r` | **Lean-checked** | `wall_DT_mul_add_iff` |
| 7 | Exact first wall above `LT k`: `Reach (LT k) (WT (k+1))` and `∀ t ∈ [LT k, WT (k+1)), ¬ Guard t t` (and `¬ Wall t`) | **Lean-checked** | `reach_LT_WT`, `not_guard_LT_lt_WT`, `not_wall_LT_lt_WT` |
| 8 | **Refutation of `l_ω + W₁` conjecture:** `W₂ = ε₀ · ω³ + D + 1 = ε₀ · ω³ + ε₀ · ω + 4` is a `Wall`, and `[ε₀ · ω³, ε₀ · ω³ + D + 1)` contains no guarded ordinal | **Lean-checked** | `wall_W2`, `not_guard_lOm_lt_W2` |
| 9 | `L_ω = ε₀ · ω^ω` is `ClosedUnderD` | **Lean-checked** | `closedUnderD_LOmTower` |
| 10 | `∀ k : ℕ, Reach L_ω (L_ω + δ (k+1))` and `Reach L_ω (L_ω + (ε₀ · ω + ω))` | **Lean-checked** | `reach_LOmTower_add_delta`, `reach_LOmTower_add_omega` |
| 11 | No ordinal `t ∈ [L_ω, L_ω + (ε₀ · ω + ω))` is guarded or a wall | **Lean-checked** | `not_guard_LOmTower_lt_add_omega`, `not_wall_LOmTower_lt_add_omega` |
| 12 | `L_ω + (ε₀ · ω + ω)` is NOT a `Wall` (or is a `Wall`?) — first wall above `L_ω` | **Conjecture** | Open; see Section 4 |

---

## 3. Proof Architecture

1. **General `Wall` above any `ClosedUnderD L` (`Section 2`):**
   We parameterize the `mulL` / `push_multiples_at_L` / `E_eq_of_L_lt_y_le_L_add_eps0_mul_omega` rigidity machinery from `GeminiClosureELimitWalls.lean` over an arbitrary `(L W : O)` with `ClosedUnderD L` and `GuardBoth L W`. For any `k ≥ 1`, `GuardBoth L (L + δ k)` yields `Wall (L + δ k)` (`wall_of_guardBoth`):
   - `y i ≤ L`: fixed by cofinal walls below `L`.
   - `L < y i ≤ L + ε₀ · ω`: fixed by parameterized `E_eq_of_L_lt_y_le_L_add_eps0_mul_omega`.
   - `y i = L + ε₀ · ω + 1`: fixed by applying `E_eq_of_L_lt_y_le_L_add_eps0_mul_omega` to the image of `shiftRow_L`.
   - `L + δ 0 ≤ y i ≤ L + δ k`: write `y i = L + δ j` (`j ≤ k`); `shiftRow_ge_above_L` gives `L + δ 0 ≤ f (L + δ 0)` and `j` strict-monotonicity steps give `y i ≤ f (y i) = x i`, hence `x i = y i`.

2. **`ShiftChain` Hierarchy (`Section 3`):**
   A `ShiftChain m a` is a strictly increasing sequence `a 0 < a 1 < ... < a (m + 3)` with `E 1 (a 1, a 2) (a 2, a 3)` and `Reach (a 0) (a (m + 3))`.
   - Base `m = 0`: `WT 0 ≤ a 3` directly from `eps0_mul_omega_lt_y_of_proper_move`.
   - Step `k → k + 1`: given `Wall (WT k)` and `∀ a, ShiftChain k a → WT k ≤ a (k + 3)`, any `ShiftChain (k + 1) a` satisfies `DT k · n ≤ a 0` for every `n : ℕ` (if `a 0 ≤ DT k · n + WT k`, then `Wall (DT k · n + WT k)` traps `a (k + 4) ≤ DT k · n + WT k`, while shifting `ShiftChain k` down by `DT k · n` forces `DT k · n + WT k ≤ a (k + 3) < a (k + 4)`, contradiction). Taking the supremum over `n` gives `LT k ≤ a 0`, and `shiftChain_above_L` then gives `WT (k + 1) ≤ a (k + 4)`.
   - Instantiating on `V = {LT k, LT k + ε₀·ω, LT k + ε₀·ω + 1, LT k + δ 0, ..., LT k + δ (k + 1)}` with `Reach (LT k) (WT (k + 1))` yields `GuardBoth (LT k) (WT (k + 1))`.

3. **Symmetric `E`-Transfer `AgreeBelow A B R` (`Section 4`):**
   We package five symmetric transfer properties below offset `R`: unpinned `iff_E`, and pinned drops `drop_eq_A`/`drop_eq_B` (when `u j = A`/`B`) and `drop_gt_A`/`drop_gt_B` (when `A < u j` or `B < u j`, with arbitrary lower pin `p₀ < B` or `p₀ < A`).
   - `agreeBelow_base`: holds at `R = D` for any two `ClosedUnderD` limits via `E_L_iff_eps0` and `E_L_drop_pin`.
   - `agreeBelow_succ`: given `AgreeBelow A B R`, `Reach A (A + R)`, and `Reach B (B + R)` (`0 < R`), transfers all five properties at roof `R` to obtain `AgreeBelow A B (R + 1)`.
   - `reach_of_blocks`: given `AgreeBelow A B (R + 1)`, `Reach A (A + R)`, and cofinal walls `w < B` with `(w + 1) + (A + R) < B`, builds a response witnessing `Reach B (B + R + 1)`.

4. **Simultaneous Finite-Exponent Induction & `L_ω` Limit (`Sections 5–6`):**
   - `tower_inv` proves by induction on `k` that `Wall (WT k)`, `ShiftChain k` lower bound, `ClosedUnderD (LT j)` (`j < k`), and `Reach (LT j) (WT (j + 1))` all hold simultaneously.
   - At `L_ω = ε₀ · ω^ω`, `reach_and_agree_lift` lifts `Reach (LT k) (LT k + δ (k + 1))` to `Reach L_ω (L_ω + δ (k + 1))` for every `k : ℕ`, and `reach_LOmTower_add_omega` takes the finite-set supremum to obtain `Reach L_ω (L_ω + (ε₀ · ω + ω))`.

---

## 4. Next Frontier

At `L_ω = ε₀ · ω^ω`, the finite-step offsets `δ (k + 1) = ε₀ · ω + 2 + (k + 1)` have now accumulated into a **limit** offset `ε₀ · ω + ω`:
- Can `L_ω + (ε₀ · ω + ω)` be guarded by a finite `PosMap` set `V ⊆ [0, L_ω + (ε₀ · ω + ω)]`? Because `V` is **finite**, any `V ⊆ [0, L_ω + (ε₀ · ω + ω)]` contains only finitely many points in `[L_ω + ε₀ · ω, L_ω + ε₀ · ω + ω)`, so its `ShiftChain`-depth is bounded by some finite `K : ℕ` — suggesting that `L_ω + (ε₀ · ω + ω)` itself may NOT be guarded by a finite `ShiftChain`, and that either a new finite `E`-witness (e.g., involving `Reach L_ω (L_ω + ε₀ · ω + ω)` directly or `L_ω + ε₀ · ω + ω + 1`) is needed, or `Reach L_ω (L_ω + ε₀ · ω + ω + 1)` holds as well.
- Determining the exact first wall above `L_ω = ε₀ · ω^ω` is the clean next sub-target on Row 5.

---

## 5. Verification & Verbatim `#print axioms` Output

Command:
```bash
/srv/vault/projects/gemini-mcp/bin/lean -j2 /srv/vault/_Inbox/gemini/logic-unity/GeminiClosureEWallTower.lean
```
Result: `EXIT=0`, zero warnings, `grep -nE "\bsorry\b|\bnative_decide\b|\baxiom\b"` returns no matches.

Verbatim output:
```text
'LogicUnity.CrossRepo.GeminiClosureEWallTower.wall_WT' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.GeminiClosureEWallTower.wall_DT_mul_add_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiClosureEWallTower.reach_LT_WT' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.GeminiClosureEWallTower.not_guard_LT_lt_WT' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiClosureEWallTower.wall_W2' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.GeminiClosureEWallTower.not_guard_lOm_lt_W2' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiClosureEWallTower.closedUnderD_LOmTower' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiClosureEWallTower.reach_LOmTower_add_delta' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiClosureEWallTower.reach_LOmTower_add_omega' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiClosureEWallTower.not_guard_LOmTower_lt_add_omega' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
```
