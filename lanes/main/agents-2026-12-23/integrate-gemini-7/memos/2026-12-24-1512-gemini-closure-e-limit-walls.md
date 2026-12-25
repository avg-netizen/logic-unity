# CLOSURE on E: Limits of Walls Beyond `ε₀ · ω²` and Breakdown of the `+ D` Wall-Step at `ε₀ · ω³`

- **Date**: 2026-12-24
- **Target**: Row 5 of `/srv/vault/projects/logic-unity/lanes/main/BLOCKED-OPUS56.md` (`CLOSURE on E`, `S_E = C_E`), advancing immediately beyond Row 26 (`GeminiClosureEFirstLimit.lean`).
- **Lean Deliverable**: `/srv/vault/_Inbox/gemini/logic-unity/GeminiClosureELimitWalls.lean` (`LogicUnity.CrossRepo.GeminiClosureELimitWalls`, 3,556 lines, compiles cleanly against the repo as-is with `/srv/vault/projects/gemini-mcp/bin/lean -j2`, exit code 0, zero warnings, zero `sorry`, zero `native_decide`, standard axioms `[propext, Classical.choice, Quot.sound]` only).
- **Claim File**: `/srv/vault/_Inbox/gemini/logic-unity/claims/2026-12-24-1512-gemini-closure-e-limit-walls.md`

---

## Executive Summary

This memo resolves the next ordinal stage of `CLOSURE on E` (`S_E = C_E`) unconditionally in ZFC, from the first limit of walls `l₁ = D · ω = ε₀ · ω²` up through the first limit of limits of walls `l_ω = D₁ · ω = l₁ · ω = ε₀ · ω³`:

1. **General `ClosedUnderD L` transfer theorem (`Lean-checked`)**: Any positive ordinal `L` with cofinal walls `w` satisfying `w + 1 + D < L` (where `D = ε₀ · ω + 3`) inherits the full `E`-transfer with `ε₀` on `[L, L + ε₀ · ω + 2]`, `Reach L (L + D)`, the shifted shift-row `shiftRow_L`, unguardedness on `[L, L + ε₀ · ω + 2]`, and the no-crossing-pin theorem `no_move_across_L`.
2. **Complete wall classification below `l_ω = ε₀ · ω³` (`Lean-checked`)**: Setting `W₁ = l₁ + D = ε₀ · ω² + ε₀ · ω + 3` and `D₁ = W₁ + 1`, we prove `Wall W₁`, full periodicity `Wall (D₁ · n + r) ↔ Wall r`, and the wall-step theorem `Wall (l₁ · (n + 1) + D)` and `Wall (l₁ · (n + 1) + D + 1 + q) ↔ Wall q` for every finite multiple `n : ℕ`. Consequently, `l_ω = D₁ · ω = ε₀ · ω³` satisfies `ClosedUnderD l_ω`.
3. **Genuine breakdown of the `+ D` wall-step law at `l_ω = ε₀ · ω³` (`Lean-checked`)**: Unlike `l₁`, where `l₁ + D` is a wall, at the second-order limit of walls `l_ω = ε₀ · ω³` we prove unconditionally in ZFC:
   - `Reach l_ω (l_ω + D + 1)`
   - `¬ Guard (l_ω + D) (l_ω + D)`
   - `¬ HardWallE (l_ω + D)`
   - `¬ Wall (l_ω + D)`
   - `∀ t, l_ω ≤ t → t ≤ l_ω + D → ¬ Guard t t`

**Plain statement of limitations**: This does **not** close Row 5 (`S_E = C_E`) in full. It advances the proved wall structure from `ε₀ · ω²` to `ε₀ · ω³` and refutes the naive hypothesis that every limit of walls `L` acquires a wall at `L + D`. Determining the first wall strictly above `l_ω` (conjecturally `l_ω + W₁ = l_ω + l₁ + D`, matching the Cantor-normal-form hierarchy of limits of walls) remains open.

---

## Graded Claims Table

| Claim | Lean Identifier(s) | Grade |
|---|---|---|
| Ordinal identities `l₁ = ε₀ · ω²`, `D₁ · n + l₁ = l₁ · (n + 1)`, `l_ω = l₁ · ω = ε₀ · ω³` | `l1_eq_eps0_mul_omega_sq`, `D1_mul_add_l1`, `lOm_eq_l1_mul_omega`, `lOm_eq_eps0_mul_omega_cube` | **Lean-checked** |
| General prefix-replacement lemma: any fixed prefix `≤ p` replaces `p` in `E (n - j + 1) (cons p …) (cons p …)` | `E_replace_fixed_prefix_with_lower` | **Lean-checked** |
| For any `ClosedUnderD L`: `E`-transfer `E m (L + a) (L + b) ↔ E m (ε₀ + a) (ε₀ + b)` for `0 < b m ≤ ε₀ · ω + 2` | `E_L_iff_eps0` | **Lean-checked** |
| For any `ClosedUnderD L`: dropping fixed pins `< L` preserves `E` into `ε₀ + (· - L)` up to `L + ε₀ · ω + 2` | `E_L_drop_pin` | **Lean-checked** |
| For any `ClosedUnderD L`: `Reach L (L + D)`, `shiftRow_L`, `∀ t ∈ [L, L + ε₀ · ω + 2], ¬ Guard t t`, and `no_move_across_L` | `reach_L_add_D`, `shiftRow_L`, `not_guard_between_L`, `no_move_across_L` | **Lean-checked** |
| `ClosedUnderD l₁` and `Wall W₁` (`W₁ = l₁ + D = ε₀ · ω² + ε₀ · ω + 3`) | `closedUnderD_l1`, `wall_W1` | **Lean-checked** |
| Full periodicity below `l_ω`: `Wall (D₁ · n + r) ↔ Wall r`, `Wall (l₁ · (n + 1) + D)`, `Wall (l₁ · (n + 1) + D + 1 + q) ↔ Wall q` | `wall_D1_mul_add`, `wall_l1_mul_succ_add_D`, `wall_l1_mul_succ_add_D_add` | **Lean-checked** |
| `ClosedUnderD l_ω` for `l_ω = D₁ · ω = ε₀ · ω³` | `closedUnderD_lOm` | **Lean-checked** |
| Breakdown at `l_ω`: `Reach l_ω (l_ω + D + 1)` | `reach_lOm_add_D_succ` | **Lean-checked** |
| Breakdown at `l_ω`: `¬ Guard (l_ω + D) (l_ω + D)`, `¬ HardWallE (l_ω + D)`, `¬ Wall (l_ω + D)` | `not_guard_lOm_add_D`, `not_hardWallE_lOm_add_D`, `not_wall_lOm_add_D` | **Lean-checked** |
| No guarded ordinal in `[l_ω, l_ω + D]` | `not_guard_lOm_le_add_D` | **Lean-checked** |
| First wall above `l_ω` is `l_ω + W₁ = l_ω + l₁ + D` (and more generally, a limit of order-`k` limits of walls steps by `+ W_k`) | — | **Conjecture** |

---

## Technical Overview

### 1. General `ClosedUnderD L` Framework and `E_replace_fixed_prefix_with_lower`

Define:
```lean
def ClosedUnderD (L : O) : Prop :=
  0 < L ∧ ∀ e < L, ∃ w, e ≤ w ∧ Wall w ∧ w + 1 + D < L
```
Using well-founded induction on `c ≤ ε₀ · ω + 2`, we prove jointly (`E_L_iff_eps0_joint`) that for any `ClosedUnderD L`:
- **Part A (`E_L_iff_eps0`)**: `E m (fun s => L + a s) (fun s => L + b s) ↔ E m (fun s => ε₀ + a s) (fun s => ε₀ + b s)` whenever `Shape m a b` and `0 < b m ≤ ε₀ · ω + 2` (excluding only the single degenerate case `m = 0 ∧ a 0 = 0`, where `Reach L (L + b 0)` holds while `Reach ε₀ (ε₀ + b 0)` also holds).
- **Part B (`E_L_drop_pin`)**: Any `E n u v` with fixed prefix `u i = v i < L` (`i < j`), `L ≤ u j`, and `v n ≤ L + (ε₀ · ω + 2)` drops the `< L` prefix to `E (n - j) (ε₀ + (u (j + ·) - L)) (ε₀ + (v (j + ·) - L))`.

A clean structural lemma, `E_replace_fixed_prefix_with_lower`, proved directly by well-founded induction on the top ordinate `v n`, replaces a single fixed pin `p` in `E (n - j + 1) (cons p u_tail) (cons p v_tail)` with any strictly increasing fixed prefix `u 0, …, u (j - 1) ≤ p`. This avoids ad-hoc lower-pin lemmas in both `keep_L_to_eps0` (Section 1) and `keep_lOm_to_l1` / `reach_lOm_add_D_succ` (Section 3).

### 2. Walls Below `l_ω = ε₀ · ω³`

Because `l₁ = D · ω` satisfies `ClosedUnderD l₁`, the 5-point guard `{l₁, l₁ + ε₀ · ω, l₁ + ε₀ · ω + 1, l₁ + ε₀ · ω + 2, l₁ + D}` forces `W₁ ≤ g W₁ ∧ l₁ ≤ g l₁` (`guard_l1_add_D_both`), and the full `wall_W1` proof establishes `Wall W₁` (`W₁ = l₁ + D`). Notice that the file compiles standalone against the current repository (without importing the inbox-only `GeminiClosureEFirstLimit.lean`), reproving `wall_W1` cleanly via the general `ClosedUnderD` API.

By induction on `n` using `wall_add` from `RoadClosureEWalls.lean`, `Wall (D₁ * n + r) ↔ Wall r` for all `n : ℕ` and all `r : O`. Since `(D + 1) + l₁ = l₁`, we have `D₁ * n + l₁ = l₁ * (n + 1)`, so:
- `Wall (l₁ * (n + 1) + D)` (`wall_l1_mul_succ_add_D`),
- `Wall (l₁ * (n + 1) + D + 1 + q) ↔ Wall q` (`wall_l1_mul_succ_add_D_add`),
- `ClosedUnderD l_ω` (`closedUnderD_lOm`).

### 3. Why the `+ D` Wall-Step Breaks at `l_ω = ε₀ · ω³`

To prove `Reach l_ω (l_ω + D + 1)`, given any finite `F ⊂ l_ω + D + 1 = (l_ω + D) + 1`, we choose `N : ℕ` so that every `z ∈ F` with `z < l_ω` lies below `D₁ · N`. Set `W_N = D₁ · N + W₁` (a wall by `wall_D1_mul_add_W1`) and `base = W_N + 1 = D₁ · (N + 1)`. Define the response map:
```lean
f z = if z < l_ω then z else base + (l₁ + (z - l_ω))
```
Because `base + l₁ + D < D₁ · (N + 2) < l_ω`, we have `f z < l_ω` for all `z ∈ F`, and `f` strictly preserves `<`, fixes `< l_ω`, and maps `[l_ω, l_ω + D]` order-isomorphically onto `[base + l₁, base + l₁ + D]`.

The crux of the `keep` step is verifying that every `E k p q` in `F` with `q k = l_ω + D` transfers to `E k (f ∘ p) (f ∘ q)`:
- Because `W_N` is a wall, `E` above `base = W_N + 1` is isomorphic to `E` above `0` (`wall_shiftE_of_wall`).
- Thus it suffices to show that `E` at roof `l_ω + D` transfers to `E` at roof `l₁ + D` (`E_lOm_to_l1_at_D`, and with a fixed pin `0` in `E_lOm_cons_to_l1_at_D`).
- Why does `E` at roof `l_ω + D` transfer to `l₁ + D`? Because `l₁` and `l_ω` BOTH satisfy `ClosedUnderD`, so their `E`-structures strictly below `l₁ + D` and `l_ω + D` are isomorphic (both isomorphic to `E` on `[ε₀, ε₀ + ε₀ · ω + 2]`), **and** `Reach l₁ (l₁ + D)` holds! The `keep_lOm_to_l1` lemma translates any response `f'` below `l_ω + D` back to a response `h` below `l₁ + D`, using `E_replace_fixed_prefix_with_lower` for sub-instances pinned at `l₁`.
- Crucially, this transfer **cannot** be run at `l₁ + D` itself (to map `l₁ + D` down into `D · N + (ε₀ · ω + 2) + 1 + …`), because below `l₁` there are no copies of `l₁`—only copies of `D`, and `D` is strictly smaller than `l₁ + D` with `W₀ = ε₀ · ω + 2` blocking any `Reach` of length `D` starting from `0`! By contrast, `l_ω = D₁ · ω` has cofinally many walls `W_N` with full copies of `[l₁, l₁ + D]` sitting strictly between `W_N + 1` and `l_ω`.

From `Reach l_ω (l_ω + D + 1)`, `¬ Guard (l_ω + D) (l_ω + D)`, `¬ HardWallE (l_ω + D)`, and `¬ Wall (l_ω + D)` follow immediately. Combined with `not_guard_between_L closedUnderD_lOm`, no ordinal in `[l_ω, l_ω + D]` is guarded.

### 4. What This Suggests for `CLOSURE on E`

The obstruction at `l_ω` reveals why wall spacing grows along the ordinal hierarchy:
- Below `l₁ = D · ω`, walls occur with period `D = W₀ + 1`.
- At `l₁`, a new wall appears at `W₁ = l₁ + D`, and below `l_ω = D₁ · ω`, walls occur with period `D₁ = W₁ + 1`.
- At `l_ω`, `l_ω + D` is **not** a wall because `l_ω` is a limit of `D₁`-blocks, each containing a copy of `l₁ + D`. The natural next candidate for the first wall above `l_ω` is `W₂ = l_ω + W₁ = l_ω + l₁ + D` (or possibly `l_ω + D₁`), where a guard can test both `l_ω` and `l_ω + l₁` simultaneously. Investigating `[l_ω + D + 1, l_ω + W₁]` is the immediate next target for Row 5.

---

## Lean Verification Output (`#print axioms`)

Command run:
```sh
/srv/vault/projects/gemini-mcp/bin/lean -j2 /srv/vault/_Inbox/gemini/logic-unity/GeminiClosureELimitWalls.lean
```
Exit code: `0` (zero errors, zero warnings). Verbatim stdout:
```text
'LogicUnity.CrossRepo.GeminiClosureELimitWalls.E_replace_fixed_prefix_with_lower' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiClosureELimitWalls.E_L_iff_eps0' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.GeminiClosureELimitWalls.E_L_drop_pin' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.GeminiClosureELimitWalls.reach_L_add_D' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.GeminiClosureELimitWalls.no_move_across_L' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiClosureELimitWalls.wall_W1' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.GeminiClosureELimitWalls.wall_D1_mul_add' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiClosureELimitWalls.wall_l1_mul_succ_add_D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiClosureELimitWalls.wall_l1_mul_succ_add_D_add' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiClosureELimitWalls.closedUnderD_lOm' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiClosureELimitWalls.reach_lOm_add_D_succ' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiClosureELimitWalls.not_guard_lOm_add_D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiClosureELimitWalls.not_hardWallE_lOm_add_D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiClosureELimitWalls.not_wall_lOm_add_D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiClosureELimitWalls.not_guard_lOm_le_add_D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
```
