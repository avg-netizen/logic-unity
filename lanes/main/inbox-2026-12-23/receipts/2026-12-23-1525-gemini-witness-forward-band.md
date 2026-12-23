# WITNESSES (F): Full `< 8d` Band Dichotomy, First Fork Height `FirstFork`, `BreakAt` Action Cascade, and Residue-Quotient Separation (`Raised` Family)

- **Date:** 2026-12-23
- **Claim file:** `/srv/vault/_Inbox/gemini/logic-unity/claims/2026-12-23-1525-gemini-witness-forward-band.md`
- **Target:** `BLOCKED-OPUS56.md` item #2/#8 (`ROADMAP.md` Active Target 2, WITNESSES (F) — forward completion on `RealizeCompletion.Raised`, A-R2457)
- **Lean module:** `/srv/vault/_Inbox/gemini/logic-unity/GeminiWitnessForwardBand.lean` (`LogicUnity.CrossRepo.GeminiWitnessForwardBand`)
- **Status:** Partial advance (21 Lean-checked theorems; full `Window q d n (d - 1)` for `n ≥ 4*d` and general WITNESSES (F) remain open)

## 1. Plain Statement of Scope and Limitations

This memo **does not** settle `Window q d n (d - 1)` for `n ≥ 4*d` in `RealizeCompletion.Raised`, nor does it settle general WITNESSES (F) (`lanes/main/full-i1-2026-12-20/WITNESSES.md`). Specifically:

1. **Restricted family:** Every theorem lives inside the `RealizeCompletion.Raised` family (`RealizeCompletionRaisedWindow.lean`, A-R2457), not general finite Laver-table witnesses.
2. **Conditional on `Leveled`:** Sections 1–3 are mostly conditional on `H : Leveled` (the ambient leveled elementary-embedding model from `RealizeQiUniversality`) and `hq : 4 * d ≤ q`. The **unconditional ZFC** theorems in the file are:
   - `triple_ge_four` (Section 1),
   - `firstFork_ge_four` (Section 2),
   - `exists_unique_breakAt` (Section 3), and
   - all six theorems of Section 4 (`ResidueSeparation`: `slice_residue_ge_seed`, `slice_residue_eq_seed_iff`, `good_residue_lt_bad_residue`, `breakAt_residue_lower`, `good_lt_bad_of_quot_le`, `bad_beats_good_same_height_quot_lt`).
3. **What remains open:** Resolving `Window q d n (d - 1)` even at the first fork height `z₀ < 2^(q + 8*d)` still requires either (a) constructing a good `Low` row `y` at some height `t ∈ [z₀, 2^(q + n)]` that beats every bad `Low` row `x` at `z₀` (either by finding `t > z₀`, or at `t = z₀` by proving `y < x`), or (b) exhibiting a concrete bad `Low` row `x` at `z₀` whose high-bit quotient `(x - 1) / 2^(2^(q + d + (d - 1)) + 1)` is strictly smaller than that of every good `Low` row at `z₀` while no good `Low` row exists above `z₀` in `(z₀, 2^(q + n)]`.

## 2. Summary of Verified Results (21 Lean-Checked Theorems)

Prior inbox work (`2026-12-23-1508-gemini-witness-forward-raised.md`) analyzed only the exact lower boundary `z = 2^(q + 4*d)`. Here we generalize the structural analysis across the entire open band `4 * d ≤ n < 8 * d` (heights `z ∈ [2^(q + 2*d), 2^(q + 8*d))`) and isolate the arithmetic obstruction between good and bad `Low` rows at arbitrary heights.

### Section 1: Full `< 8*d` Band Dichotomy (`BandBelowEight`)

| Theorem | Grade | Unconditional? | Summary |
| :--- | :--- | :--- | :--- |
| `triple_ge_four` | **Lean-checked** | Yes (any `Frame q d`) | Any `Triple (2^(q+d)) (2^(q+2*d)) z` satisfies `2^(q+4*d) ≤ z`. Proved directly via `triple_iff` + `actN_strict_active` + `PosCross.band` without `Leveled` or `4*d ≤ q`. |
| `bad_hits_cut_exact_pred` | **Lean-checked** | Conditional (`Leveled`, `4*d ≤ q`) | If `act f (2^q) = 2^(q+d)`, `2^(q+2*d) ≤ act f (2^(q+d) - 1)`, and `act f (2^(q+d)) < 2^(q+8*d)`, then `f` hits `2^(q+2*d)` **exactly** at some `b ∈ (2^q, 2^(q+d))` (an overshoot forces `2^(q+8*d) ≤ act f (2^(q+d))` via `sharp_price`). |
| `bad_below_eight_dichotomy` | **Lean-checked** | Conditional (`Leveled`, `4*d ≤ q`) | Every non-tight action `f` with `act f 0 = 0`, `act f (2^q) = 2^(q+d)`, and `act f (2^(q+d)) < 2^(q+8*d)` either (1) hits `2^(q+2*d)` exactly in `(2^q, 2^(q+d))`, or (2) satisfies `act f (2^(q+d) - 1) < 2^(q+2*d)` and forces a strictly smaller fork height `z' < act f (2^(q+d))` with `2^(q+4*d) ≤ z'` and `Triple (2^(q+d)) (2^(q+2*d)) z'`. |
| `slice_zero_bit_of_cut_hit` | **Lean-checked** | Conditional (`Leveled`) | Any `Slice q d z x` (`2^(q+2*d) < z`) whose finite action `actN (z+1) (shiftWord (x-1))` hits `2^(q+2*d)` at some `b` has bit `2^(q+2*d)` equal to `0`: `PositiveResidue (2^(2^(q+2*d)+1)) x = PositiveResidue (2^(2^(q+2*d))) x`. |
| `bad_slice_below_eight_dichotomy` | **Lean-checked** | Conditional (`Leveled`, `4*d ≤ q`) | Slice-level dichotomy for every bad `Slice q d z x` (`¬ Base q d i x`, `i < d`) with `2^(q+2*d) ≤ z < 2^(q+8*d)`: either `actN (z+1) (shiftWord (x-1))` hits `2^(q+2*d)` at some `b ∈ (2^(q+1), 2^(q+d))` and bit `2^(q+2*d)` of `x` is `0`, or there exists `z' < z` with `2^(q+4*d) ≤ z'` and `Triple (2^(q+d)) (2^(q+2*d)) z'`. |

### Section 2: First Fork Height `FirstFork q d z₀` (`FirstForkTheory`)

Define `FirstFork q d z₀ := IsLeast {z | 2^(q + (d + d)) ≤ z ∧ Triple (2^(q + d)) (2^(q + (d + d))) z} z₀`.

| Theorem | Grade | Unconditional? | Summary |
| :--- | :--- | :--- | :--- |
| `firstFork_ge_four` | **Lean-checked** | Yes (any `Frame q d`) | `2^(q + 4*d) ≤ z₀`. |
| `slice_tight_below_firstFork` | **Lean-checked** | Conditional (`Leveled`, `4*d ≤ q`) | Every `Slice q d z x` with `2^(q+2*d) ≤ z < min z₀ (2^(q+8*d))` is tight (`∀ j < d, Base q d j x`). |
| `every_below_firstFork` | **Lean-checked** | Conditional (`Leveled`) | For any `n < 8*d` with `2^(q+n) < z₀`, `Every H q d n` holds (extending `Range.four` whenever `2^(q+4*d) < z₀`). |
| `window_below_firstFork` | **Lean-checked** | Conditional (`Leveled`, `4*d ≤ q`) | For any `2*d < n < 8*d` with `2^(q+n) < z₀` and `i < d`, `Window q d n i` holds vacuously. |
| `bad_at_firstFork_hits_cut` | **Lean-checked** | Conditional (`Leveled`, `4*d ≤ q`) | If `z₀ < 2^(q+8*d)`, every bad `Slice q d z₀ x` hits `2^(q+2*d)` at some `b ∈ (2^(q+1), 2^(q+d))` (the second branch of `bad_slice_below_eight_dichotomy` is ruled out by minimality of `z₀`). |
| `bad_at_firstFork_zero_bit` | **Lean-checked** | Conditional (`Leveled`, `4*d ≤ q`) | If `z₀ < 2^(q+8*d)`, every bad `Slice q d z₀ x` has bit `2^(q+2*d)` equal to `0`. |
| `bad_at_firstFork_is_low` | **Lean-checked** | Conditional (`Leveled`, `4*d ≤ q`) | If `z₀ < 2^(q+8*d)`, every bad `Slice q d z₀ x` is automatically lower-half (`Low q d z₀ x`): no upper-half bad `Slice` exists at `z₀` (proved via `Slice.retract` + `slice_tight_below_firstFork`). |
| `window_at_firstFork_iff` | **Lean-checked** | Conditional (`Leveled`, `4*d ≤ q`) | In the window `(2^(q+n-1), 2^(q+n)]` containing `z₀` (`4*d ≤ n < 8*d`), `Window q d n i` is equivalent to the same condition restricted to heights `z ∈ [z₀, 2^(q+n)]`. |

### Section 3: `BreakAt` Action Cascade (`BreakAtAnatomy`)

| Theorem | Grade | Unconditional? | Summary |
| :--- | :--- | :--- | :--- |
| `exists_unique_breakAt` | **Lean-checked** | Yes (`3 ≤ d`) | Every bad `Slice q d z x` (`¬ Base q d (d - 1) x`) has a unique first-break index `i` with `2 ≤ i < d` and `BreakAt q d i x`. |
| `breakAt_act_profile` | **Lean-checked** | Conditional (`Leveled`) | At `BreakAt q d i x` (`i < d`), the action matches `act f (2^(q+j)) = 2^(q+d+j)` for all `j < i` and is strictly above `2^(q+d+j)` for all `i ≤ j < d`. |

### Section 4: Residue-Quotient Separation (`ResidueSeparation`)

All six theorems below are **unconditional ZFC** (no `Leveled`, no `4*d ≤ q`, no upper bound on `z`).

| Theorem | Grade | Summary |
| :--- | :--- | :--- |
| `slice_residue_ge_seed` | **Lean-checked** | For every `Slice q d z x` and `1 ≤ i`, `seed q d ≤ PositiveResidue (2^(2^(q+d+i)+1)) x`. |
| `slice_residue_eq_seed_iff` | **Lean-checked** | For `1 < d`, `PositiveResidue (2^(2^(q+d+i)+1)) x = seed q d ↔ Base q d i x`. |
| `good_residue_lt_bad_residue` | **Lean-checked** | Every good `Slice` (`Base q d i y`) has strictly smaller residue modulo `2^(2^(q+d+i)+1)` than every bad `Slice` (`¬ Base q d i x`), at arbitrary heights `z, z'`. |
| `breakAt_residue_lower` | **Lean-checked** | Any `BreakAt q d i x` row (`2 ≤ i`) jumps by at least `2^(2^(q+d+(i-1))+1)` above `seed q d` modulo `2^(2^(q+d+i)+1)`. |
| `good_lt_bad_of_quot_le` | **Lean-checked** | If a good `Slice` `y` and a bad `Slice` `x` satisfy `(y - 1) / M ≤ (x - 1) / M` for `M = 2^(2^(q+d+i)+1)`, then `y < x`. |
| `bad_beats_good_same_height_quot_lt` | **Lean-checked** | Contrapositive at a fixed height `z`: a bad `Low` row `x` can beat a good `Low` row `y` at the same height `z` (`x < y`) **only if** its high-bit quotient is strictly smaller: `(x - 1) / M < (y - 1) / M`. |

## 3. Negative Check / Dead End Documented

- **Does `Low q d z x` imply `Slice q d (z - 1) x`? — False** (**hand proof**). Because `Low q d z x` satisfies `x < 2^(z - 1)` and `actN (z + 1) (shiftWord (x - 1)) b = z` for `b = 2^(q + d)`, projecting down one level via `actN_project` yields `actN z (shiftWord (x - 1)) b = min z z = z`, which is saturated at `z`, whereas `Column b (z - 1) x` requires `actN z (shiftWord (x - 1)) b = z - 1`. Thus a bad `Low` row at `z₀` cannot be descended directly to a `Slice` at `z₀ - 1` (consistent with `bad_at_firstFork_is_low`, where `Slice.retract` stops at `t = z₀`).

## 4. Lean Compilation and Verbatim `#print axioms` Output

Command run via Desktop Commander:
```sh
/srv/vault/projects/gemini-mcp/bin/lean -j2 /srv/vault/_Inbox/gemini/logic-unity/GeminiWitnessForwardBand.lean; echo "EXIT=$?"
```

Verbatim output (zero errors, zero warnings, `EXIT=0`):
```text
'LogicUnity.CrossRepo.GeminiWitnessForwardBand.triple_ge_four' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiWitnessForwardBand.bad_hits_cut_exact_pred' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiWitnessForwardBand.bad_below_eight_dichotomy' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiWitnessForwardBand.slice_zero_bit_of_cut_hit' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiWitnessForwardBand.bad_slice_below_eight_dichotomy' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiWitnessForwardBand.firstFork_ge_four' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiWitnessForwardBand.slice_tight_below_firstFork' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiWitnessForwardBand.every_below_firstFork' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiWitnessForwardBand.window_below_firstFork' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiWitnessForwardBand.bad_at_firstFork_hits_cut' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiWitnessForwardBand.bad_at_firstFork_zero_bit' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiWitnessForwardBand.bad_at_firstFork_is_low' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiWitnessForwardBand.window_at_firstFork_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiWitnessForwardBand.exists_unique_breakAt' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiWitnessForwardBand.breakAt_act_profile' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiWitnessForwardBand.slice_residue_ge_seed' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiWitnessForwardBand.slice_residue_eq_seed_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiWitnessForwardBand.good_residue_lt_bad_residue' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiWitnessForwardBand.breakAt_residue_lower' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiWitnessForwardBand.good_lt_bad_of_quot_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiWitnessForwardBand.bad_beats_good_same_height_quot_lt' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
EXIT=0
```
