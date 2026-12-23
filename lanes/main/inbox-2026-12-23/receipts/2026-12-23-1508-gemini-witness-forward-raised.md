# Memo: WITNESSES (F) — Exact Cut-Hitting, Zero-Bit, and Lower-Half Laws at the `4d` Boundary (`Raised` Family)

- **Date**: 2026-12-23
- **Claim**: `/srv/vault/_Inbox/gemini/logic-unity/claims/2026-12-23-1508-gemini-witness-forward-raised.md`
- **Target**: `BLOCKED-OPUS56.md` item #2/#8 / `ROADMAP.md` Active 2 (**WITNESSES (F)** on the raised family `RealizeCompletion.Raised`, `RealizeCompletionRaisedWindow.lean`, note A-R2457)
- **Deliverable Lean file**: `/srv/vault/_Inbox/gemini/logic-unity/GeminiWitnessForwardRaised.lean` (module `LogicUnity.CrossRepo.GeminiWitnessForwardRaised`)
- **Status**: Partial structural resolution (all 12 theorems Lean-checked, zero `sorry`, zero warnings); full `Window q d n (d - 1)` for `4*d ≤ n` and general `WITNESSES (F)` remain **open**.

---

## 1. Plain Statement of Scope and Limitations

This memo does **not** prove `Window q d n (d - 1)` for `n ≥ 4 * d`, does **not** refute `Fork q d (4 * d)` (`Triple (2^(q+d)) (2^(q+2*d)) (2^(q+4*d))`), and does **not** settle general `WITNESSES (F)`.

Every Lean-checked theorem below is:
1. Restricted to the `RealizeCompletion.Raised` family (`Frame q d` / `Range q d n`),
2. Conditional on `AppDyadicCritical.Leveled` (the ambient hypothesis of `RealizeCompletionRaisedWindow.lean`), and
3. Focused on the structural anatomy of non-tight actions and bad `Slice` rows strictly below `2^(q + 4*d)`, at the critical boundary `z = 2^(q + 4*d)`, and below `2^(q + 8*d)`.

These results build directly on `RealizeCompletionRaisedWindow.lean` and extend (without duplicating) the prior inbox files `GeminiWitnessForwardContest.lean` and `GeminiWitnessForwardSpine.lean`.

---

## 2. Summary of Lean-Checked Results

All 12 theorems in `LogicUnity.CrossRepo.GeminiWitnessForwardRaised` are **Lean-checked** against the unmodified repository via `/srv/vault/projects/gemini-mcp/bin/lean -j2`.

### A. Pre-Cut Barrier Below `4*d`
1. **`act_pred_lt_cut_below_four`** *(Lean-checked)*: For `r : Frame q d` with `4 * d ≤ q`, any `f` with `act f (2^q) = 2^(q + d)` and `act f (2^(q + d)) < 2^(q + 4 * d)` satisfies
   $$\mathrm{act}\ f\ (2^{q+d} - 1) < 2^{q + 2d}.$$
   *Mechanism*: Transporting `r.source : Returns (2^(q+d)) (2^q)` via `transported_cross` would yield `PosCross (2^(q+2*d)) (act f (2^(q+d)))`, which by `PosCross.power_min` (using `4*d ∣ q`) forces `2^(q+4*d) ≤ act f (2^(q+d))`.
2. **`slice_pred_lt_cut_below_four`** *(Lean-checked)*: Slice-level lift: for `2^(q+2*d) ≤ z < 2^(q+4*d)` and any `Slice q d z x`, `actN (z + 1) (shiftWord (x - 1)) (2^(q+d) - 1) < 2^(q + 2*d)`.

### B. Exact Gap Jump at `2^(q + d - 1)` for Non-Tight Actions
3. **`bad_gap_jump_or_over_four`** *(Lean-checked)*: For any non-tight `f` matching `Frame q d` (`act f 0 = 0`, `act f (2^q) = 2^(q+d)`), either
   $$2^{q+2d} \le \mathrm{act}\ f\ (2^{q+d-1}) \quad \text{or} \quad 2^{q+4d} < \mathrm{act}\ f\ (2^{q+d}).$$
   *Mechanism*: `¬ Tight` forces `2^(q+2d-1) < act f (2^(q+d-1))` via `growth`/`fill`; if `act f (2^(q+d-1)) < 2^(q+2d)`, then `carry_triple (jump_pow (q+d-1)) f` together with `Triple.over` on `Returns (2^(q+2*d)) (2^q)` gives the **strict** inequality `2^(q+4*d) < act f (2^(q+d))`.
4. **`bad_act_at_four_bounds`** *(Lean-checked)*: At the exact boundary `act f (2^(q+d)) = 2^(q+4*d)`, every non-tight `f` jumps the entire open interval `(2^(q+2d-1), 2^(q+2d))` and satisfies
   $$2^{q+2d} \le \mathrm{act}\ f\ (2^{q+d-1}) \le 2^{q+4d-1}.$$

### C. Exact Cut-Hitting Preimage Below `8*d` and Zero-Bit Law at `4*d`
5. **`returns_hit_cross`** *(Lean-checked)*: Witness-preserving version of `cross_from` returning the exact indices `c ≤ a < b < x` in a `Returns x c` chain where `act f` crosses `y`, together with `Triple (act f a) (act f b) (act f x)`.
6. **`bad_hits_cut_exact`** *(Lean-checked)*: For `r : Frame q d` (`4 * d ≤ q`), any `f` with `act f (2^q) = 2^(q+d)`, `2^(q+2*d) ≤ act f (2^(q+d-1))`, and `act f (2^(q+d)) < 2^(q+8*d)` must hit `2^(q+2*d)` **exactly**:
   $$\exists b,\quad 2^q < b \le 2^{q+d-1} \;\wedge\; \mathrm{act}\ f\ b = 2^{q+2d}.$$
   *Mechanism*: Apply `returns_hit_cross` to `r.source`, round `act f a` down to `2^(q+d)` and then to `2^q` using `back_interval` and `back_exp` (with `4*d ∣ q`), and rule out `2^(q+2*d) < act f b` via `Triple.sharp_price` (which would force `2^(q+8*d) ≤ act f (2^(q+d))`).
7. **`bad_slice_hits_cut_at_four`** *(Lean-checked)*: At `z = 2^(q+4*d)`, every bad `Slice q d z x` (`¬ Base q d i x`, `i < d`) hits `2^(q+2*d)` at some `b` with `2^(q+1) < b ≤ 2^(q+d-1)` in `actN (z + 1) (shiftWord (x - 1))`.
8. **`bad_slice_zero_bit_at_four`** *(Lean-checked)*: Combining `bad_slice_hits_cut_at_four` with `RealizeTapePointwise.unchanged` and `AppMovingObserver.evalL_residue`, every bad `Slice` at `z = 2^(q+4*d)` has bit `2^(q+2*d)` equal to `0`:
   $$\mathrm{PositiveResidue}(2^{2^{q+2d}+1}, x) = \mathrm{PositiveResidue}(2^{2^{q+2d}}, x).$$

### D. Automatic Lower-Half Property at `4*d` and Sharpened `Window` Equivalence
9. **`bad_slice_is_low_at_four`** *(Lean-checked)*: Every bad `Slice q d (2^(q+4*d)) x` (`i < d`, `¬ Base q d i x`) is automatically a lower-half row `Low q d (2^(q+4*d)) x` (`x + x < 2^(2^(q+4*d))`). No upper-half bad `Slice` exists at `z = 2^(q+4*d)`.
   *Mechanism*: Retracting via `Slice.retract` to some `t ∈ [2^(q+2*d), 2^(q+4*d)]` cannot land at `t < 2^(q+4*d)` because `tight_below_four` makes every `Slice` below `2^(q+4*d)` tight.
10. **`split_low_at_four`** *(Lean-checked)*: Upgrading `Range.split` at `n = 4 * d`: if `Triple (2^(q+d+i)) (2^(q+2*d)) (2^(q+4*d))` holds (`2 ≤ i < d`), then there exists a **lower-half** (`Low`) bad witness `y` with `y + 2^(2^(q+2*d)) < 2^(2^(q+4*d))`, `BreakAt q d i y`, and `actN (2^(q+4*d)+1) (shiftWord (y-1)) (2^(q+i)) = 2^(q+2*d)`.
11. **`window_four_iff_zero_bit_low`** *(Lean-checked)*: `Window q d (4 * d) i` (`i < d`) holds if and only if every bad `Low` row `x` at `z = 2^(q+4*d)` satisfying both the zero-bit constraint at `2^(q+2*d)` and the exact cut-hitting constraint `∃ b ∈ (2^(q+1), 2^(q+d-1)], actN ... b = 2^(q+2*d)` is beaten by a strictly smaller good `Low` row `y < x` at the same height `2^(q+4*d)`.
12. **`slice_to_action`** *(Lean-checked)*: Clean bridge lemma extracting `crit`, `act 0`, `act (2^q)`, `act (2^(q+d))`, and `Base q d j x ↔ act f (2^(q+j)) = 2^(q+d+j)` for any `Slice q d z x` with `2^(q+2*d) ≤ z`.

---

## 3. Dead Ends / Negative Checks *(Hand proof / exploratory)*

- **Tripling / `QChain` lower bounds do not refute `Fork q d (4*d)`**: `Scale.tripling` gives `3*(q+2d) ≤ 2*(q+d) + (q+n)`, i.e. `4*d ≤ n`, which is tight with equality at `n = 4*d`. Length-2 `QChain` bounds only give `256*(e - c)`, which settles `d = 1` (`¬ Triple 2 4 16`) but is far below `2^(q+4*d)` for `d ≥ 4`.
- **Small-`z` artifact**: Empirical checks on `A_5..A_{11}` suggest `2 * prev ≥ z` for low hits at very small `z ≤ 10`, but this is a small-`z` artifact and does not hold generally; nothing in the Lean file relies on it.

---

## 4. Verification and Verbatim `#print axioms` Output

Command run:
```bash
/srv/vault/projects/gemini-mcp/bin/lean -j2 /srv/vault/_Inbox/gemini/logic-unity/GeminiWitnessForwardRaised.lean
```
Exit status: `0` (zero errors, zero warnings, zero `sorry`, zero `native_decide`).

Verbatim `#print axioms` output:
```text
'LogicUnity.CrossRepo.GeminiWitnessForwardRaised.slice_to_action' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiWitnessForwardRaised.act_pred_lt_cut_below_four' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiWitnessForwardRaised.slice_pred_lt_cut_below_four' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiWitnessForwardRaised.bad_gap_jump_or_over_four' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiWitnessForwardRaised.bad_act_at_four_bounds' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiWitnessForwardRaised.returns_hit_cross' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiWitnessForwardRaised.bad_hits_cut_exact' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiWitnessForwardRaised.bad_slice_hits_cut_at_four' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiWitnessForwardRaised.bad_slice_zero_bit_at_four' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiWitnessForwardRaised.bad_slice_is_low_at_four' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiWitnessForwardRaised.split_low_at_four' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiWitnessForwardRaised.window_four_iff_zero_bit_low' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
```
