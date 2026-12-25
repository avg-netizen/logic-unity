# Track A `Limit.Exact (root H)`: Complete `i = 2` Residue Classification and `Inv` vs `RangeU`

- **Date**: 2026-12-24
- **Target**: Row 20 of `BLOCKED-OPUS56.md` (`Limit.Exact (root H)`), advancing beyond `GeminiTrackAExactTransfer` (Row 28) on the two explicit open questions left there:
  1. Resolving the 4 open `i = 2` mod-16 residues `r ∈ {5, 6, 9, 10}` to obtain a complete exhaustion barrier for `RangeU (root H) 2` on `[0, κ₄)`.
  2. Characterizing `Inv (root H) i` vs `RangeU (root H) i` for `i ∈ {0, 1, 2}` and isolating the `W 66` bridge to the smallest open pair `(0, 7)`.
- **Claim file**: `/srv/vault/_Inbox/gemini/logic-unity/claims/2026-12-24-1516-gemini-track-a-inv-and-i2.md`
- **Lean deliverable**: `/srv/vault/_Inbox/gemini/logic-unity/GeminiTrackAInvAndI2.lean` (module `LogicUnity.CrossRepo.GeminiTrackAInvAndI2`, compiled with `/srv/vault/projects/gemini-mcp/bin/lean -j2`, `EXIT=0`, zero warnings, zero `sorry`, zero `native_decide`).

---

## 1. Graded Claims

| # | Claim | Grade | Lean Theorem(s) / Location |
|---|---|---|---|
| 1 | All 4 previously open `i = 2` mod-16 residues `r ∈ {5, 6, 9, 10}` map `m = 2` (and hence every `m ≥ 2`) to `≥ κ₄`: `κ₄ ≤ action H (.dot (uL 2) (W r)) 2`. | **Lean-checked** | `u2_dot_W5_ge_kappa4`, `u2_dot_W6_ge_kappa4`, `u2_dot_W9_ge_kappa4`, `u2_dot_W10_ge_kappa4` |
| 2 | Every residue `1 ≤ r ≤ 15` for `u_2 · W r` has every non-trivial image `< κ₄` either `≤ 12`, `= 16`, or `= nStar H` (with `nStar H := (u_2 · j)(3) ∈ (16, κ₄)`). | **Lean-checked** | `u2_dot_W_boundedOrIn`, `nStar_gt_16`, `nStar_lt_kappa4` |
| 3 | **Complete `i = 2` Exhaustion Barrier**: For EVERY `f ∈ RangeU (root H) 2` (including arbitrary finite compositions in the Laver envelope `initial H`), every non-trivial image `< κ₄` is `≤ 12`, `= 16`, or `= nStar H`. Thus `RangeU (root H) 2` cannot transfer `Care` to any `n ∈ (12, κ₄) \ {16, nStar H}` from a smaller witness. | **Lean-checked** | `rangeU_2_boundedOrIn`, `no_rangeU_2_transfer_other_above_12` |
| 4 | **Mod-16 Necessity for `Inv`**: For every `LTerm` `a` and `i ∈ {0, 1, 2}`, if `term H a ∈ Inv (root H) i`, then `evalL 4 a ∈ RangeU_4(i)`: `{2, 12, 14, 16}` (`i = 0`), `{3, 12, 15, 16}` (`i = 1`), `{13, 14, 15, 16}` (`i = 2`). | **Lean-checked** | `inv_LTerm_0_mod16`, `inv_LTerm_1_mod16`, `inv_LTerm_2_mod16` |
| 5 | **Finite-Table Period-16 Collapse of `Inv` below `κ₄`**: Conversely, for `i ∈ {0, 1, 2}`, EVERY `LTerm` `a` with `evalL 4 a ∈ RangeU_4(i)` satisfies `evalL N (u_i · a) = evalL N (u_{i+1} · a)` in EVERY finite Laver table `A_N` with `N ≤ κ₄`. | **Lean-checked** | `evalN_u0_eq_u1_of_mod16`, `evalN_u1_eq_u2_of_mod16`, `evalN_u2_eq_u3_of_mod16` |
| 6 | **Explicit `W 66` Bridge to `(0, 7)`**: `W 66` satisfies `evalL N (u_0 · W 66) = evalL N (u_1 · W 66)` for ALL `N ≤ κ₄`, has `action H (W 66) 3 = 7`, and `term H (W 66) ∈ Inv (root H) 0` implies `Care (root H) 7 0` and `ExactAt (root H) 0 7` (hence also `(0, 11)` via `GeminiTrackAExactTransfer.exactAt_root_0_11_iff_0_7`). | **Lean-checked** | `evalN_u0_eq_u1_W66_of_le_kappa4`, `action_W66_3`, `care_7_0_of_W66_mem_inv`, `exactAt_0_7_of_W66_mem_inv` |
| 7 | Whether `term H (W 66) ∈ Inv (root H) 0` actually holds in `initial H` (equivalently, whether `evalL N (u_0 · W 66) = evalL N (u_1 · W 66)` for ALL `N > κ₄`, where the period of `u_0, u_1` exceeds `16`). | **Conjecture / Open** | Cannot be decided in any `A_N` with `N ≤ κ₄` (Claim 5). |

---

## 2. Mathematical Highlights

### 2.1 How the 4 Open `i = 2` Residues `r ∈ {5, 6, 9, 10}` Escape to `≥ κ₄`
In `GeminiTrackAExactTransfer`, `i = 0` and `i = 1` were closed with a sharp bound `≤ 12` on `[0, κ₄)`, while `i = 2` left 8 candidate inputs (`r ∈ {5, 6, 9, 10}`, `m ∈ {2, 3}`) unclassified because `value 16 r 4 = 16` only gives `m < step 2 2 = 4`.

The key algebraic observation is that in `A_4`, these four residues factor as:
$$4 \cdot 1 = 5, \qquad 4 \cdot 2 = 6, \qquad 8 \cdot 1 = 9, \qquad 8 \cdot 2 = 10.$$
Since `action H (uL 2) 4 = κ₄`, `uL 2` has period `16` on `A_{κ₄}`, so for each `(a, s) ∈ {(4, 1), (4, 2), (8, 1), (8, 2)}` with `r = value 16 a s`:
- `evalL κ₄ (u_2 · W r) = evalL κ₄ (u_2 · (W a · W s))` (`evalK_uL_eq_of_eval4`).
- By left-distributivity `D.ld`, `u_2 · (W a · W s) = (u_2 · W a) · (u_2 · W s)`.
- In `A_8`, `u_2 · W 4 = 208` (`16 ∣ 208`) and `u_2 · W 8 = 224` (`32 ∣ 224`), so `u_2 · W a` fixes `m = 2` (`u2_W4_fix_2`, `u2_W8_fix_2`).
- Therefore `D.act_app` gives:
  $$\operatorname{act}(u_2 \cdot W r, 2) \equiv_{\min \kappa_4} \operatorname{act}(u_2 \cdot W a, \operatorname{act}(u_2 \cdot W s, 2)).$$
- In `A_8`, `u_2 · W 1 = 13` and `u_2 · W 2 = 14`, both satisfying `value 256 v 4 = 256`, so `act(u_2 · W s, 2) ≥ 8 ≥ 5`.
- In `A_4`, `value 16 4 8 = 16` and `value 16 8 8 = 16`, so `act(u_2 · W a, step 2 3) = act(u_2 · W a, 5) ≥ κ₄`.
- By monotonicity, `act(u_2 · W r, 2) ≥ κ₄` for all four residues `r ∈ {5, 6, 9, 10}`.

Combining this with the remaining 11 residues (`r = 1` contributes only `16` and `nStar H` above `12`; `r = 2` peaks at `act(u_2 · W 2, 3) = 12`; all other residues stay `≤ 7` or fix all inputs `< κ₄`) and lifting via `RealizeLaverLists.induction` + `BoundedOrIn` composition-closure yields `rangeU_2_boundedOrIn`: **no element of `RangeU (root H) 2` can produce any non-trivial image in `(12, κ₄) \ {16, nStar H}`**.

### 2.2 `Inv (root H) i` vs `RangeU (root H) i` and the Period-16 Wall
Every generator `u_i · c ∈ RangeU (root H) i` lies in `Inv (root H) i := { f | u_i · f = u_{i+1} · f }`. A natural next attack on the open pairs (starting with `(0, 7)`) is to look for elements of `Inv (root H) i \ RangeU (root H) i`.

Our results sharply constrain this search:
1. **Mod-16 Necessity (`inv_LTerm_0_mod16`, `inv_LTerm_1_mod16`, `inv_LTerm_2_mod16`)**: Any `LTerm` `a` with `term H a ∈ Inv (root H) i` MUST have `evalL 4 a ∈ RangeU_4(i)`. For `i = 1, 2`, `actN 8` alone separates all 12 excluded residues; for `i = 0`, `actN 8` separates 11 of 12 and leaves `r = 10` (`u_0 · 10 = 12`, `u_1 · 10 = 204`), which is separated by right-applying `W 3` (`actN 8 ((u_0 · a) · W 3) 2 = 6 ≠ 8 = actN 8 ((u_1 · a) · W 3) 2`).
2. **Period-16 Collapse below `κ₄` (`evalN_u0_eq_u1_of_mod16`, etc.)**: Conversely, because `action H (uL j) 4 = κ₄` for all `j ≤ 3`, every `uL j` (`j ≤ 3`) has period `16` in `A_{κ₄}`. Consequently, ANY `a : LTerm` with `evalL 4 a ∈ RangeU_4(i)` satisfies `evalL N (u_i · a) = evalL N (u_{i+1} · a)` in **every** finite Laver table `A_N` with `N ≤ κ₄`.
3. **Why `(0, 7)` and `W 66` sit at the `N > κ₄` boundary**: `W 66` has `evalL 4 (W 66) = 2 ∈ RangeU_4(0)` and `action H (W 66) 3 = 7`. Because `Care (root H) 3 0` holds, `term H (W 66) ∈ Inv (root H) 0` would immediately settle `(0, 7)` (and hence `(0, 11)`). Yet no finite table `A_N` with `N ≤ κ₄` (including all `N ≤ 256`) can distinguish `u_0 · W 66` from `u_1 · W 66`. Deciding whether `W 66 ∈ Inv (root H) 0` (or finding a genuine element of `Inv \ RangeU`) strictly requires working at levels `N > κ₄` where the period of `u_0, u_1` exceeds `16`.

---

## 3. Plain Statement of Limitations (Weaker-Than-It-Looks Caveats)

- **Conditional on `H : Leveled`**: As throughout Track A (`GeminiTrackALimitExact2`, `GeminiTrackAExactTransfer`), all concrete theorems are parameterized by `H : Leveled` (existence of a leveled embedding algebra / `I3`-level hypothesis).
- **Row 20 (`Limit.Exact (root H)`) remains open**: This work closes the `i = 2` `RangeU` exhaustion barrier and establishes the mod-16 / period-16 structure of `Inv` below `κ₄`, but does **not** prove `Limit.Exact (root H)` or settle `(0, 7)` unconditionally.
- **`Inv` mod-16 necessity is proved for single `LTerm` elements (`term H a`)**: Arbitrary elements of `(initial H).A` are finite compositions of `Canonical` terms (`RealizeLaverLists`); extending `inv_LTerm_i_mod16` to arbitrary multi-letter compositions in `Inv (root H) i` is not proved here.
- **`care_7_0_of_W66_mem_inv` is conditional**: It is an implication `term H (W 66) ∈ Inv (root H) 0 → Care (root H) 7 0 ∧ ExactAt (root H) 0 7`, not a proof of the antecedent. Indeed, `evalN_u0_eq_u1_W66_of_le_kappa4` shows why verifying or refuting the antecedent requires `N > κ₄` (not just `A_8` or `A_{256}`).

---

## 4. Exact `#print axioms` Output

Command run:
```sh
/srv/vault/projects/gemini-mcp/bin/lean -j2 /srv/vault/_Inbox/gemini/logic-unity/GeminiTrackAInvAndI2.lean
```
Exit status: `0` (zero warnings, zero errors).

```text
'LogicUnity.CrossRepo.GeminiTrackAInvAndI2.u2_dot_W5_ge_kappa4' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiTrackAInvAndI2.u2_dot_W6_ge_kappa4' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiTrackAInvAndI2.u2_dot_W9_ge_kappa4' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiTrackAInvAndI2.u2_dot_W10_ge_kappa4' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiTrackAInvAndI2.u2_dot_W_boundedOrIn' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiTrackAInvAndI2.rangeU_2_boundedOrIn' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiTrackAInvAndI2.no_rangeU_2_transfer_other_above_12' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiTrackAInvAndI2.inv_LTerm_0_mod16' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.GeminiTrackAInvAndI2.inv_LTerm_1_mod16' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.GeminiTrackAInvAndI2.inv_LTerm_2_mod16' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.GeminiTrackAInvAndI2.evalN_u0_eq_u1_of_mod16' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiTrackAInvAndI2.evalN_u1_eq_u2_of_mod16' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiTrackAInvAndI2.evalN_u2_eq_u3_of_mod16' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiTrackAInvAndI2.evalN_u0_eq_u1_W66_of_le_kappa4' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiTrackAInvAndI2.action_W66_3' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.GeminiTrackAInvAndI2.care_7_0_of_W66_mem_inv' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiTrackAInvAndI2.exactAt_0_7_of_W66_mem_inv' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
```
