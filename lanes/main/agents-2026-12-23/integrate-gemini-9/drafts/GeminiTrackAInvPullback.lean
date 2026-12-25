import LogicUnity.CrossRepo.GeminiTrackAInvObstructions
import LogicUnity.CrossRepo.GeminiTrackAInvSeparation
import LogicUnity.CrossRepo.RealizeTableNine
import Proofs.III25.FunctionalPrefix
import Lean

/-!
# Track A `Limit.Exact (root H)`: Application-Pullback Obstructions on `Inv (root H) i`
# and Elimination of `W 34`, `W 98`, `W 112`, `W 114`, `W 124`

This module advances Row 20 of `BLOCKED-OPUS56.md` (`Limit.Exact (root H)`) beyond
`GeminiTrackAInvObstructions` and `GeminiTrackAInvSeparation`.

## Main Results

1. **General Application-Pullback Laws (`not_mem_inv_of_eval_app_right`,
   `not_mem_inv_of_eval_self_app`, `not_mem_inv_of_eval_action_care`)**:
   Because `Inv (root H) i` is closed under `(initial H).app`, any `a : LTerm` whose
   finite-table product `a · w` (with `w ∈ Inv (root H) i`) or self-product `a · a`
   lands in an already-excluded `evalL n` residue class lies outside `Inv (root H) i`.
   Similarly, any `a` whose `evalL n` value forces `action H a m = k` with `Care m i`
   and `¬ Care k i` lies outside `Inv (root H) i`.

2. **Full Pullback Residue Classes for `i = 0, 1, 2`**:
   - `i = 0`, mod 64 (`not_mem_inv_0_of_eval6_pullback`): every `a : LTerm` with
     `evalL 6 a ∈ {16, 18, 28, 30, 32, 34, 44}` satisfies `term H a ∉ Inv (root H) 0`.
   - `i = 0`, mod 128 (`not_mem_inv_0_of_eval7_pullback`): every `a : LTerm` with
     `evalL 7 a ∈ {48, 50, 60, 62, 64, 66}` satisfies `term H a ∉ Inv (root H) 0`.
   - `i = 0`, mod 512 (`not_mem_inv_0_of_eval9_eq_112`, `_124`, `_114`): every `a : LTerm`
     with `evalL 9 a ∈ {112, 114, 124}` satisfies `term H a ∉ Inv (root H) 0`.
   - `i = 1`, mod 64 (`not_mem_inv_1_of_eval6_pullback`): every `a : LTerm` with
     `evalL 6 a ∈ {16, 19, 28, 31, 32, 35, 44, 47}` satisfies `term H a ∉ Inv (root H) 1`.
   - `i = 2`, mod 128 (`not_mem_inv_2_of_eval7_pullback`): every `a : LTerm` with
     `evalL 7 a ∈ {16, 29, 30, 31, 32, 45, 46, 47, 48, 61, 62, 63, 64, 77, 78, 79}`
     satisfies `term H a ∉ Inv (root H) 2`.

3. **Concrete Refutations & Strict Above-`κ₄` Separations**:
   - Eliminates `W 34` and the $A_{10}$-survivor `W 98` purely in `A_6` (`evalL 6 = 34`).
   - Eliminates `W 112`, `W 124`, and the named reverse-obstruction `W 114` in `A_9`.
   - Proves strict finite-table separation above `κ₄` for all five numerals
     `W 34, W 98, W 112, W 114, W 124`.
-/

namespace LogicUnity.CrossRepo.GeminiTrackAInvPullback

open LogicUnity.TrackA LaverFBridge AppDyadicCritical RealizeAbstractTables
open RealizeQiUniversality
open LogicUnity.CrossRepo.JointPinsRoom
open LogicUnity.CrossRepo.JointPinsRoom.Full.Limit
open LogicUnity.CrossRepo.GeminiTrackALimitExact2
open LogicUnity.CrossRepo.GeminiTrackAExactTransfer
open LogicUnity.CrossRepo.GeminiTrackAInvAndI2
open LogicUnity.CrossRepo.GeminiTrackAInvObstructions
open LogicUnity.CrossRepo.GeminiTrackAInvSeparation
open Proofs.III25 AppFiniteCriticalAction RealizeTapePointwise

/-! ## Section 1: Kernel-checked `A_9` (`512`) table and dyadic projections -/

section Tables

open Lean Elab Command in
set_option maxHeartbeats 4000000 in
run_cmd do
  let size := 512
  let mut t : Array (Array Nat) := Array.replicate size #[]
  for i in [1:size] do
    let x := size - i
    let mut y := x + 1
    let mut r := #[y]
    for _ in [1:size] do
      if y == size then break
      let p := t[y]!
      y := p[x % p.size]!
      r := r.push y
    t := t.set! x r
  let table := t
  let arg := mkIdent `a
  let rec branch (lo : Nat) : Nat → CommandElabM Term
    | 0 => do
      let vals : Array Term := table[lo]!.map fun x => quote x
      `(some #[$[$vals],*])
    | d + 1 => do
      let mid := lo + 2 ^ d
      let l ← branch lo d
      let r ← branch mid d
      `(if $arg < $(quote mid) then $l else $r)
  let expr ← branch 0 9
  elabCommand (← `(private def $(mkIdent `cand512) ($arg : ℕ) : Option (Array ℕ) := $expr))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6400000 in
private theorem verified512 : fPrefixesCheck 512 cand512 = true := by decide +kernel

private theorem cell512 {a b v : ℕ} (ha : 0 < a) (hA : a < 512) (hb : 0 < b)
    (hB : b ≤ 512) (r : fReadTable 512 cand512 a b = some v) :
    value 512 a b = v := by
  apply fReadTable_sound_given_rows (value_source 512) ha hA.le hb hB _ r
  intro xs e
  exact fPrefix_sound (value_source 512) verified512 ha hA e

private theorem cell64 {a b v512 v64 : ℕ} (ha : 0 < a) (hA : a ≤ 64) (hb : 0 < b)
    (hB : b ≤ 64) (r : fReadTable 512 cand512 a b = some v512)
    (hres : PositiveResidue 64 v512 = v64) :
    value 64 a b = v64 := by
  have h512 : value 512 a b = v512 := cell512 ha (by omega) hb (by omega) r
  have hproj := dyadic_projection (N := 512) 6 (by decide) a b ha (by omega) hb (by omega)
  rw [h512] at hproj
  change PositiveResidue 64 v512 = value 64 (PositiveResidue 64 a) (PositiveResidue 64 b) at hproj
  rw [positiveResidue_identity ha hA, positiveResidue_identity hb hB] at hproj
  exact hproj.symm.trans hres

private theorem cell128 {a b v512 v128 : ℕ} (ha : 0 < a) (hA : a ≤ 128) (hb : 0 < b)
    (hB : b ≤ 128) (r : fReadTable 512 cand512 a b = some v512)
    (hres : PositiveResidue 128 v512 = v128) :
    value 128 a b = v128 := by
  have h512 : value 512 a b = v512 := cell512 ha (by omega) hb (by omega) r
  have hproj := dyadic_projection (N := 512) 7 (by decide) a b ha (by omega) hb (by omega)
  rw [h512] at hproj
  change PositiveResidue 128 v512 = value 128 (PositiveResidue 128 a) (PositiveResidue 128 b) at hproj
  rw [positiveResidue_identity ha hA, positiveResidue_identity hb hB] at hproj
  exact hproj.symm.trans hres

end Tables

/-! ## Section 2: General Application-Pullback and `Care`-Action Laws -/

section GeneralLaws

variable (H : Leveled)

private theorem term_dot_eq_app (a b : LTerm) :
    term (initial H) (root H) (.dot a b) =
      (initial H).app (term (initial H) (root H) a) (term (initial H) (root H) b) :=
  rfl

private theorem initial_term_act_local (a : LTerm) (m : ℕ) :
    (initial H).act (term (initial H) (root H) a) m = action H a m := by
  have h1 : term (initial H) (root H) a =
      RealizeLaverLists.single (canonicalAlgebra H) (Quotient.mk termSetoid a) := by
    rw [← eval_pure (C := ops H) (j := root H) a]
    exact gen_term H a
  rw [h1]
  rfl

private theorem uWord_app_term_local (i : ℕ) (a : LTerm) :
    (initial H).app (uWord (initial H) (root H) i) (term (initial H) (root H) a) =
      term (initial H) (root H) (.dot (uL i) a) := by
  rw [← u_eval (initial H) (root H) i]
  rfl

private theorem sig_eq_of_eval_table_local (N : ℕ) (a : LTerm) (k v : ℕ)
    (hk : k < N) (hev : evalL N a = v) (hdvd : 2 ^ k ∣ v) (hndvd : ¬ 2 ^ (k + 1) ∣ v) :
    sig H a = k := by
  have hle : k ≤ sig H a :=
    (sig_zero H a k).mp ((eval_dvd a (Nat.le_of_lt hk)).mp (hev ▸ hdvd))
  have hlt : ¬ (k + 1 ≤ sig H a) := fun h =>
    hndvd (hev ▸ (eval_dvd a hk).mpr ((sig_zero H a (k + 1)).mpr h))
  omega

private theorem eval_dot_dyadic_local (N : ℕ) (a : LTerm) (k : ℕ) (hk : k ≤ N) :
    evalL N (.dot a (dyadic k)) = value (2 ^ N) (evalL N a) (2 ^ k) := by
  change value (2 ^ N) (evalL N a) (evalL N (dyadic k)) = _
  rw [dyadic_eval,
      positiveResidue_identity (Nat.two_pow_pos k) (Nat.pow_le_pow_right (by decide) hk)]

private theorem evalL_proj_le_local {m n : ℕ} (hmn : m ≤ n) (t : LTerm) :
    PositiveResidue (2 ^ m) (evalL n t) = evalL m t := by
  induction t with
  | gen =>
    change PositiveResidue (2 ^ m) 1 = 1
    exact positiveResidue_identity (by decide) Nat.one_le_two_pow
  | dot a b iha ihb =>
    change PositiveResidue (2 ^ m) (value (2 ^ n) (evalL n a) (evalL n b)) =
      value (2 ^ m) (evalL m a) (evalL m b)
    rw [← iha, ← ihb]
    have ha := evalL_range n a
    have hb := evalL_range n b
    exact dyadic_projection (N := 2 ^ n) m (pow_dvd_pow 2 hmn) _ _ ha.1 ha.2 hb.1 hb.2

/-- **General Right-Application Pullback Law**: if `w ∈ Inv (root H) i`, the finite-table
product `a · w` evaluates to `v` in `A_n`, and every term evaluating to `v` in `A_n` lies
outside `Inv (root H) i`, then `a` itself lies outside `Inv (root H) i`. -/
theorem not_mem_inv_of_eval_app_right {i n r rw v : ℕ} {a w : LTerm}
    (hw : term (initial H) (root H) w ∈ Inv (D := initial H) (root H) i)
    (ha : evalL n a = r) (hwr : evalL n w = rw) (hval : value (2 ^ n) r rw = v)
    (hbad : ∀ b : LTerm, evalL n b = v →
      term (initial H) (root H) b ∉ Inv (D := initial H) (root H) i) :
    term (initial H) (root H) a ∉ Inv (D := initial H) (root H) i := by
  intro hinv
  have hprod : term (initial H) (root H) (.dot a w) ∈ Inv (D := initial H) (root H) i :=
    app_mem_inv (root H) hinv hw
  have hev : evalL n (.dot a w) = v := by
    change value (2 ^ n) (evalL n a) (evalL n w) = v
    rw [ha, hwr, hval]
  exact hbad (.dot a w) hev hprod

/-- **General Self-Application Pullback Law**: if `a · a` evaluates to `v` in `A_n`, and
every term evaluating to `v` in `A_n` lies outside `Inv (root H) i`, then `a` itself
lies outside `Inv (root H) i`. -/
theorem not_mem_inv_of_eval_self_app {i n r v : ℕ} {a : LTerm}
    (ha : evalL n a = r) (hval : value (2 ^ n) r r = v)
    (hbad : ∀ b : LTerm, evalL n b = v →
      term (initial H) (root H) b ∉ Inv (D := initial H) (root H) i) :
    term (initial H) (root H) a ∉ Inv (D := initial H) (root H) i := by
  intro hinv
  have hprod : term (initial H) (root H) (.dot a a) ∈ Inv (D := initial H) (root H) i :=
    app_mem_inv (root H) hinv hinv
  have hev : evalL n (.dot a a) = v := by
    change value (2 ^ n) (evalL n a) (evalL n a) = v
    rw [ha, hval]
  exact hbad (.dot a a) hev hprod

/-- **General `Care`-Action Residue Law**: if `evalL n a = r` forces `action H a m = k`
(via `value (2 ^ n) r (2 ^ m) = v` with `v₂(v) = k < n`), while `Care (root H) m i` and
`¬ Care (root H) k i`, then `term H a ∉ Inv (root H) i`. -/
theorem not_mem_inv_of_eval_action_care {i n r m k v : ℕ} {a : LTerm}
    (ha : evalL n a = r) (hm : m ≤ n) (hk : k < n)
    (hval : value (2 ^ n) r (2 ^ m) = v)
    (hdvd : 2 ^ k ∣ v) (hndvd : ¬ 2 ^ (k + 1) ∣ v)
    (hcm : Care (D := initial H) (root H) m i)
    (hnck : ¬ Care (D := initial H) (root H) k i) :
    term (initial H) (root H) a ∉ Inv (D := initial H) (root H) i := by
  intro hinv
  have hact : action H a m = k :=
    sig_eq_of_eval_table_local H n (.dot a (dyadic m)) k v hk
      (by rw [eval_dot_dyadic_local n a m hm, ha, hval]) hdvd hndvd
  have hck := (care_of_mem_inv (root H) hinv m).mpr hcm
  rw [initial_term_act_local H a m, hact] at hck
  exact hnck hck

private theorem uWord_app_self_local :
    ∀ i : ℕ, (initial H).app (uWord (initial H) (root H) i) (uWord (initial H) (root H) i) =
      uWord (initial H) (root H) (i + 1)
  | 0 => rfl
  | i + 1 => by
    change (initial H).app ((initial H).app (uWord (initial H) (root H) 0) (uWord (initial H) (root H) i))
      ((initial H).app (uWord (initial H) (root H) 0) (uWord (initial H) (root H) i)) =
      (initial H).app (uWord (initial H) (root H) 0) (uWord (initial H) (root H) (i + 1))
    rw [← (initial H).ld, uWord_app_self_local i]

private theorem not_care_step_local (i m : ℕ) :
    ¬ Care (D := initial H) (root H) (step (D := initial H) (root H) i m) i := by
  intro hc
  apply hc
  change (initial H).act (uWord (initial H) (root H) i)
      ((initial H).act (uWord (initial H) (root H) i) m) =
    (initial H).act (uWord (initial H) (root H) (i + 1))
      ((initial H).act (uWord (initial H) (root H) i) m)
  rw [← uWord_app_self_local H i, (initial H).act_app]

private theorem not_care_root_8_0 : ¬ Care (D := initial H) (root H) 8 0 := by
  rw [← step_root_0_3 H]
  exact not_care_step_local H 0 3

end GeneralLaws

/-! ## Section 3: Pullback Residue Classes for `i = 0` and Elimination of `W 34, W 98, W 112, W 114, W 124` -/

section PullbackI0

variable (H : Leveled)

private theorem eval9_uL1 : evalL 9 (uL 1) = 2 := RealizeTableNine.generator.1

private theorem eval9_uL2 : evalL 9 (uL 2) = 12 := by
  change value 512 1 (evalL 9 (uL 1)) = 12
  rw [eval9_uL1]
  exact RealizeTableNine.generator.2.1

private theorem eval6_uL1 : evalL 6 (uL 1) = 2 := by
  rw [← evalL_proj_le_local (by decide : 6 ≤ 9) (uL 1), eval9_uL1]; decide

private theorem eval6_uL2 : evalL 6 (uL 2) = 12 := by
  rw [← evalL_proj_le_local (by decide : 6 ≤ 9) (uL 2), eval9_uL2]; decide

private theorem eval7_uL1 : evalL 7 (uL 1) = 2 := by
  rw [← evalL_proj_le_local (by decide : 7 ≤ 9) (uL 1), eval9_uL1]; decide

private theorem eval7_uL2 : evalL 7 (uL 2) = 12 := by
  rw [← evalL_proj_le_local (by decide : 7 ≤ 9) (uL 2), eval9_uL2]; decide

private theorem uL1_mem_inv_0 :
    term (initial H) (root H) (uL 1) ∈ Inv (D := initial H) (root H) 0 := by
  rw [u_eval (initial H) (root H) 1]
  exact uWord_mem_inv (root H) (by decide)

private theorem uL2_mem_inv_0 :
    term (initial H) (root H) (uL 2) ∈ Inv (D := initial H) (root H) 0 := by
  rw [u_eval (initial H) (root H) 2]
  exact uWord_mem_inv (root H) (by decide)

/-! ### `i = 0`, mod 64 pullback of `{44}`: `{16, 18, 28, 30, 32, 34, 44}` -/

theorem not_mem_inv_0_of_eval6_eq_34 {a : LTerm} (ha : evalL 6 a = 34) :
    term (initial H) (root H) a ∉ Inv (D := initial H) (root H) 0 :=
  not_mem_inv_of_eval_self_app H ha
    (cell64 (v512 := 44) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide))
    (fun _ hb => not_mem_inv_0_of_eval6_eq_44 H hb)

theorem not_mem_inv_0_of_eval6_eq_32 {a : LTerm} (ha : evalL 6 a = 32) :
    term (initial H) (root H) a ∉ Inv (D := initial H) (root H) 0 :=
  not_mem_inv_of_eval_app_right H (uL2_mem_inv_0 H) ha eval6_uL2
    (cell64 (v512 := 44) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide))
    (fun _ hb => not_mem_inv_0_of_eval6_eq_44 H hb)

theorem not_mem_inv_0_of_eval6_eq_16 {a : LTerm} (ha : evalL 6 a = 16) :
    term (initial H) (root H) a ∉ Inv (D := initial H) (root H) 0 :=
  not_mem_inv_of_eval_self_app H ha
    (cell64 (v512 := 32) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide))
    (fun _ hb => not_mem_inv_0_of_eval6_eq_32 H hb)

theorem not_mem_inv_0_of_eval6_eq_18 {a : LTerm} (ha : evalL 6 a = 18) :
    term (initial H) (root H) a ∉ Inv (D := initial H) (root H) 0 :=
  not_mem_inv_of_eval_app_right H (uL2_mem_inv_0 H) ha eval6_uL2
    (cell64 (v512 := 480) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide))
    (fun _ hb => not_mem_inv_0_of_eval6_eq_32 H hb)

theorem not_mem_inv_0_of_eval6_eq_28 {a : LTerm} (ha : evalL 6 a = 28) :
    term (initial H) (root H) a ∉ Inv (D := initial H) (root H) 0 :=
  not_mem_inv_of_eval_self_app H ha
    (cell64 (v512 := 480) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide))
    (fun _ hb => not_mem_inv_0_of_eval6_eq_32 H hb)

theorem not_mem_inv_0_of_eval6_eq_30 {a : LTerm} (ha : evalL 6 a = 30) :
    term (initial H) (root H) a ∉ Inv (D := initial H) (root H) 0 :=
  not_mem_inv_of_eval_self_app H ha
    (cell64 (v512 := 480) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide))
    (fun _ hb => not_mem_inv_0_of_eval6_eq_32 H hb)

/-- Full mod-64 pullback obstruction for `i = 0`: every `a` with
`evalL 6 a ∈ {16, 18, 28, 30, 32, 34, 44}` lies outside `Inv (root H) 0`. -/
theorem not_mem_inv_0_of_eval6_pullback {a : LTerm}
    (ha : evalL 6 a = 16 ∨ evalL 6 a = 18 ∨ evalL 6 a = 28 ∨ evalL 6 a = 30 ∨
          evalL 6 a = 32 ∨ evalL 6 a = 34 ∨ evalL 6 a = 44) :
    term (initial H) (root H) a ∉ Inv (D := initial H) (root H) 0 := by
  rcases ha with h | h | h | h | h | h | h
  · exact not_mem_inv_0_of_eval6_eq_16 H h
  · exact not_mem_inv_0_of_eval6_eq_18 H h
  · exact not_mem_inv_0_of_eval6_eq_28 H h
  · exact not_mem_inv_0_of_eval6_eq_30 H h
  · exact not_mem_inv_0_of_eval6_eq_32 H h
  · exact not_mem_inv_0_of_eval6_eq_34 H h
  · exact not_mem_inv_0_of_eval6_eq_44 H h

/-! ### `i = 0`, mod 128 pullback of `{66}`: `{48, 50, 60, 62, 64, 66}` -/

theorem not_mem_inv_0_of_eval7_eq_64 {a : LTerm} (ha : evalL 7 a = 64) :
    term (initial H) (root H) a ∉ Inv (D := initial H) (root H) 0 :=
  not_mem_inv_of_eval_app_right H (uL1_mem_inv_0 H) ha eval7_uL1
    (cell128 (v512 := 66) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide))
    (fun _ hb => not_mem_inv_0_of_eval7_eq_66 H hb)

theorem not_mem_inv_0_of_eval7_eq_48 {a : LTerm} (ha : evalL 7 a = 48) :
    term (initial H) (root H) a ∉ Inv (D := initial H) (root H) 0 :=
  not_mem_inv_of_eval_self_app H ha
    (cell128 (v512 := 192) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide))
    (fun _ hb => not_mem_inv_0_of_eval7_eq_64 H hb)

theorem not_mem_inv_0_of_eval7_eq_50 {a : LTerm} (ha : evalL 7 a = 50) :
    term (initial H) (root H) a ∉ Inv (D := initial H) (root H) 0 :=
  not_mem_inv_of_eval_app_right H (uL2_mem_inv_0 H) ha eval7_uL2
    (cell128 (v512 := 448) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide))
    (fun _ hb => not_mem_inv_0_of_eval7_eq_64 H hb)

theorem not_mem_inv_0_of_eval7_eq_60 {a : LTerm} (ha : evalL 7 a = 60) :
    term (initial H) (root H) a ∉ Inv (D := initial H) (root H) 0 :=
  not_mem_inv_of_eval_self_app H ha
    (cell128 (v512 := 448) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide))
    (fun _ hb => not_mem_inv_0_of_eval7_eq_64 H hb)

theorem not_mem_inv_0_of_eval7_eq_62 {a : LTerm} (ha : evalL 7 a = 62) :
    term (initial H) (root H) a ∉ Inv (D := initial H) (root H) 0 :=
  not_mem_inv_of_eval_self_app H ha
    (cell128 (v512 := 448) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide))
    (fun _ hb => not_mem_inv_0_of_eval7_eq_64 H hb)

/-- Full mod-128 pullback obstruction for `i = 0`: every `a` with
`evalL 7 a ∈ {48, 50, 60, 62, 64, 66}` lies outside `Inv (root H) 0`. -/
theorem not_mem_inv_0_of_eval7_pullback {a : LTerm}
    (ha : evalL 7 a = 48 ∨ evalL 7 a = 50 ∨ evalL 7 a = 60 ∨
          evalL 7 a = 62 ∨ evalL 7 a = 64 ∨ evalL 7 a = 66) :
    term (initial H) (root H) a ∉ Inv (D := initial H) (root H) 0 := by
  rcases ha with h | h | h | h | h | h
  · exact not_mem_inv_0_of_eval7_eq_48 H h
  · exact not_mem_inv_0_of_eval7_eq_50 H h
  · exact not_mem_inv_0_of_eval7_eq_60 H h
  · exact not_mem_inv_0_of_eval7_eq_62 H h
  · exact not_mem_inv_0_of_eval7_eq_64 H h
  · exact not_mem_inv_0_of_eval7_eq_66 H h

/-! ### `i = 0`, mod 512 (`A_9`) obstructions: `evalL 9 a ∈ {112, 114, 124}` -/

/-- Every `a` with `evalL 9 a = 112` lies outside `Inv (root H) 0` (maps `5 ↦ 8`). -/
theorem not_mem_inv_0_of_eval9_eq_112 {a : LTerm} (ha : evalL 9 a = 112) :
    term (initial H) (root H) a ∉ Inv (D := initial H) (root H) 0 :=
  not_mem_inv_of_eval_action_care H ha (m := 5) (k := 8) (v := 256)
    (by decide) (by decide)
    (cell512 (by decide) (by decide) (by decide) (by decide) (by decide +kernel))
    (by decide) (by decide) (care_root_5_0 H) (not_care_root_8_0 H)

/-- Every `a` with `evalL 9 a = 124` lies outside `Inv (root H) 0` (maps `3 ↦ 8`). -/
theorem not_mem_inv_0_of_eval9_eq_124 {a : LTerm} (ha : evalL 9 a = 124) :
    term (initial H) (root H) a ∉ Inv (D := initial H) (root H) 0 :=
  not_mem_inv_of_eval_action_care H ha (m := 3) (k := 8) (v := 256)
    (by decide) (by decide)
    (cell512 (by decide) (by decide) (by decide) (by decide) (by decide +kernel))
    (by decide) (by decide) (care_root_3_0 H) (not_care_root_8_0 H)

/-- Every `a` with `evalL 9 a = 114` lies outside `Inv (root H) 0`
(via pullback `a · u_1`, since `value 512 114 2 = 124`). -/
theorem not_mem_inv_0_of_eval9_eq_114 {a : LTerm} (ha : evalL 9 a = 114) :
    term (initial H) (root H) a ∉ Inv (D := initial H) (root H) 0 :=
  not_mem_inv_of_eval_app_right H (uL1_mem_inv_0 H) ha eval9_uL1
    (cell512 (by decide) (by decide) (by decide) (by decide) (by decide +kernel))
    (fun _ hb => not_mem_inv_0_of_eval9_eq_124 H hb)

/-! ### Concrete Numeral Refutations and Strict Above-`κ₄` Separations (`W 34, W 98, W 112, W 114, W 124`) -/

private theorem eval_W_proj {m r : ℕ} (hm : m ≤ 9) (hr : 0 < r) (hr256 : r ≤ 256) :
    evalL m (RoadStem256.W r) = PositiveResidue (2 ^ m) r := by
  rw [← evalL_proj_le_local hm (RoadStem256.W r),
      numeral_at (N := 9) hr (by omega : r ≤ 2 ^ 9)]

theorem W34_not_mem_inv_0 :
    term (initial H) (root H) (RoadStem256.W 34) ∉ Inv (D := initial H) (root H) 0 :=
  not_mem_inv_0_of_eval6_eq_34 H (by rw [eval_W_proj (by decide) (by decide) (by decide)]; decide)

/-- Eliminates the $A_{10}$-survivor `W 98` purely in `A_6` (`evalL 6 (W 98) = 34`). -/
theorem W98_not_mem_inv_0 :
    term (initial H) (root H) (RoadStem256.W 98) ∉ Inv (D := initial H) (root H) 0 :=
  not_mem_inv_0_of_eval6_eq_34 H (by rw [eval_W_proj (by decide) (by decide) (by decide)]; decide)

theorem W112_not_mem_inv_0 :
    term (initial H) (root H) (RoadStem256.W 112) ∉ Inv (D := initial H) (root H) 0 :=
  not_mem_inv_0_of_eval9_eq_112 H (numeral_at (N := 9) (by decide) (by decide))

/-- Eliminates the named reverse-obstruction `W 114` in `A_9`. -/
theorem W114_not_mem_inv_0 :
    term (initial H) (root H) (RoadStem256.W 114) ∉ Inv (D := initial H) (root H) 0 :=
  not_mem_inv_0_of_eval9_eq_114 H (numeral_at (N := 9) (by decide) (by decide))

theorem W124_not_mem_inv_0 :
    term (initial H) (root H) (RoadStem256.W 124) ∉ Inv (D := initial H) (root H) 0 :=
  not_mem_inv_0_of_eval9_eq_124 H (numeral_at (N := 9) (by decide) (by decide))

theorem W34_separates_above_kappa4 :
    (∀ N ≤ kappa (initial H) (root H) 4,
      evalL N (.dot (uL 0) (RoadStem256.W 34)) = evalL N (.dot (uL 1) (RoadStem256.W 34))) ∧
    (∃ N, kappa (initial H) (root H) 4 < N ∧
      evalL N (.dot (uL 0) (RoadStem256.W 34)) ≠ evalL N (.dot (uL 1) (RoadStem256.W 34))) := by
  have h4 : evalL 4 (RoadStem256.W 34) = 2 := by
    rw [eval_W_proj (by decide) (by decide) (by decide)]; decide
  have hagree := evalN_u0_eq_u1_of_mod16 H (Or.inl h4)
  exact ⟨hagree, exists_gt_kappa4_evalL_ne_of_not_mem_inv H hagree (W34_not_mem_inv_0 H)⟩

theorem W98_separates_above_kappa4 :
    (∀ N ≤ kappa (initial H) (root H) 4,
      evalL N (.dot (uL 0) (RoadStem256.W 98)) = evalL N (.dot (uL 1) (RoadStem256.W 98))) ∧
    (∃ N, kappa (initial H) (root H) 4 < N ∧
      evalL N (.dot (uL 0) (RoadStem256.W 98)) ≠ evalL N (.dot (uL 1) (RoadStem256.W 98))) := by
  have h4 : evalL 4 (RoadStem256.W 98) = 2 := by
    rw [eval_W_proj (by decide) (by decide) (by decide)]; decide
  have hagree := evalN_u0_eq_u1_of_mod16 H (Or.inl h4)
  exact ⟨hagree, exists_gt_kappa4_evalL_ne_of_not_mem_inv H hagree (W98_not_mem_inv_0 H)⟩

theorem W112_separates_above_kappa4 :
    (∀ N ≤ kappa (initial H) (root H) 4,
      evalL N (.dot (uL 0) (RoadStem256.W 112)) = evalL N (.dot (uL 1) (RoadStem256.W 112))) ∧
    (∃ N, kappa (initial H) (root H) 4 < N ∧
      evalL N (.dot (uL 0) (RoadStem256.W 112)) ≠ evalL N (.dot (uL 1) (RoadStem256.W 112))) := by
  have h4 : evalL 4 (RoadStem256.W 112) = 16 := by
    rw [eval_W_proj (by decide) (by decide) (by decide)]; decide
  have hagree := evalN_u0_eq_u1_of_mod16 H (Or.inr (Or.inr (Or.inr h4)))
  exact ⟨hagree, exists_gt_kappa4_evalL_ne_of_not_mem_inv H hagree (W112_not_mem_inv_0 H)⟩

theorem W114_separates_above_kappa4 :
    (∀ N ≤ kappa (initial H) (root H) 4,
      evalL N (.dot (uL 0) (RoadStem256.W 114)) = evalL N (.dot (uL 1) (RoadStem256.W 114))) ∧
    (∃ N, kappa (initial H) (root H) 4 < N ∧
      evalL N (.dot (uL 0) (RoadStem256.W 114)) ≠ evalL N (.dot (uL 1) (RoadStem256.W 114))) := by
  have h4 : evalL 4 (RoadStem256.W 114) = 2 := by
    rw [eval_W_proj (by decide) (by decide) (by decide)]; decide
  have hagree := evalN_u0_eq_u1_of_mod16 H (Or.inl h4)
  exact ⟨hagree, exists_gt_kappa4_evalL_ne_of_not_mem_inv H hagree (W114_not_mem_inv_0 H)⟩

theorem W124_separates_above_kappa4 :
    (∀ N ≤ kappa (initial H) (root H) 4,
      evalL N (.dot (uL 0) (RoadStem256.W 124)) = evalL N (.dot (uL 1) (RoadStem256.W 124))) ∧
    (∃ N, kappa (initial H) (root H) 4 < N ∧
      evalL N (.dot (uL 0) (RoadStem256.W 124)) ≠ evalL N (.dot (uL 1) (RoadStem256.W 124))) := by
  have h4 : evalL 4 (RoadStem256.W 124) = 12 := by
    rw [eval_W_proj (by decide) (by decide) (by decide)]; decide
  have hagree := evalN_u0_eq_u1_of_mod16 H (Or.inr (Or.inl h4))
  exact ⟨hagree, exists_gt_kappa4_evalL_ne_of_not_mem_inv H hagree (W124_not_mem_inv_0 H)⟩

end PullbackI0

/-! ## Section 4: Pullback Residue Classes for `i = 1` (mod 64) and `i = 2` (mod 128) -/

section PullbackI1I2

variable (H : Leveled)

private theorem uL2_mem_inv_1 :
    term (initial H) (root H) (uL 2) ∈ Inv (D := initial H) (root H) 1 := by
  rw [u_eval (initial H) (root H) 2]
  exact uWord_mem_inv (root H) (by decide)

/-! ### `i = 1`, mod 64 pullback of `{35, 44, 47}`: `{16, 19, 28, 31, 32, 35, 44, 47}` -/

theorem not_mem_inv_1_of_eval6_eq_32 {a : LTerm} (ha : evalL 6 a = 32) :
    term (initial H) (root H) a ∉ Inv (D := initial H) (root H) 1 :=
  not_mem_inv_of_eval_app_right H (uL2_mem_inv_1 H) ha eval6_uL2
    (cell64 (v512 := 44) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide))
    (fun _ hb => not_mem_inv_1_of_eval6_eq_44 H hb)

theorem not_mem_inv_1_of_eval6_eq_16 {a : LTerm} (ha : evalL 6 a = 16) :
    term (initial H) (root H) a ∉ Inv (D := initial H) (root H) 1 :=
  not_mem_inv_of_eval_self_app H ha
    (cell64 (v512 := 32) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide))
    (fun _ hb => not_mem_inv_1_of_eval6_eq_32 H hb)

theorem not_mem_inv_1_of_eval6_eq_19 {a : LTerm} (ha : evalL 6 a = 19) :
    term (initial H) (root H) a ∉ Inv (D := initial H) (root H) 1 :=
  not_mem_inv_of_eval_app_right H (uL2_mem_inv_1 H) ha eval6_uL2
    (cell64 (v512 := 480) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide))
    (fun _ hb => not_mem_inv_1_of_eval6_eq_32 H hb)

theorem not_mem_inv_1_of_eval6_eq_28 {a : LTerm} (ha : evalL 6 a = 28) :
    term (initial H) (root H) a ∉ Inv (D := initial H) (root H) 1 :=
  not_mem_inv_of_eval_self_app H ha
    (cell64 (v512 := 480) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide))
    (fun _ hb => not_mem_inv_1_of_eval6_eq_32 H hb)

theorem not_mem_inv_1_of_eval6_eq_31 {a : LTerm} (ha : evalL 6 a = 31) :
    term (initial H) (root H) a ∉ Inv (D := initial H) (root H) 1 :=
  not_mem_inv_of_eval_self_app H ha
    (cell64 (v512 := 480) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide))
    (fun _ hb => not_mem_inv_1_of_eval6_eq_32 H hb)

/-- Full mod-64 pullback obstruction for `i = 1`: every `a` with
`evalL 6 a ∈ {16, 19, 28, 31, 32, 35, 44, 47}` lies outside `Inv (root H) 1`. -/
theorem not_mem_inv_1_of_eval6_pullback {a : LTerm}
    (ha : evalL 6 a = 16 ∨ evalL 6 a = 19 ∨ evalL 6 a = 28 ∨ evalL 6 a = 31 ∨
          evalL 6 a = 32 ∨ evalL 6 a = 35 ∨ evalL 6 a = 44 ∨ evalL 6 a = 47) :
    term (initial H) (root H) a ∉ Inv (D := initial H) (root H) 1 := by
  rcases ha with h | h | h | h | h | h | h | h
  · exact not_mem_inv_1_of_eval6_eq_16 H h
  · exact not_mem_inv_1_of_eval6_eq_19 H h
  · exact not_mem_inv_1_of_eval6_eq_28 H h
  · exact not_mem_inv_1_of_eval6_eq_31 H h
  · exact not_mem_inv_1_of_eval6_eq_32 H h
  · exact not_mem_inv_1_of_eval6_eq_35 H h
  · exact not_mem_inv_1_of_eval6_eq_44 H h
  · exact not_mem_inv_1_of_eval6_eq_47 H h

/-! ### `i = 2`, mod 128 pullback of `{79}`: `{16, 29, 30, 31, 32, 45, 46, 47, 48, 61, 62, 63, 64, 77, 78, 79}` -/

private theorem uL2_gen_mem_inv_2 :
    term (initial H) (root H) (.dot (uL 2) .gen) ∈ Inv (D := initial H) (root H) 2 := by
  rw [← uWord_app_term_local H 2 .gen]
  exact uWord_app_mem_inv (root H) 2 _

private theorem uL2_uL1_mem_inv_2 :
    term (initial H) (root H) (.dot (uL 2) (uL 1)) ∈ Inv (D := initial H) (root H) 2 := by
  rw [← uWord_app_term_local H 2 (uL 1)]
  exact uWord_app_mem_inv (root H) 2 _

private theorem uL2_W3_mem_inv_2 :
    term (initial H) (root H) (.dot (uL 2) (RoadStem256.W 3)) ∈ Inv (D := initial H) (root H) 2 := by
  rw [← uWord_app_term_local H 2 (RoadStem256.W 3)]
  exact uWord_app_mem_inv (root H) 2 _

private theorem eval7_uL2_gen : evalL 7 (.dot (uL 2) .gen) = 13 := by
  change value 128 (evalL 7 (uL 2)) 1 = 13
  rw [eval7_uL2]
  exact cell128 (v512 := 13) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide)

private theorem eval7_uL2_uL1 : evalL 7 (.dot (uL 2) (uL 1)) = 14 := by
  change value 128 (evalL 7 (uL 2)) (evalL 7 (uL 1)) = 14
  rw [eval7_uL2, eval7_uL1]
  exact cell128 (v512 := 14) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide)

private theorem eval7_uL2_W3 : evalL 7 (.dot (uL 2) (RoadStem256.W 3)) = 15 := by
  change value 128 (evalL 7 (uL 2)) (evalL 7 (RoadStem256.W 3)) = 15
  rw [eval7_uL2, numeral_at (N := 7) (by decide) (by decide)]
  exact cell128 (v512 := 271) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide)

theorem not_mem_inv_2_of_eval7_eq_78 {a : LTerm} (ha : evalL 7 a = 78) :
    term (initial H) (root H) a ∉ Inv (D := initial H) (root H) 2 :=
  not_mem_inv_of_eval_app_right H (uL2_gen_mem_inv_2 H) ha eval7_uL2_gen
    (cell128 (v512 := 79) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide))
    (fun _ hb => not_mem_inv_2_of_eval7_eq_79 H hb)

theorem not_mem_inv_2_of_eval7_eq_77 {a : LTerm} (ha : evalL 7 a = 77) :
    term (initial H) (root H) a ∉ Inv (D := initial H) (root H) 2 :=
  not_mem_inv_of_eval_self_app H ha
    (cell128 (v512 := 78) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide))
    (fun _ hb => not_mem_inv_2_of_eval7_eq_78 H hb)

theorem not_mem_inv_2_of_eval7_eq_64 {a : LTerm} (ha : evalL 7 a = 64) :
    term (initial H) (root H) a ∉ Inv (D := initial H) (root H) 2 :=
  not_mem_inv_of_eval_app_right H (uL2_W3_mem_inv_2 H) ha eval7_uL2_W3
    (cell128 (v512 := 79) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide))
    (fun _ hb => not_mem_inv_2_of_eval7_eq_79 H hb)

theorem not_mem_inv_2_of_eval7_eq_63 {a : LTerm} (ha : evalL 7 a = 63) :
    term (initial H) (root H) a ∉ Inv (D := initial H) (root H) 2 :=
  not_mem_inv_of_eval_self_app H ha
    (cell128 (v512 := 448) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide))
    (fun _ hb => not_mem_inv_2_of_eval7_eq_64 H hb)

theorem not_mem_inv_2_of_eval7_eq_62 {a : LTerm} (ha : evalL 7 a = 62) :
    term (initial H) (root H) a ∉ Inv (D := initial H) (root H) 2 :=
  not_mem_inv_of_eval_self_app H ha
    (cell128 (v512 := 448) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide))
    (fun _ hb => not_mem_inv_2_of_eval7_eq_64 H hb)

theorem not_mem_inv_2_of_eval7_eq_61 {a : LTerm} (ha : evalL 7 a = 61) :
    term (initial H) (root H) a ∉ Inv (D := initial H) (root H) 2 :=
  not_mem_inv_of_eval_app_right H (uL2_uL1_mem_inv_2 H) ha eval7_uL2_uL1
    (cell128 (v512 := 448) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide))
    (fun _ hb => not_mem_inv_2_of_eval7_eq_64 H hb)

theorem not_mem_inv_2_of_eval7_eq_48 {a : LTerm} (ha : evalL 7 a = 48) :
    term (initial H) (root H) a ∉ Inv (D := initial H) (root H) 2 :=
  not_mem_inv_of_eval_self_app H ha
    (cell128 (v512 := 192) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide))
    (fun _ hb => not_mem_inv_2_of_eval7_eq_64 H hb)

theorem not_mem_inv_2_of_eval7_eq_47 {a : LTerm} (ha : evalL 7 a = 47) :
    term (initial H) (root H) a ∉ Inv (D := initial H) (root H) 2 :=
  not_mem_inv_of_eval_app_right H (uL2_uL1_mem_inv_2 H) ha eval7_uL2_uL1
    (cell128 (v512 := 448) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide))
    (fun _ hb => not_mem_inv_2_of_eval7_eq_64 H hb)

theorem not_mem_inv_2_of_eval7_eq_46 {a : LTerm} (ha : evalL 7 a = 46) :
    term (initial H) (root H) a ∉ Inv (D := initial H) (root H) 2 :=
  not_mem_inv_of_eval_app_right H (uL2_gen_mem_inv_2 H) ha eval7_uL2_gen
    (cell128 (v512 := 47) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide))
    (fun _ hb => not_mem_inv_2_of_eval7_eq_47 H hb)

theorem not_mem_inv_2_of_eval7_eq_45 {a : LTerm} (ha : evalL 7 a = 45) :
    term (initial H) (root H) a ∉ Inv (D := initial H) (root H) 2 :=
  not_mem_inv_of_eval_self_app H ha
    (cell128 (v512 := 46) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide))
    (fun _ hb => not_mem_inv_2_of_eval7_eq_46 H hb)

theorem not_mem_inv_2_of_eval7_eq_32 {a : LTerm} (ha : evalL 7 a = 32) :
    term (initial H) (root H) a ∉ Inv (D := initial H) (root H) 2 :=
  not_mem_inv_of_eval_self_app H ha
    (cell128 (v512 := 192) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide))
    (fun _ hb => not_mem_inv_2_of_eval7_eq_64 H hb)

theorem not_mem_inv_2_of_eval7_eq_31 {a : LTerm} (ha : evalL 7 a = 31) :
    term (initial H) (root H) a ∉ Inv (D := initial H) (root H) 2 :=
  not_mem_inv_of_eval_app_right H (uL2_uL1_mem_inv_2 H) ha eval7_uL2_uL1
    (cell128 (v512 := 448) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide))
    (fun _ hb => not_mem_inv_2_of_eval7_eq_64 H hb)

theorem not_mem_inv_2_of_eval7_eq_30 {a : LTerm} (ha : evalL 7 a = 30) :
    term (initial H) (root H) a ∉ Inv (D := initial H) (root H) 2 :=
  not_mem_inv_of_eval_app_right H (uL2_gen_mem_inv_2 H) ha eval7_uL2_gen
    (cell128 (v512 := 31) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide))
    (fun _ hb => not_mem_inv_2_of_eval7_eq_31 H hb)

theorem not_mem_inv_2_of_eval7_eq_29 {a : LTerm} (ha : evalL 7 a = 29) :
    term (initial H) (root H) a ∉ Inv (D := initial H) (root H) 2 :=
  not_mem_inv_of_eval_self_app H ha
    (cell128 (v512 := 30) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide))
    (fun _ hb => not_mem_inv_2_of_eval7_eq_30 H hb)

theorem not_mem_inv_2_of_eval7_eq_16 {a : LTerm} (ha : evalL 7 a = 16) :
    term (initial H) (root H) a ∉ Inv (D := initial H) (root H) 2 :=
  not_mem_inv_of_eval_self_app H ha
    (cell128 (v512 := 32) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide))
    (fun _ hb => not_mem_inv_2_of_eval7_eq_32 H hb)

/-- Full mod-128 pullback obstruction for `i = 2`: every `a` with
`evalL 7 a ∈ {16, 29, 30, 31, 32, 45, 46, 47, 48, 61, 62, 63, 64, 77, 78, 79}`
lies outside `Inv (root H) 2`. -/
theorem not_mem_inv_2_of_eval7_pullback {a : LTerm}
    (ha : evalL 7 a = 16 ∨ evalL 7 a = 29 ∨ evalL 7 a = 30 ∨ evalL 7 a = 31 ∨
          evalL 7 a = 32 ∨ evalL 7 a = 45 ∨ evalL 7 a = 46 ∨ evalL 7 a = 47 ∨
          evalL 7 a = 48 ∨ evalL 7 a = 61 ∨ evalL 7 a = 62 ∨ evalL 7 a = 63 ∨
          evalL 7 a = 64 ∨ evalL 7 a = 77 ∨ evalL 7 a = 78 ∨ evalL 7 a = 79) :
    term (initial H) (root H) a ∉ Inv (D := initial H) (root H) 2 := by
  rcases ha with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · exact not_mem_inv_2_of_eval7_eq_16 H h
  · exact not_mem_inv_2_of_eval7_eq_29 H h
  · exact not_mem_inv_2_of_eval7_eq_30 H h
  · exact not_mem_inv_2_of_eval7_eq_31 H h
  · exact not_mem_inv_2_of_eval7_eq_32 H h
  · exact not_mem_inv_2_of_eval7_eq_45 H h
  · exact not_mem_inv_2_of_eval7_eq_46 H h
  · exact not_mem_inv_2_of_eval7_eq_47 H h
  · exact not_mem_inv_2_of_eval7_eq_48 H h
  · exact not_mem_inv_2_of_eval7_eq_61 H h
  · exact not_mem_inv_2_of_eval7_eq_62 H h
  · exact not_mem_inv_2_of_eval7_eq_63 H h
  · exact not_mem_inv_2_of_eval7_eq_64 H h
  · exact not_mem_inv_2_of_eval7_eq_77 H h
  · exact not_mem_inv_2_of_eval7_eq_78 H h
  · exact not_mem_inv_2_of_eval7_eq_79 H h

end PullbackI1I2

end LogicUnity.CrossRepo.GeminiTrackAInvPullback

#print axioms LogicUnity.CrossRepo.GeminiTrackAInvPullback.not_mem_inv_of_eval_app_right
#print axioms LogicUnity.CrossRepo.GeminiTrackAInvPullback.not_mem_inv_of_eval_self_app
#print axioms LogicUnity.CrossRepo.GeminiTrackAInvPullback.not_mem_inv_of_eval_action_care
#print axioms LogicUnity.CrossRepo.GeminiTrackAInvPullback.not_mem_inv_0_of_eval6_pullback
#print axioms LogicUnity.CrossRepo.GeminiTrackAInvPullback.not_mem_inv_0_of_eval7_pullback
#print axioms LogicUnity.CrossRepo.GeminiTrackAInvPullback.not_mem_inv_0_of_eval9_eq_112
#print axioms LogicUnity.CrossRepo.GeminiTrackAInvPullback.not_mem_inv_0_of_eval9_eq_114
#print axioms LogicUnity.CrossRepo.GeminiTrackAInvPullback.not_mem_inv_0_of_eval9_eq_124
#print axioms LogicUnity.CrossRepo.GeminiTrackAInvPullback.W34_not_mem_inv_0
#print axioms LogicUnity.CrossRepo.GeminiTrackAInvPullback.W98_not_mem_inv_0
#print axioms LogicUnity.CrossRepo.GeminiTrackAInvPullback.W112_not_mem_inv_0
#print axioms LogicUnity.CrossRepo.GeminiTrackAInvPullback.W114_not_mem_inv_0
#print axioms LogicUnity.CrossRepo.GeminiTrackAInvPullback.W124_not_mem_inv_0
#print axioms LogicUnity.CrossRepo.GeminiTrackAInvPullback.W34_separates_above_kappa4
#print axioms LogicUnity.CrossRepo.GeminiTrackAInvPullback.W98_separates_above_kappa4
#print axioms LogicUnity.CrossRepo.GeminiTrackAInvPullback.W112_separates_above_kappa4
#print axioms LogicUnity.CrossRepo.GeminiTrackAInvPullback.W114_separates_above_kappa4
#print axioms LogicUnity.CrossRepo.GeminiTrackAInvPullback.W124_separates_above_kappa4
#print axioms LogicUnity.CrossRepo.GeminiTrackAInvPullback.not_mem_inv_1_of_eval6_pullback
#print axioms LogicUnity.CrossRepo.GeminiTrackAInvPullback.not_mem_inv_2_of_eval7_pullback
