import LogicUnity.CrossRepo.GeminiTrackALimitExact2
import LogicUnity.CrossRepo.GeminiTrackAExactTransfer
import LogicUnity.CrossRepo.GeminiTrackAInvAndI2
import LogicUnity.CrossRepo.RoadStem256
import Proofs.III25.FunctionalPrefix
import Lean

/-!
# Track A `Limit.Exact (root H)`: Finite-Table Separation Above `κ₄`,
# `dyadic`-`Care` Obstructions, Sharp `(0, 7)` Dichotomy, and `RangeU 3` Exhaustion

This module advances Row 20 of `BLOCKED-OPUS56.md` (`Limit.Exact (root H)`) beyond
`GeminiTrackAExactTransfer` and `GeminiTrackAInvAndI2` in four directions:

1. **General `Inv` vs `Observes` bridge and `dyadic`-`Care` obstruction**:
   - `term_mem_inv_of_observes`: if `evalL N (u_i · a) = evalL N (u_{i+1} · a)` for all `N`,
     then `term H a ∈ Inv (root H) i`.
   - `exists_gt_kappa4_evalL_ne_of_not_mem_inv`: any `a` that satisfies the finite-table
     invariance equation for all `N ≤ κ₄` yet satisfies `term H a ∉ Inv (root H) i` MUST
     separate `u_i · a` from `u_{i+1} · a` in some finite Laver table `A_N` with `N > κ₄`.
   - `not_mem_inv_dyadic_of_care`: for ALL `i, k : ℕ`, `Care (root H) k i` implies
     `term H (dyadic k) ∉ Inv (root H) i` (via `sig (u_i · dyadic k) = step i k`).
     This eliminates `dyadic k` from `Inv (root H) i` at every known `Care` index,
     including the entire band `4 ≤ k < κ₄` for `i = 3`.

2. **Refutation of the converse of finite-table period-16 collapse for ALL `i ∈ {0, 1, 2}`**:
   - `GeminiTrackAInvAndI2` proved that `evalL 4 a ∈ RangeU_4(i)` implies
     `∀ N ≤ κ₄, evalL N (u_i · a) = evalL N (u_{i+1} · a)`.
   - We prove the converse fails in EVERY residue class of `RangeU_4(i)` for `i = 0, 1, 2`,
     including the canonical element `dyadic 4` (which has `¬ Care 4 i` for `i = 0, 1, 2`,
     yet is eliminated from ALL THREE `Inv 0`, `Inv 1`, `Inv 2` via right-application by
     `RangeU i` in `A_8`) and explicit non-dyadic `W r` witnesses (`W 18, W 28, W 30` for
     `i = 0`; `W 19, W 28, W 31` for `i = 1`; `W 61, W 62, W 31` for `i = 2`).
   - Consequently, every one of these elements agrees on `u_i · a = u_{i+1} · a` in every
     finite Laver table `A_N` for `N ≤ κ₄`, yet separates in some `A_N` with `N > κ₄`.

3. **Sharp `(0, 7)` dichotomy and unconditional mutual exclusion**:
   - Positive bridges: `W 66 ∈ Inv 0 → Care 7 0` (from `GeminiTrackAInvAndI2`) and
     `W 108 ∈ Inv 0 → Care 7 0 ∧ ExactAt 0 7`.
   - Negative bridges: `W 126 ∈ Inv 0 → ¬ Care 7 0 ∧ ¬ ExactAt 0 7 ∧ ¬ Limit.Exact (root H)`,
     and `dyadic 7 ∈ Inv 0 → ¬ Care 7 0 ∧ ¬ ExactAt 0 7 ∧ ¬ Limit.Exact (root H)`.
   - Unconditional mutual exclusion: no positive bridge (`W 66`, `W 108`) and negative bridge
     (`W 126`, `dyadic 7`) can simultaneously lie in `Inv (root H) 0`.

4. **Exhaustion of `RangeU (root H) 3` on `[0, κ₄)`**:
   - Completes the `i = 0, 1, 2, 3` exhaustion series with a conceptual proof that NO
     `f ∈ RangeU (root H) 3` has any non-trivial image in `(3, κ₄)`.
-/

namespace LogicUnity.CrossRepo.GeminiTrackAInvSeparation

open LogicUnity.TrackA LaverFBridge AppDyadicCritical RealizeAbstractTables
open RealizeQiUniversality
open LogicUnity.CrossRepo.JointPinsRoom
open LogicUnity.CrossRepo.JointPinsRoom.Full.Limit
open LogicUnity.CrossRepo.GeminiTrackALimitExact2
open LogicUnity.CrossRepo.GeminiTrackAExactTransfer
open LogicUnity.CrossRepo.GeminiTrackAInvAndI2
open Proofs.III25 AppFiniteCriticalAction RealizeTapePointwise

/-! ## Kernel-checked finite Laver table `A_8` (256) -/

section Tables

open Lean Elab Command in
set_option maxHeartbeats 2000000 in
run_cmd do
  let size := 256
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
  let expr ← branch 0 8
  elabCommand (← `(private def $(mkIdent `cand256) ($arg : ℕ) : Option (Array ℕ) := $expr))

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem ver256 : fPrefixesCheck 256 cand256 = true := by decide +kernel

private theorem cell256 {a b v : ℕ} (ha : 0 < a) (hA : a < 256) (hb : 0 < b) (hB : b ≤ 256)
    (r : fReadTable 256 cand256 a b = some v) : value 256 a b = v := by
  apply fReadTable_sound_given_rows (value_source 256) ha hA.le hb hB _ r
  intro xs e
  exact fPrefix_sound (value_source 256) ver256 ha hA e

end Tables

section Main

variable (H : Leveled)

/-! ### Local helper lemmas -/

private theorem sig_eq_of_eval_table' (N : ℕ) (a : LTerm) (m v : ℕ)
    (hm : m + 1 ≤ N) (hv : evalL N a = v) (hdvd : 2 ^ m ∣ v) (hndvd : ¬ 2 ^ (m + 1) ∣ v) :
    sig H a = m := by
  have lo : m ≤ sig H a := (sig_zero H a m).mp ((eval_dvd a (by omega)).mp (hv ▸ hdvd))
  have hi : ¬ m + 1 ≤ sig H a := fun h =>
    hndvd (hv ▸ (eval_dvd a hm).mpr ((sig_zero H a (m + 1)).mpr h))
  omega

private theorem eval_dot_dyadic' (N : ℕ) (a : LTerm) (k : ℕ) (hk : k ≤ N) :
    evalL N (.dot a (dyadic k)) = value (2 ^ N) (evalL N a) (2 ^ k) := by
  change value (2 ^ N) (evalL N a) (evalL N (dyadic k)) = _
  rw [dyadic_eval, positiveResidue_identity (Nat.two_pow_pos k) (Nat.pow_le_pow_right (by decide) hk)]

private theorem evalL_proj_le' {m n : ℕ} (hmn : m ≤ n) (t : LTerm) :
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

private theorem term_eq_single (a : LTerm) :
    term (initial H) (root H) a =
      RealizeLaverLists.single (canonicalAlgebra H) (Quotient.mk termSetoid a) := by
  rw [← eval_pure (C := ops H) (j := root H) a]
  exact gen_term H a

private theorem initial_term_act' (a : LTerm) (k : ℕ) :
    (initial H).act (term (initial H) (root H) a) k = action H a k := by
  rw [term_eq_single H a]
  rfl

private theorem uWord_app_term (i : ℕ) (a : LTerm) :
    (initial H).app (uWord (initial H) (root H) i) (term (initial H) (root H) a) =
      term (initial H) (root H) (.dot (uL i) a) := by
  rw [← u_eval (initial H) (root H) i]
  rfl

private theorem eval8_uL1 : evalL 8 (uL 1) = 2 := by
  change value 256 1 1 = 2
  exact cell256 (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem eval8_uL2 : evalL 8 (uL 2) = 12 := by
  change value 256 1 (evalL 8 (uL 1)) = 12
  rw [eval8_uL1]
  exact cell256 (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem step_root_mono (i : ℕ) : StrictMono (step (D := initial H) (root H) i) :=
  (initial H).act_strictMono (uWord (initial H) (root H) i)

private theorem uWord_succ_self (i : ℕ) :
    uWord (initial H) (root H) (i + 1) =
      (initial H).app (uWord (initial H) (root H) i) (uWord (initial H) (root H) i) := by
  induction i with
  | zero => rfl
  | succ i ih =>
    calc uWord (initial H) (root H) (i + 2)
        = (initial H).app (root H) (uWord (initial H) (root H) (i + 1)) := rfl
      _ = (initial H).app (root H)
            ((initial H).app (uWord (initial H) (root H) i) (uWord (initial H) (root H) i)) := by
          rw [ih]
      _ = (initial H).app ((initial H).app (root H) (uWord (initial H) (root H) i))
            ((initial H).app (root H) (uWord (initial H) (root H) i)) := (initial H).ld _ _ _
      _ = (initial H).app (uWord (initial H) (root H) (i + 1))
            (uWord (initial H) (root H) (i + 1)) := rfl

private theorem not_care_step (i k : ℕ) :
    ¬ Care (D := initial H) (root H) (step (D := initial H) (root H) i k) i := by
  unfold Care
  push Not
  have h := (initial H).act_app (uWord (initial H) (root H) i) (uWord (initial H) (root H) i) k
  rw [← uWord_succ_self H i] at h
  exact h.symm

private theorem step_root_i_4 {i : ℕ} (hi : i ≤ 3) :
    step (D := initial H) (root H) i 4 = kappa (initial H) (root H) 4 := by
  have hb := base (D := initial H) (root H) i 3
  rw [kappa_root_3 H, skipAt, if_neg (by omega)] at hb
  exact hb

private theorem care_of_exact_between {i n : ℕ} (hi : i ≤ 3)
    (hex : ExactAt (D := initial H) (root H) i n)
    (hlo : step (D := initial H) (root H) i 3 < n)
    (hhi : n < kappa (initial H) (root H) 4) :
    Care (D := initial H) (root H) n i := by
  intro heq
  obtain ⟨m, hm⟩ := hex (fun hc => hc heq)
  by_cases hm3 : m ≤ 3
  · have := (step_root_mono H i).monotone hm3
    omega
  · have h4 : 4 ≤ m := by omega
    have := (step_root_mono H i).monotone h4
    rw [step_root_i_4 H hi] at this
    omega

private theorem care_root_5_0 : Care (D := initial H) (root H) 5 0 := by
  intro heq
  obtain ⟨m, hm⟩ := good_root_5 H 0 (fun hc => hc heq)
  by_cases hm2 : m ≤ 2
  · have := (step_root_mono H 0).monotone hm2
    rw [step_root_0_2 H] at this; omega
  · have := (step_root_mono H 0).monotone (by omega : 3 ≤ m)
    rw [step_root_0_3 H] at this; omega

private theorem care_root_6_0 : Care (D := initial H) (root H) 6 0 := by
  intro heq
  obtain ⟨m, hm⟩ := good_root_6 H 0 (fun hc => hc heq)
  by_cases hm2 : m ≤ 2
  · have := (step_root_mono H 0).monotone hm2
    rw [step_root_0_2 H] at this; omega
  · have := (step_root_mono H 0).monotone (by omega : 3 ≤ m)
    rw [step_root_0_3 H] at this; omega

private theorem care_root_9_0 : Care (D := initial H) (root H) 9 0 :=
  care_of_exact_between H (by decide) (exactAt_root_0_9 H)
    (by rw [step_root_0_3 H]; decide) (lt_of_lt_of_le (by decide) (kappa_root_4_ge_256 H))

private theorem care_root_10_0 : Care (D := initial H) (root H) 10 0 :=
  care_of_exact_between H (by decide) (exactAt_root_0_10 H)
    (by rw [step_root_0_3 H]; decide) (lt_of_lt_of_le (by decide) (kappa_root_4_ge_256 H))

private theorem care_root_12_0 : Care (D := initial H) (root H) 12 0 :=
  care_of_exact_between H (by decide) (exactAt_root_0_12 H)
    (by rw [step_root_0_3 H]; decide) (lt_of_lt_of_le (by decide) (kappa_root_4_ge_256 H))

private theorem care_root_5_1 : Care (D := initial H) (root H) 5 1 := by
  intro heq
  obtain ⟨m, hm⟩ := good_root_5 H 1 (fun hc => hc heq)
  have h12 : step (D := initial H) (root H) 1 2 = 4 := by
    have hb := base (D := initial H) (root H) 1 2
    rw [kappa_root_2 H, skipAt, if_neg (by decide), show (2 : ℕ) + 1 = 3 by decide,
        kappa_root_3 H] at hb
    exact hb
  by_cases hm2 : m ≤ 2
  · have := (step_root_mono H 1).monotone hm2
    rw [h12] at this; omega
  · have := (step_root_mono H 1).monotone (by omega : 3 ≤ m)
    rw [step_root_1_3 H] at this; omega

private theorem care_root_8_1 : Care (D := initial H) (root H) 8 1 :=
  care_of_exact_between H (by decide) (good_root_8 H 1)
    (by rw [step_root_1_3 H]; decide) (lt_of_lt_of_le (by decide) (kappa_root_4_ge_256 H))

private theorem care_root_6_2 : Care (D := initial H) (root H) 6 2 :=
  care_of_exact_between H (by decide) (good_root_6 H 2)
    (by rw [step_root_2_3 H]; decide) (lt_of_lt_of_le (by decide) (kappa_root_4_ge_256 H))

private theorem care_root_8_2 : Care (D := initial H) (root H) 8 2 :=
  care_of_exact_between H (by decide) (good_root_8 H 2)
    (by rw [step_root_2_3 H]; decide) (lt_of_lt_of_le (by decide) (kappa_root_4_ge_256 H))

private theorem care_root_12_2 : Care (D := initial H) (root H) 12 2 :=
  care_of_exact_between H (by decide) (exactAt_root_2_12 H)
    (by rw [step_root_2_3 H]; decide) (lt_of_lt_of_le (by decide) (kappa_root_4_ge_256 H))

private theorem care_root_16_2 : Care (D := initial H) (root H) 16 2 :=
  care_of_exact_between H (by decide) (exactAt_root_2_16 H)
    (by rw [step_root_2_3 H]; decide) (lt_of_lt_of_le (by decide) (kappa_root_4_ge_256 H))

private theorem not_care_root_1_0 : ¬ Care (D := initial H) (root H) 1 0 := by
  rw [← step_root_0_0 H]; exact not_care_step H 0 0

private theorem not_care_root_2_0 : ¬ Care (D := initial H) (root H) 2 0 := by
  rw [← step_root_0_1 H]; exact not_care_step H 0 1

private theorem not_care_root_0_1 : ¬ Care (D := initial H) (root H) 0 1 := by
  have h10 : step (D := initial H) (root H) 1 0 = 0 :=
    fixed (D := initial H) (root H) (by rw [kappa_root_1 H]; decide)
  rw [← h10]; exact not_care_step H 1 0

private theorem not_care_root_2_1 : ¬ Care (D := initial H) (root H) 2 1 := by
  have h11 : step (D := initial H) (root H) 1 1 = 2 := by
    have hb := base (D := initial H) (root H) 1 1
    rw [kappa_root_1 H, skipAt, if_neg (by decide), show (1 : ℕ) + 1 = 2 by decide,
        kappa_root_2 H] at hb
    exact hb
  rw [← h11]; exact not_care_step H 1 1

private theorem not_care_root_1_2 : ¬ Care (D := initial H) (root H) 1 2 := by
  have h21 : step (D := initial H) (root H) 2 1 = 1 :=
    fixed (D := initial H) (root H) (by rw [kappa_root_2 H]; decide)
  rw [← h21]; exact not_care_step H 2 1

/-! ## Section 1: `Inv` vs `Observes`, Separation Above `κ₄`, and General `dyadic`-`Care` Obstruction -/

/-- If `u_i · a` and `u_{i+1} · a` agree in EVERY finite Laver table `A_N`, then
`term H a ∈ Inv (root H) i`. -/
theorem term_mem_inv_of_observes {i : ℕ} {a : LTerm}
    (hobs : ∀ N, evalL N (.dot (uL i) a) = evalL N (.dot (uL (i + 1)) a)) :
    term (initial H) (root H) a ∈ Inv (D := initial H) (root H) i := by
  change (initial H).app (uWord (initial H) (root H) i) (term (initial H) (root H) a) =
      (initial H).app (uWord (initial H) (root H) (i + 1)) (term (initial H) (root H) a)
  rw [uWord_app_term H i a, uWord_app_term H (i + 1) a,
      term_eq_single H (.dot (uL i) a), term_eq_single H (.dot (uL (i + 1)) a)]
  exact congrArg (RealizeLaverLists.single (canonicalAlgebra H)) (Quotient.sound hobs)

/-- **Strict Finite-Table Separation Above `κ₄`**: if `u_i · a` and `u_{i+1} · a` agree in
every finite Laver table `A_N` with `N ≤ κ₄`, yet `term H a ∉ Inv (root H) i`, then there
exists `N > κ₄` where `evalL N (u_i · a) ≠ evalL N (u_{i+1} · a)`. -/
theorem exists_gt_kappa4_evalL_ne_of_not_mem_inv {i : ℕ} {a : LTerm}
    (hagree : ∀ N ≤ kappa (initial H) (root H) 4,
      evalL N (.dot (uL i) a) = evalL N (.dot (uL (i + 1)) a))
    (hnot : term (initial H) (root H) a ∉ Inv (D := initial H) (root H) i) :
    ∃ N, kappa (initial H) (root H) 4 < N ∧
      evalL N (.dot (uL i) a) ≠ evalL N (.dot (uL (i + 1)) a) := by
  have hne : ¬ ∀ N, evalL N (.dot (uL i) a) = evalL N (.dot (uL (i + 1)) a) :=
    fun h => hnot (term_mem_inv_of_observes H h)
  push Not at hne
  obtain ⟨N, hN⟩ := hne
  refine ⟨N, ?_, hN⟩
  by_contra hle
  exact hN (hagree N (Nat.le_of_not_lt hle))

/-- If two `LTerm`s realize the same element of `initial H`, they have the same `sig`. -/
theorem sig_eq_of_term_eq {a b : LTerm}
    (heq : term (initial H) (root H) a = term (initial H) (root H) b) :
    sig H a = sig H b := by
  have hact : ∀ m, action H a m = action H b m := fun m => by
    rw [← initial_term_act' H, ← initial_term_act' H, heq]
  rcases Nat.lt_trichotomy (sig H a) (sig H b) with hlt | heq' | hgt
  · have h1 := action_moves H a
    have h2 := action_fix H b hlt
    rw [hact (sig H a), h2] at h1
    omega
  · exact heq'
  · have h1 := action_moves H b
    have h2 := action_fix H a hgt
    rw [← hact (sig H b), h2] at h1
    omega

/-- **General `dyadic`-`Care` Obstruction**: for ALL `i, k : ℕ`, if `Care (root H) k i` holds,
then `term H (dyadic k) ∉ Inv (root H) i`. -/
theorem not_mem_inv_dyadic_of_care {i k : ℕ} (hc : Care (D := initial H) (root H) k i) :
    term (initial H) (root H) (dyadic k) ∉ Inv (D := initial H) (root H) i := by
  intro hinv
  have heq : (initial H).app (uWord (initial H) (root H) i) (term (initial H) (root H) (dyadic k)) =
      (initial H).app (uWord (initial H) (root H) (i + 1)) (term (initial H) (root H) (dyadic k)) :=
    hinv
  rw [uWord_app_term H i (dyadic k), uWord_app_term H (i + 1) (dyadic k)] at heq
  have hsig := sig_eq_of_term_eq H heq
  have h1 : sig H (.dot (uL i) (dyadic k)) = step (D := initial H) (root H) i k := by
    change action H (uL i) k = (initial H).act (uWord (initial H) (root H) i) k
    rw [← u_eval (initial H) (root H) i, initial_term_act' H]
  have h2 : sig H (.dot (uL (i + 1)) (dyadic k)) = step (D := initial H) (root H) (i + 1) k := by
    change action H (uL (i + 1)) k = (initial H).act (uWord (initial H) (root H) (i + 1)) k
    rw [← u_eval (initial H) (root H) (i + 1), initial_term_act' H]
  rw [h1, h2] at hsig
  exact hc hsig

/-- For `i = 3`, every `dyadic k` in the band `4 ≤ k < κ₄` lies outside `Inv (root H) 3`. -/
theorem dyadic_not_mem_inv_3_of_band {k : ℕ} (hlo : 4 ≤ k)
    (hhi : k < kappa (initial H) (root H) 4) :
    term (initial H) (root H) (dyadic k) ∉ Inv (D := initial H) (root H) 3 := by
  apply not_mem_inv_dyadic_of_care H
  unfold Care
  have h3 : kappa (initial H) (root H) 4 ≤ step (D := initial H) (root H) 3 k := by
    rw [← step_root_i_4 H (by decide : 3 ≤ 3)]
    exact (step_root_mono H 3).monotone hlo
  have h4 : step (D := initial H) (root H) (3 + 1) k = k :=
    fixed (D := initial H) (root H) hhi
  omega

theorem dyadic_5_not_mem_inv_0 :
    term (initial H) (root H) (dyadic 5) ∉ Inv (D := initial H) (root H) 0 :=
  not_mem_inv_dyadic_of_care H (care_root_5_0 H)

theorem dyadic_6_not_mem_inv_0 :
    term (initial H) (root H) (dyadic 6) ∉ Inv (D := initial H) (root H) 0 :=
  not_mem_inv_dyadic_of_care H (care_root_6_0 H)

theorem dyadic_9_not_mem_inv_0 :
    term (initial H) (root H) (dyadic 9) ∉ Inv (D := initial H) (root H) 0 :=
  not_mem_inv_dyadic_of_care H (care_root_9_0 H)

theorem dyadic_10_not_mem_inv_0 :
    term (initial H) (root H) (dyadic 10) ∉ Inv (D := initial H) (root H) 0 :=
  not_mem_inv_dyadic_of_care H (care_root_10_0 H)

theorem dyadic_12_not_mem_inv_0 :
    term (initial H) (root H) (dyadic 12) ∉ Inv (D := initial H) (root H) 0 :=
  not_mem_inv_dyadic_of_care H (care_root_12_0 H)

theorem dyadic_5_not_mem_inv_1 :
    term (initial H) (root H) (dyadic 5) ∉ Inv (D := initial H) (root H) 1 :=
  not_mem_inv_dyadic_of_care H (care_root_5_1 H)

theorem dyadic_7_not_mem_inv_1 :
    term (initial H) (root H) (dyadic 7) ∉ Inv (D := initial H) (root H) 1 :=
  not_mem_inv_dyadic_of_care H (care_root_7_1 H)

theorem dyadic_8_not_mem_inv_1 :
    term (initial H) (root H) (dyadic 8) ∉ Inv (D := initial H) (root H) 1 :=
  not_mem_inv_dyadic_of_care H (care_root_8_1 H)

theorem dyadic_6_not_mem_inv_2 :
    term (initial H) (root H) (dyadic 6) ∉ Inv (D := initial H) (root H) 2 :=
  not_mem_inv_dyadic_of_care H (care_root_6_2 H)

theorem dyadic_7_not_mem_inv_2 :
    term (initial H) (root H) (dyadic 7) ∉ Inv (D := initial H) (root H) 2 :=
  not_mem_inv_dyadic_of_care H (care_root_7_2 H)

theorem dyadic_8_not_mem_inv_2 :
    term (initial H) (root H) (dyadic 8) ∉ Inv (D := initial H) (root H) 2 :=
  not_mem_inv_dyadic_of_care H (care_root_8_2 H)

theorem dyadic_12_not_mem_inv_2 :
    term (initial H) (root H) (dyadic 12) ∉ Inv (D := initial H) (root H) 2 :=
  not_mem_inv_dyadic_of_care H (care_root_12_2 H)

theorem dyadic_16_not_mem_inv_2 :
    term (initial H) (root H) (dyadic 16) ∉ Inv (D := initial H) (root H) 2 :=
  not_mem_inv_dyadic_of_care H (care_root_16_2 H)

/-! ## Section 2: Refutation of the Converse of Finite-Table Period-16 Collapse (`i = 0, 1, 2`) -/

private theorem action_eq_of_eval8 {a : LTerm} {r m k v : ℕ}
    (ha : evalL 8 a = r) (hm : m ≤ 8) (hk : k + 1 ≤ 8)
    (hval : value 256 r (2 ^ m) = v) (hdvd : 2 ^ k ∣ v) (hndvd : ¬ 2 ^ (k + 1) ∣ v) :
    action H a m = k :=
  sig_eq_of_eval_table' H 8 (.dot a (dyadic m)) k v hk
    (by rw [eval_dot_dyadic' 8 a m hm, ha]; exact hval) hdvd hndvd

private theorem not_mem_inv_of_care_mismatch {i m k : ℕ} {a : LTerm}
    (hact : action H a m = k) (hnc : ¬ Care (D := initial H) (root H) m i)
    (hc : Care (D := initial H) (root H) k i) :
    term (initial H) (root H) a ∉ Inv (D := initial H) (root H) i := by
  intro hinv
  have hiff := care_of_mem_inv (root H) hinv m
  rw [initial_term_act' H, hact] at hiff
  exact hnc (hiff.mp hc)

private theorem eval8_dyadic4 : evalL 8 (dyadic 4) = 16 := by
  rw [dyadic_eval, positiveResidue_identity (by decide) (by decide)]
  decide

private theorem eval4_dyadic4 : evalL 4 (dyadic 4) = 16 := by
  rw [dyadic_eval, positiveResidue_identity (by decide) (by decide)]
  decide

private theorem eval4_W {r : ℕ} (hr : 0 < r) (hr256 : r ≤ 256) :
    evalL 4 (RoadStem256.W r) = PositiveResidue 16 r := by
  have hp := evalL_proj_le' (m := 4) (n := 8) (by decide) (RoadStem256.W r)
  rw [numeral_at hr hr256] at hp
  exact hp.symm

/-- **`dyadic 4` (`W 16`) is NOT in `Inv (root H) 0`**, even though `¬ Care 4 0` and
`evalL N (u_0 · dyadic 4) = evalL N (u_1 · dyadic 4)` for all `N ≤ κ₄`. -/
theorem dyadic_4_not_mem_inv_0 :
    term (initial H) (root H) (dyadic 4) ∉ Inv (D := initial H) (root H) 0 := by
  intro hinv
  have hu1 : term (initial H) (root H) (uL 1) ∈ Inv (D := initial H) (root H) 0 := by
    rw [u_eval (initial H) (root H) 1]
    exact uWord_mem_inv (root H) (by decide : 0 < 1)
  have happ : term (initial H) (root H) (.dot (dyadic 4) (uL 1)) ∈ Inv (D := initial H) (root H) 0 :=
    app_mem_inv (root H) hinv hu1
  have hev : evalL 8 (.dot (dyadic 4) (uL 1)) = 18 := by
    change value 256 (evalL 8 (dyadic 4)) (evalL 8 (uL 1)) = 18
    rw [eval8_dyadic4, eval8_uL1]
    exact cell256 (by decide) (by decide) (by decide) (by decide) (by decide)
  have hact : action H (.dot (dyadic 4) (uL 1)) 2 = 5 :=
    action_eq_of_eval8 H (v := 224) hev (by decide) (by decide)
      (cell256 (by decide) (by decide) (by decide) (by decide) (by decide))
      (by decide) (by decide)
  exact not_mem_inv_of_care_mismatch H hact (not_care_root_2_0 H) (care_root_5_0 H) happ

/-- **`dyadic 4` (`W 16`) is NOT in `Inv (root H) 1`**, even though `¬ Care 4 1` and
`evalL N (u_1 · dyadic 4) = evalL N (u_2 · dyadic 4)` for all `N ≤ κ₄`. -/
theorem dyadic_4_not_mem_inv_1 :
    term (initial H) (root H) (dyadic 4) ∉ Inv (D := initial H) (root H) 1 := by
  intro hinv
  have hb : term (initial H) (root H) (.dot (uL 1) .gen) ∈ Inv (D := initial H) (root H) 1 := by
    rw [← uWord_app_term H 1 .gen]
    exact uWord_app_mem_inv (root H) 1 (term (initial H) (root H) .gen)
  have happ : term (initial H) (root H) (.dot (dyadic 4) (.dot (uL 1) .gen)) ∈
      Inv (D := initial H) (root H) 1 :=
    app_mem_inv (root H) hinv hb
  have hev1 : evalL 8 (.dot (uL 1) .gen) = 3 := by
    change value 256 (evalL 8 (uL 1)) 1 = 3
    rw [eval8_uL1]
    exact cell256 (by decide) (by decide) (by decide) (by decide) (by decide)
  have hev : evalL 8 (.dot (dyadic 4) (.dot (uL 1) .gen)) = 19 := by
    change value 256 (evalL 8 (dyadic 4)) (evalL 8 (.dot (uL 1) .gen)) = 19
    rw [eval8_dyadic4, hev1]
    exact cell256 (by decide) (by decide) (by decide) (by decide) (by decide)
  have hact : action H (.dot (dyadic 4) (.dot (uL 1) .gen)) 2 = 5 :=
    action_eq_of_eval8 H (v := 32) hev (by decide) (by decide)
      (cell256 (by decide) (by decide) (by decide) (by decide) (by decide))
      (by decide) (by decide)
  exact not_mem_inv_of_care_mismatch H hact (not_care_root_2_1 H) (care_root_5_1 H) happ

/-- **`dyadic 4` (`W 16`) is NOT in `Inv (root H) 2`**, even though `¬ Care 4 2` and
`evalL N (u_2 · dyadic 4) = evalL N (u_3 · dyadic 4)` for all `N ≤ κ₄`. -/
theorem dyadic_4_not_mem_inv_2 :
    term (initial H) (root H) (dyadic 4) ∉ Inv (D := initial H) (root H) 2 := by
  intro hinv
  have hb : term (initial H) (root H) (.dot (uL 2) (RoadStem256.W 3)) ∈
      Inv (D := initial H) (root H) 2 := by
    rw [← uWord_app_term H 2 (RoadStem256.W 3)]
    exact uWord_app_mem_inv (root H) 2 (term (initial H) (root H) (RoadStem256.W 3))
  have happ : term (initial H) (root H) (.dot (dyadic 4) (.dot (uL 2) (RoadStem256.W 3))) ∈
      Inv (D := initial H) (root H) 2 :=
    app_mem_inv (root H) hinv hb
  have hev1 : evalL 8 (.dot (uL 2) (RoadStem256.W 3)) = 15 := by
    change value 256 (evalL 8 (uL 2)) (evalL 8 (RoadStem256.W 3)) = 15
    rw [eval8_uL2, numeral_at (by decide) (by decide)]
    exact cell256 (by decide) (by decide) (by decide) (by decide) (by decide)
  have hev : evalL 8 (.dot (dyadic 4) (.dot (uL 2) (RoadStem256.W 3))) = 31 := by
    change value 256 (evalL 8 (dyadic 4)) (evalL 8 (.dot (uL 2) (RoadStem256.W 3))) = 31
    rw [eval8_dyadic4, hev1]
    exact cell256 (by decide) (by decide) (by decide) (by decide) (by decide)
  have hact : action H (.dot (dyadic 4) (.dot (uL 2) (RoadStem256.W 3))) 1 = 6 :=
    action_eq_of_eval8 H (v := 192) hev (by decide) (by decide)
      (cell256 (by decide) (by decide) (by decide) (by decide) (by decide))
      (by decide) (by decide)
  exact not_mem_inv_of_care_mismatch H hact (not_care_root_1_2 H) (care_root_6_2 H) happ

/-- **`dyadic 4` separates `u_i` from `u_{i+1}` strictly above `κ₄` for ALL `i ∈ {0, 1, 2}`**:
it agrees in every finite Laver table `A_N` with `N ≤ κ₄`, yet disagrees in some `A_N` with `N > κ₄`. -/
theorem dyadic_4_separates_above_kappa4 {i : ℕ} (hi : i ≤ 2) :
    (∀ N ≤ kappa (initial H) (root H) 4,
      evalL N (.dot (uL i) (dyadic 4)) = evalL N (.dot (uL (i + 1)) (dyadic 4))) ∧
    (∃ N, kappa (initial H) (root H) 4 < N ∧
      evalL N (.dot (uL i) (dyadic 4)) ≠ evalL N (.dot (uL (i + 1)) (dyadic 4))) := by
  interval_cases i
  · have hagree := evalN_u0_eq_u1_of_mod16 H (Or.inr (Or.inr (Or.inr eval4_dyadic4)))
    exact ⟨hagree, exists_gt_kappa4_evalL_ne_of_not_mem_inv H hagree (dyadic_4_not_mem_inv_0 H)⟩
  · have hagree := evalN_u1_eq_u2_of_mod16 H (Or.inr (Or.inr (Or.inr eval4_dyadic4)))
    exact ⟨hagree, exists_gt_kappa4_evalL_ne_of_not_mem_inv H hagree (dyadic_4_not_mem_inv_1 H)⟩
  · have hagree := evalN_u2_eq_u3_of_mod16 H (Or.inr (Or.inr (Or.inr eval4_dyadic4)))
    exact ⟨hagree, exists_gt_kappa4_evalL_ne_of_not_mem_inv H hagree (dyadic_4_not_mem_inv_2 H)⟩

/-! ### Explicit non-dyadic `W r` counterexamples in EVERY non-zero residue class of `RangeU_4(i)` -/

theorem W18_not_mem_inv_0 :
    term (initial H) (root H) (RoadStem256.W 18) ∉ Inv (D := initial H) (root H) 0 :=
  not_mem_inv_of_care_mismatch H
    (action_eq_of_eval8 H (v := 224) (numeral_at (by decide) (by decide)) (by decide) (by decide)
      (cell256 (by decide) (by decide) (by decide) (by decide) (by decide)) (by decide) (by decide))
    (not_care_root_2_0 H) (care_root_5_0 H)

theorem W28_not_mem_inv_0 :
    term (initial H) (root H) (RoadStem256.W 28) ∉ Inv (D := initial H) (root H) 0 :=
  not_mem_inv_of_care_mismatch H
    (action_eq_of_eval8 H (v := 32) (numeral_at (by decide) (by decide)) (by decide) (by decide)
      (cell256 (by decide) (by decide) (by decide) (by decide) (by decide)) (by decide) (by decide))
    (not_care_root_2_0 H) (care_root_5_0 H)

theorem W30_not_mem_inv_0 :
    term (initial H) (root H) (RoadStem256.W 30) ∉ Inv (D := initial H) (root H) 0 :=
  not_mem_inv_of_care_mismatch H
    (action_eq_of_eval8 H (v := 224) (numeral_at (by decide) (by decide)) (by decide) (by decide)
      (cell256 (by decide) (by decide) (by decide) (by decide) (by decide)) (by decide) (by decide))
    (not_care_root_1_0 H) (care_root_5_0 H)

theorem W19_not_mem_inv_1 :
    term (initial H) (root H) (RoadStem256.W 19) ∉ Inv (D := initial H) (root H) 1 :=
  not_mem_inv_of_care_mismatch H
    (action_eq_of_eval8 H (v := 32) (numeral_at (by decide) (by decide)) (by decide) (by decide)
      (cell256 (by decide) (by decide) (by decide) (by decide) (by decide)) (by decide) (by decide))
    (not_care_root_2_1 H) (care_root_5_1 H)

theorem W28_not_mem_inv_1 :
    term (initial H) (root H) (RoadStem256.W 28) ∉ Inv (D := initial H) (root H) 1 :=
  not_mem_inv_of_care_mismatch H
    (action_eq_of_eval8 H (v := 32) (numeral_at (by decide) (by decide)) (by decide) (by decide)
      (cell256 (by decide) (by decide) (by decide) (by decide) (by decide)) (by decide) (by decide))
    (not_care_root_2_1 H) (care_root_5_1 H)

theorem W31_not_mem_inv_1 :
    term (initial H) (root H) (RoadStem256.W 31) ∉ Inv (D := initial H) (root H) 1 :=
  not_mem_inv_of_care_mismatch H
    (action_eq_of_eval8 H (m := 0) (v := 32) (numeral_at (by decide) (by decide)) (by decide) (by decide)
      (cell256 (by decide) (by decide) (by decide) (by decide) (by decide)) (by decide) (by decide))
    (not_care_root_0_1 H) (care_root_5_1 H)

theorem W61_not_mem_inv_2 :
    term (initial H) (root H) (RoadStem256.W 61) ∉ Inv (D := initial H) (root H) 2 :=
  not_mem_inv_of_care_mismatch H
    (action_eq_of_eval8 H (v := 192) (numeral_at (by decide) (by decide)) (by decide) (by decide)
      (cell256 (by decide) (by decide) (by decide) (by decide) (by decide)) (by decide) (by decide))
    (not_care_root_1_2 H) (care_root_6_2 H)

theorem W62_not_mem_inv_2 :
    term (initial H) (root H) (RoadStem256.W 62) ∉ Inv (D := initial H) (root H) 2 :=
  not_mem_inv_of_care_mismatch H
    (action_eq_of_eval8 H (v := 192) (numeral_at (by decide) (by decide)) (by decide) (by decide)
      (cell256 (by decide) (by decide) (by decide) (by decide) (by decide)) (by decide) (by decide))
    (not_care_root_1_2 H) (care_root_6_2 H)

theorem W31_not_mem_inv_2 :
    term (initial H) (root H) (RoadStem256.W 31) ∉ Inv (D := initial H) (root H) 2 :=
  not_mem_inv_of_care_mismatch H
    (action_eq_of_eval8 H (v := 192) (numeral_at (by decide) (by decide)) (by decide) (by decide)
      (cell256 (by decide) (by decide) (by decide) (by decide) (by decide)) (by decide) (by decide))
    (not_care_root_1_2 H) (care_root_6_2 H)

/-- Explicit non-dyadic separation above `κ₄` for `i = 0` (`W 18`, `evalL 4 = 2`). -/
theorem W18_separates_above_kappa4 :
    (∀ N ≤ kappa (initial H) (root H) 4,
      evalL N (.dot (uL 0) (RoadStem256.W 18)) = evalL N (.dot (uL 1) (RoadStem256.W 18))) ∧
    (∃ N, kappa (initial H) (root H) 4 < N ∧
      evalL N (.dot (uL 0) (RoadStem256.W 18)) ≠ evalL N (.dot (uL 1) (RoadStem256.W 18))) := by
  have h4 : evalL 4 (RoadStem256.W 18) = 2 := by
    rw [eval4_W (by decide) (by decide)]; decide
  have hagree := evalN_u0_eq_u1_of_mod16 H (Or.inl h4)
  exact ⟨hagree, exists_gt_kappa4_evalL_ne_of_not_mem_inv H hagree (W18_not_mem_inv_0 H)⟩

/-- Explicit non-dyadic separation above `κ₄` for `i = 1` (`W 19`, `evalL 4 = 3`). -/
theorem W19_separates_above_kappa4 :
    (∀ N ≤ kappa (initial H) (root H) 4,
      evalL N (.dot (uL 1) (RoadStem256.W 19)) = evalL N (.dot (uL 2) (RoadStem256.W 19))) ∧
    (∃ N, kappa (initial H) (root H) 4 < N ∧
      evalL N (.dot (uL 1) (RoadStem256.W 19)) ≠ evalL N (.dot (uL 2) (RoadStem256.W 19))) := by
  have h4 : evalL 4 (RoadStem256.W 19) = 3 := by
    rw [eval4_W (by decide) (by decide)]; decide
  have hagree := evalN_u1_eq_u2_of_mod16 H (Or.inl h4)
  exact ⟨hagree, exists_gt_kappa4_evalL_ne_of_not_mem_inv H hagree (W19_not_mem_inv_1 H)⟩

/-- Explicit non-dyadic separation above `κ₄` for `i = 2` (`W 31`, `evalL 4 = 15`). -/
theorem W31_separates_above_kappa4 :
    (∀ N ≤ kappa (initial H) (root H) 4,
      evalL N (.dot (uL 2) (RoadStem256.W 31)) = evalL N (.dot (uL 3) (RoadStem256.W 31))) ∧
    (∃ N, kappa (initial H) (root H) 4 < N ∧
      evalL N (.dot (uL 2) (RoadStem256.W 31)) ≠ evalL N (.dot (uL 3) (RoadStem256.W 31))) := by
  have h4 : evalL 4 (RoadStem256.W 31) = 15 := by
    rw [eval4_W (by decide) (by decide)]; decide
  have hagree := evalN_u2_eq_u3_of_mod16 H (Or.inr (Or.inr (Or.inl h4)))
  exact ⟨hagree, exists_gt_kappa4_evalL_ne_of_not_mem_inv H hagree (W31_not_mem_inv_2 H)⟩

/-! ## Section 3: Sharp `(0, 7)` Dichotomy and Unconditional Mutual Exclusion -/

private theorem seven_not_mem_range_step0 :
    ∀ m, step (D := initial H) (root H) 0 m ≠ 7 := by
  intro m hm
  by_cases hm2 : m ≤ 2
  · have := (step_root_mono H 0).monotone hm2
    rw [step_root_0_2 H] at this; omega
  · have := (step_root_mono H 0).monotone (by omega : 3 ≤ m)
    rw [step_root_0_3 H] at this; omega

/-- Positive bridge #2 to `(0, 7)`: `action H (W 108) 3 = 7`. -/
theorem action_W108_3 : action H (RoadStem256.W 108) 3 = 7 :=
  action_eq_of_eval8 H (v := 128) (numeral_at (by decide) (by decide)) (by decide) (by decide)
    (cell256 (by decide) (by decide) (by decide) (by decide) (by decide)) (by decide) (by decide)

theorem care_7_0_of_W108_mem_inv
    (hinv : term (initial H) (root H) (RoadStem256.W 108) ∈ Inv (D := initial H) (root H) 0) :
    Care (D := initial H) (root H) 7 0 := by
  have hact : (initial H).act (term (initial H) (root H) (RoadStem256.W 108)) 3 = 7 := by
    rw [initial_term_act' H]; exact action_W108_3 H
  rw [← hact]
  exact (care_of_mem_inv (root H) hinv 3).mpr (care_root_3_0 H)

theorem exactAt_0_7_of_W108_mem_inv
    (hinv : term (initial H) (root H) (RoadStem256.W 108) ∈ Inv (D := initial H) (root H) 0) :
    ExactAt (D := initial H) (root H) 0 7 :=
  fun hnc => absurd (care_7_0_of_W108_mem_inv H hinv) hnc

/-- Negative bridge #1 on `(0, 7)`: `action H (W 126) 1 = 7`, and `¬ Care 1 0`.
Thus `W 126 ∈ Inv (root H) 0` would REFUTE `Care 7 0`, `ExactAt 0 7`, and `Limit.Exact (root H)`. -/
theorem action_W126_1 : action H (RoadStem256.W 126) 1 = 7 :=
  action_eq_of_eval8 H (v := 128) (numeral_at (by decide) (by decide)) (by decide) (by decide)
    (cell256 (by decide) (by decide) (by decide) (by decide) (by decide)) (by decide) (by decide)

theorem not_care_7_0_of_W126_mem_inv
    (hinv : term (initial H) (root H) (RoadStem256.W 126) ∈ Inv (D := initial H) (root H) 0) :
    ¬ Care (D := initial H) (root H) 7 0 := by
  have hact : (initial H).act (term (initial H) (root H) (RoadStem256.W 126)) 1 = 7 := by
    rw [initial_term_act' H]; exact action_W126_1 H
  rw [← hact]
  intro hc
  exact not_care_root_1_0 H ((care_of_mem_inv (root H) hinv 1).mp hc)

theorem not_exactAt_0_7_of_W126_mem_inv
    (hinv : term (initial H) (root H) (RoadStem256.W 126) ∈ Inv (D := initial H) (root H) 0) :
    ¬ ExactAt (D := initial H) (root H) 0 7 := by
  intro hex
  obtain ⟨m, hm⟩ := hex (not_care_7_0_of_W126_mem_inv H hinv)
  exact seven_not_mem_range_step0 H m hm

theorem not_exact_of_W126_mem_inv
    (hinv : term (initial H) (root H) (RoadStem256.W 126) ∈ Inv (D := initial H) (root H) 0) :
    ¬ Exact (D := initial H) (root H) :=
  fun hex => not_exactAt_0_7_of_W126_mem_inv H hinv (fun hnc => hex 0 7 hnc)

/-- Negative bridge #2 on `(0, 7)`: `dyadic 7 ∈ Inv (root H) 0` would also REFUTE
`Care 7 0`, `ExactAt 0 7`, and `Limit.Exact (root H)`. -/
theorem not_care_7_0_of_dyadic7_mem_inv
    (hinv : term (initial H) (root H) (dyadic 7) ∈ Inv (D := initial H) (root H) 0) :
    ¬ Care (D := initial H) (root H) 7 0 :=
  fun hc => not_mem_inv_dyadic_of_care H hc hinv

theorem not_exactAt_0_7_of_dyadic7_mem_inv
    (hinv : term (initial H) (root H) (dyadic 7) ∈ Inv (D := initial H) (root H) 0) :
    ¬ ExactAt (D := initial H) (root H) 0 7 := by
  intro hex
  obtain ⟨m, hm⟩ := hex (not_care_7_0_of_dyadic7_mem_inv H hinv)
  exact seven_not_mem_range_step0 H m hm

theorem not_exact_of_dyadic7_mem_inv
    (hinv : term (initial H) (root H) (dyadic 7) ∈ Inv (D := initial H) (root H) 0) :
    ¬ Exact (D := initial H) (root H) :=
  fun hex => not_exactAt_0_7_of_dyadic7_mem_inv H hinv (fun hnc => hex 0 7 hnc)

/-- **Unconditional Mutual Exclusion**: `W 66` and `W 126` cannot both lie in `Inv (root H) 0`,
even though both satisfy `evalL N (u_0 · a) = evalL N (u_1 · a)` for all `N ≤ κ₄`. -/
theorem not_both_W66_W126_mem_inv_0 :
    ¬ (term (initial H) (root H) (RoadStem256.W 66) ∈ Inv (D := initial H) (root H) 0 ∧
       term (initial H) (root H) (RoadStem256.W 126) ∈ Inv (D := initial H) (root H) 0) :=
  fun ⟨h66, h126⟩ => not_care_7_0_of_W126_mem_inv H h126 (care_7_0_of_W66_mem_inv H h66)

theorem not_both_W66_dyadic7_mem_inv_0 :
    ¬ (term (initial H) (root H) (RoadStem256.W 66) ∈ Inv (D := initial H) (root H) 0 ∧
       term (initial H) (root H) (dyadic 7) ∈ Inv (D := initial H) (root H) 0) :=
  fun ⟨h66, hd7⟩ => not_care_7_0_of_dyadic7_mem_inv H hd7 (care_7_0_of_W66_mem_inv H h66)

theorem not_both_W108_W126_mem_inv_0 :
    ¬ (term (initial H) (root H) (RoadStem256.W 108) ∈ Inv (D := initial H) (root H) 0 ∧
       term (initial H) (root H) (RoadStem256.W 126) ∈ Inv (D := initial H) (root H) 0) :=
  fun ⟨h108, h126⟩ => not_care_7_0_of_W126_mem_inv H h126 (care_7_0_of_W108_mem_inv H h108)

theorem not_both_W108_dyadic7_mem_inv_0 :
    ¬ (term (initial H) (root H) (RoadStem256.W 108) ∈ Inv (D := initial H) (root H) 0 ∧
       term (initial H) (root H) (dyadic 7) ∈ Inv (D := initial H) (root H) 0) :=
  fun ⟨h108, hd7⟩ => not_care_7_0_of_dyadic7_mem_inv H hd7 (care_7_0_of_W108_mem_inv H h108)

/-! ## Section 4: Exhaustion of `RangeU (root H) 3` on `[0, κ₄)` -/

private theorem single_u3_boundedBelow_3 (a : LTerm) :
    BoundedBelow (initial H) 3 (kappa (initial H) (root H) 4)
      (term (initial H) (root H) (.dot (uL 3) a)) := by
  intro m hlt hne
  have hu3_fix : ∀ k < 4, step (D := initial H) (root H) 3 k = k := fun k hk =>
    fixed (D := initial H) (root H) (by rw [kappa_root_3 H]; exact hk)
  have hact_eq : ∀ k < 4,
      (initial H).act (term (initial H) (root H) (.dot (uL 3) a)) k =
      step (D := initial H) (root H) 3 ((initial H).act (term (initial H) (root H) a) k) := by
    intro k hk
    have happ := (initial H).act_app (uWord (initial H) (root H) 3) (term (initial H) (root H) a) k
    rw [uWord_app_term H 3 a] at happ
    change (initial H).act (term (initial H) (root H) (.dot (uL 3) a))
        (step (D := initial H) (root H) 3 k) =
      step (D := initial H) (root H) 3 ((initial H).act (term (initial H) (root H) a) k) at happ
    rwa [hu3_fix k hk] at happ
  by_cases ha3 : (initial H).act (term (initial H) (root H) a) 3 < 4
  · have hsig_a : 4 ≤ sig H a := by
      by_contra hlt4
      have hlt4' : sig H a < 4 := by omega
      have hmv := action_moves H a
      rw [initial_term_act' H] at ha3
      have hdiff : ∀ d, sig H a + d < action H a (sig H a + d) := by
        intro d
        induction d with
        | zero => simpa using hmv
        | succ d ih =>
          have hst := ((initial H).act_strictMono (term (initial H) (root H) a))
            (Nat.lt_succ_self (sig H a + d))
          rw [initial_term_act' H, initial_term_act' H] at hst
          rw [Nat.add_succ]
          omega
      have h3 := hdiff (3 - sig H a)
      rw [show sig H a + (3 - sig H a) = 3 by omega] at h3
      omega
    have hsig_u3a : kappa (initial H) (root H) 4 ≤ sig H (.dot (uL 3) a) := by
      rw [sig_app H (uL 3) a]
      have hstep : action H (uL 3) (sig H a) = step (D := initial H) (root H) 3 (sig H a) := by
        change action H (uL 3) (sig H a) = (initial H).act (uWord (initial H) (root H) 3) (sig H a)
        rw [← u_eval (initial H) (root H) 3, initial_term_act' H]
      rw [hstep, ← step_root_i_4 H (by decide : 3 ≤ 3)]
      exact (step_root_mono H 3).monotone hsig_a
    have hmK : m < kappa (initial H) (root H) 4 :=
      lt_of_le_of_lt (((initial H).act_strictMono _).id_le m) hlt
    have hfix : (initial H).act (term (initial H) (root H) (.dot (uL 3) a)) m = m := by
      rw [initial_term_act' H]
      exact action_fix H (.dot (uL 3) a) (by omega)
    exact absurd hfix hne
  · have hge4 : 4 ≤ (initial H).act (term (initial H) (root H) a) 3 := by omega
    have h3ge : kappa (initial H) (root H) 4 ≤
        (initial H).act (term (initial H) (root H) (.dot (uL 3) a)) 3 := by
      rw [hact_eq 3 (by decide), ← step_root_i_4 H (by decide : 3 ≤ 3)]
      exact (step_root_mono H 3).monotone hge4
    have hm3 : m < 3 := by
      by_contra hge3
      have := ((initial H).act_strictMono (term (initial H) (root H) (.dot (uL 3) a))).monotone
        (by omega : 3 ≤ m)
      omega
    rw [hact_eq m (by omega)] at hlt ⊢
    by_cases ham4 : (initial H).act (term (initial H) (root H) a) m < 4
    · rw [hu3_fix _ ham4]; omega
    · have := (step_root_mono H 3).monotone (by omega : 4 ≤ (initial H).act (term (initial H) (root H) a) m)
      rw [step_root_i_4 H (by decide : 3 ≤ 3)] at this
      omega

private theorem initial_app_comp' (x a b : (initial H).A) :
    (initial H).app x ((ops H).comp a b) =
      (ops H).comp ((initial H).app x a) ((initial H).app x b) :=
  (RealizeLaverLists.laver (canonicalAlgebra H)).right x a b

/-- **Exact Exhaustion Barrier for `i = 3`**: every `f ∈ RangeU (root H) 3` (including arbitrary
finite compositions in the Laver envelope `initial H`) has NO non-trivial image in `(3, κ₄)`. -/
theorem rangeU_3_boundedBelow_3 {f : (initial H).A}
    (hf : f ∈ GeminiTrackAExactTransfer.RangeU (root H) 3) :
    BoundedBelow (initial H) 3 (kappa (initial H) (root H) 4) f := by
  rcases hf with ⟨c, rfl⟩
  induction c using RealizeLaverLists.induction with
  | base x =>
    change Canonical at x
    exact Quotient.inductionOn x fun a => by
      rw [← term_eq_single H a, uWord_app_term H 3 a]
      exact single_u3_boundedBelow_3 H a
  | step a b ha hb =>
    change BoundedBelow (initial H) 3 (kappa (initial H) (root H) 4)
      ((initial H).app (uWord (initial H) (root H) 3) ((ops H).comp a b))
    rw [initial_app_comp' H]
    exact boundedBelow_comp (fun m => (ops H).act_comp _ _ m) ha hb

/-- Corollary: no `n` with `4 ≤ n < κ₄` is a non-trivial image of any `f ∈ RangeU (root H) 3`. -/
theorem no_rangeU_3_transfer_above_3 {f : (initial H).A}
    (hf : f ∈ GeminiTrackAExactTransfer.RangeU (root H) 3)
    {m n : ℕ} (hact : (initial H).act f m = n) (hmn : m < n)
    (hn : n < kappa (initial H) (root H) 4) : n ≤ 3 := by
  have hb := rangeU_3_boundedBelow_3 H hf m (hact.symm ▸ hn) (by omega)
  rwa [hact] at hb

end Main

end LogicUnity.CrossRepo.GeminiTrackAInvSeparation

#print axioms LogicUnity.CrossRepo.GeminiTrackAInvSeparation.term_mem_inv_of_observes
#print axioms LogicUnity.CrossRepo.GeminiTrackAInvSeparation.exists_gt_kappa4_evalL_ne_of_not_mem_inv
#print axioms LogicUnity.CrossRepo.GeminiTrackAInvSeparation.sig_eq_of_term_eq
#print axioms LogicUnity.CrossRepo.GeminiTrackAInvSeparation.not_mem_inv_dyadic_of_care
#print axioms LogicUnity.CrossRepo.GeminiTrackAInvSeparation.dyadic_not_mem_inv_3_of_band
#print axioms LogicUnity.CrossRepo.GeminiTrackAInvSeparation.dyadic_4_not_mem_inv_0
#print axioms LogicUnity.CrossRepo.GeminiTrackAInvSeparation.dyadic_4_not_mem_inv_1
#print axioms LogicUnity.CrossRepo.GeminiTrackAInvSeparation.dyadic_4_not_mem_inv_2
#print axioms LogicUnity.CrossRepo.GeminiTrackAInvSeparation.dyadic_4_separates_above_kappa4
#print axioms LogicUnity.CrossRepo.GeminiTrackAInvSeparation.W18_not_mem_inv_0
#print axioms LogicUnity.CrossRepo.GeminiTrackAInvSeparation.W28_not_mem_inv_0
#print axioms LogicUnity.CrossRepo.GeminiTrackAInvSeparation.W30_not_mem_inv_0
#print axioms LogicUnity.CrossRepo.GeminiTrackAInvSeparation.W19_not_mem_inv_1
#print axioms LogicUnity.CrossRepo.GeminiTrackAInvSeparation.W28_not_mem_inv_1
#print axioms LogicUnity.CrossRepo.GeminiTrackAInvSeparation.W31_not_mem_inv_1
#print axioms LogicUnity.CrossRepo.GeminiTrackAInvSeparation.W61_not_mem_inv_2
#print axioms LogicUnity.CrossRepo.GeminiTrackAInvSeparation.W62_not_mem_inv_2
#print axioms LogicUnity.CrossRepo.GeminiTrackAInvSeparation.W31_not_mem_inv_2
#print axioms LogicUnity.CrossRepo.GeminiTrackAInvSeparation.W18_separates_above_kappa4
#print axioms LogicUnity.CrossRepo.GeminiTrackAInvSeparation.W19_separates_above_kappa4
#print axioms LogicUnity.CrossRepo.GeminiTrackAInvSeparation.W31_separates_above_kappa4
#print axioms LogicUnity.CrossRepo.GeminiTrackAInvSeparation.care_7_0_of_W108_mem_inv
#print axioms LogicUnity.CrossRepo.GeminiTrackAInvSeparation.exactAt_0_7_of_W108_mem_inv
#print axioms LogicUnity.CrossRepo.GeminiTrackAInvSeparation.not_care_7_0_of_W126_mem_inv
#print axioms LogicUnity.CrossRepo.GeminiTrackAInvSeparation.not_exactAt_0_7_of_W126_mem_inv
#print axioms LogicUnity.CrossRepo.GeminiTrackAInvSeparation.not_exact_of_W126_mem_inv
#print axioms LogicUnity.CrossRepo.GeminiTrackAInvSeparation.not_care_7_0_of_dyadic7_mem_inv
#print axioms LogicUnity.CrossRepo.GeminiTrackAInvSeparation.not_exactAt_0_7_of_dyadic7_mem_inv
#print axioms LogicUnity.CrossRepo.GeminiTrackAInvSeparation.not_exact_of_dyadic7_mem_inv
#print axioms LogicUnity.CrossRepo.GeminiTrackAInvSeparation.not_both_W66_W126_mem_inv_0
#print axioms LogicUnity.CrossRepo.GeminiTrackAInvSeparation.not_both_W66_dyadic7_mem_inv_0
#print axioms LogicUnity.CrossRepo.GeminiTrackAInvSeparation.not_both_W108_W126_mem_inv_0
#print axioms LogicUnity.CrossRepo.GeminiTrackAInvSeparation.not_both_W108_dyadic7_mem_inv_0
#print axioms LogicUnity.CrossRepo.GeminiTrackAInvSeparation.rangeU_3_boundedBelow_3
#print axioms LogicUnity.CrossRepo.GeminiTrackAInvSeparation.no_rangeU_3_transfer_above_3
