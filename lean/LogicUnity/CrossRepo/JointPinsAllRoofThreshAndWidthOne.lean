import LogicUnity.CrossRepo.JointPinsCovByTopSourceInvariance
import LogicUnity.CrossRepo.JointPinsCovByLoweringAndInterval
import LogicUnity.CrossRepo.JointPinsThresholdCeilingTransfer
import LogicUnity.CrossRepo.JointPinsEps0MulOmega
import R1Calculator.Correctness

/-!
# JOINTPINS (`E` side): Exact All-Roof `w1Thresh` Successor/Finite-Gap Calculus,
# Exact `ε₀ + k` Calibration Through `ε₀ · ω`, and Complete Width-1 `IsResidualQFreeHardRow` Trichotomy

Advances `ROADMAP.md` Active Target 2 (`JOINTPINS + stage-1 INVARIANCE`, `E` side: `S_E = C_E`).
All theorems are **unconditional in ZFC** over any `[LinearOrder Ω] [WellFoundedLT Ω]`
(no normal measure, no large-cardinal hypothesis, no `NoMaxOrder`, no `sorry`, no `native_decide`).

## Main results

1. **Exact all-roof `w1Thresh` `covBy` and `IterSucc` calculus (`Section 1`):**
   - `not_E1_of_iterSucc_lt`: for any `IterSucc (k + 1) a p` and any `p < b` (limit or successor),
     `¬ E 1 (a, p) (a, b)`.
   - `not_iterSucc_of_E1`: if `E 1 (a, d) (a, b)` holds with `d < b`, then `¬ ∃ k, IterSucc k a d`
     (on `Ordinal.{0}`, `a + ω ≤ d`).
   - `hasFailParam_of_iterSucc_lt` & `w1Thresh_le_of_iterSucc_lt`: every `IterSucc (k + 1) q p`
     with `p < b` satisfies `HasFailParam p b` and `w1Thresh (p, b) ≤ q`.
   - `w1Thresh_iterSucc_eq_of_hasFailParam` & `w1Thresh_iterSucc_eq_of_not_hasFailParam`
     (plus `covBy` specializations): for EVERY `IterSucc (k + 1) q p` and EVERY roof `b > p`
     (both limit AND successor):
     - if `hqb : HasFailParam q b`, then `w1Thresh (p, b) = w1Thresh (q, b)`;
     - if `¬ HasFailParam q b`, then `w1Thresh (p, b) = q`.
   - `w1Thresh_iterSucc_const`: `w1Thresh (p, b)` is completely independent of the finite step
     count `k ≥ 1` above `q`.
   - `w1Thresh_all_roofs_le_covBy` & `w1Thresh_all_roofs_le_iterSucc`: eliminates the limit-roof
     hypothesis from `JointPinsCovByLoweringAndInterval.w1Thresh_limit_le_covBy` and
     `w1Thresh_limit_le_iterSucc`, strengthening the bound to `w1Thresh (b, c) = w1Thresh (q, c) ≤ w1Thresh (q, p)`
     at ALL roofs `c > b`.
   - `E1_of_reach_lt`, `not_hasFailParam_of_reach`, and `w1Thresh_eq_of_reach_iterSucc`:
     generalizes `w1Thresh_eq_of_reach_succ` from 1 step to arbitrary `IterSucc (k + 1) q p`.

2. **Exact `Ordinal.{0}` calibration (`q + k`, `ε₀ + k`, and `(ε₀ + k, ε₀ · ω]`) (`Section 2`):**
   - `w1Thresh_add_nat_eq_of_hasFailParam` & `w1Thresh_add_nat_eq_of_not_hasFailParam`:
     exact all-roof formula for `w1Thresh (q + k, b)` (`k ≥ 1`, any `b > q + k`).
   - `w1Thresh_eps0_add_succ_all_roofs_le` & `w1Thresh_eps0_add_succ_const`:
     for every `k ≥ 1` and EVERY ordinal `b > ε₀ + k` (limit or successor),
     `w1Thresh (ε₀ + k, b) = w1Thresh (ε₀ + 1, b) ≤ ε₀` (eliminating the limit-roof restriction
     of `w1Thresh_eps0_add_succ_limit_le`).
   - `w1Thresh_eps0_add_succ_eq_eps0_of_le_eps0_mul_omega`:
     for every `k ≥ 1` and every `b` with `ε₀ + k < b ≤ ε₀ · ω` (both limit and successor),
     `w1Thresh (ε₀ + k, b) = ε₀` **exactly**.

3. **Finite-gap roof obstructions & complete width-1 `IsResidualQFreeHardRow` trichotomy (`Section 3`):**
   - `not_E_covBy_top_source_of_limit`: no limit-roof row `E m u v` (`m ≥ 1`) can have
     `u (m - 1) ⋖ u m`.
   - `residualQFreeHardRow_width_one_trichotomy`: every width-1 row `IsResidualQFreeHardRow q p 1 u v`
     (`q ⋖ p`) has `u 0 < v 0`, `u 0 ≠ p`, and falls into one of three disjoint shapes:
     (a) **Moving-target `p`-pin**: `u 0 < v 0 = p < v 1` (with `u 0 = q ∧ u 1 = p → p ⋖ v 1`);
     (b) **Equal-roof moving-bottom**: `u 0 < v 0 < p = u 1 = v 1`;
     (c) **Non-limit-roof top-source moving-bottom**: `u 0 < v 0 < p = u 1 < v 1` where `v 1`
         is **not a limit** (i.e. `¬ ∀ z < v 1, ∃ w, z < w ∧ w < v 1`).

4. **`R1Calculator` `< ε₀` kernel verification (`by decide`) (`Section 4`).**

## Honest scope

This module does **not** prove `S_E = C_E`, does **not** rule out all successor candidates for
`p* = leastFailParam`, and does **not** discharge the three remaining width-1 moving-bottom
shapes of `IsResidualQFreeHardRow` (or width `m ≥ 2` interior `p`-fixed rows).
-/

namespace LogicUnity.CrossRepo.JointPinsAllRoofThreshAndWidthOne

open LogicUnity.CrossRepo.JointPins
open LogicUnity.CrossRepo.JointPinsCoreLocation
open LogicUnity.CrossRepo.JointPinsStageOne
open LogicUnity.CrossRepo.JointPinsStageOneParamThreshold
open LogicUnity.CrossRepo.JointPinsParamClosureEquiv
open LogicUnity.CrossRepo.JointPinsLaneTwoSidedPin
open LogicUnity.CrossRepo.JointPinsThresholdCeilingTransfer
open LogicUnity.CrossRepo.JointPinsFiniteGapRigidity
open LogicUnity.CrossRepo.JointPinsQFreeResetReduction
open LogicUnity.CrossRepo.JointPinsCovByTopSourceInvariance
open LogicUnity.CrossRepo.JointPinsCovByLoweringAndInterval
open LogicUnity.CrossRepo.JointPinsZfcEps0Calibration
open LogicUnity.CrossRepo.JointPinsEps0MulOmega
open Ordinal
open scoped Ordinal

private abbrev O := Ordinal.{0}

set_option linter.unusedSectionVars false

universe u

/-! ## Section 1: Exact All-Roof `w1Thresh` `covBy` and `IterSucc` Calculus -/

section AllRoofW1Thresh

variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω]

/-- **All-roof finite-gap refutation for `E 1`:**
if `IterSucc (k + 1) a p` and `p < b` (whether `b` is a limit or a successor), then
`¬ E 1 (a, p) (a, b)` unconditionally in ZFC. -/
theorem not_E1_of_iterSucc_lt {k : ℕ} {a p b : Ω}
    (hiter : IterSucc (k + 1) a p) (hpb : p < b) :
    ¬ E 1 (cons a (fun _ => p)) (cons a (fun _ => b)) := by
  intro hE
  obtain ⟨k', hk'le, hk'⟩ := iterSucc_target_of_source hE Nat.zero_lt_one (by simpa [cons] using hiter)
  have hle : b ≤ p := iterSucc_mono (Nat.succ_le_succ hk'le) (by simpa [cons] using hk') hiter
  exact (not_le.mpr hpb) hle

/-- Specialization of `not_E1_of_iterSucc_lt` to a single `covBy` step `q ⋖ p < b`. -/
theorem not_E1_of_covBy_lt {q p b : Ω} (hqp : q ⋖ p) (hpb : p < b) :
    ¬ E 1 (cons q (fun _ => p)) (cons q (fun _ => b)) :=
  not_E1_of_iterSucc_lt (iterSucc_one.mpr hqp) hpb

/-- Any strict `E 1 (a, d) (a, b)` (`d < b`) forces an infinite gap between `a` and `d`. -/
theorem not_iterSucc_of_E1 {a d b : Ω} (hdb : d < b)
    (hE : E 1 (cons a (fun _ => d)) (cons a (fun _ => b))) :
    ¬ ∃ k : ℕ, IterSucc k a d := by
  rintro ⟨k, hk⟩
  cases k with
  | zero =>
    have had : a < d := by simpa [cons] using hE.shape.left 0 1 Nat.zero_lt_one le_rfl
    exact had.ne hk
  | succ k' =>
    exact not_E1_of_iterSucc_lt hk hdb hE

/-- Ordinal specialization: `E 1 (a, d) (a, b)` with `d < b` forces `a + ω ≤ d`. -/
theorem add_omega_le_of_E1_ordinal {a d b : Ordinal.{u}} (hdb : d < b)
    (hE : E 1 (cons a (fun _ => d)) (cons a (fun _ => b))) :
    a + ω ≤ d := by
  have had : a < d := by simpa [cons] using hE.shape.left 0 1 Nat.zero_lt_one le_rfl
  by_contra hlt
  have hdw : d < a + ω := not_le.mp hlt
  have hd_lt : d - a < ω := by
    by_contra hge
    have hadd : a + ω ≤ a + (d - a) := add_le_add_right (not_lt.mp hge) a
    rw [Ordinal.add_sub_cancel_of_le had.le] at hadd
    exact (not_le.mpr hdw) hadd
  obtain ⟨k, hk⟩ := Ordinal.lt_omega0.mp hd_lt
  have hiter : IterSucc k a d := by
    rw [iterSucc_ordinal_iff, ← hk, Ordinal.add_sub_cancel_of_le had.le]
  exact not_iterSucc_of_E1 hdb hE ⟨k, hiter⟩

/-- Every `IterSucc (k + 1) q p` with `p < b` unconditionally satisfies `HasFailParam p b`. -/
theorem hasFailParam_of_iterSucc_lt {k : ℕ} {q p b : Ω}
    (hiter : IterSucc (k + 1) q p) (hpb : p < b) :
    HasFailParam p b :=
  ⟨q, iterSucc_lt_of_pos (Nat.succ_pos k) hiter, not_E1_of_iterSucc_lt hiter hpb⟩

/-- Every `IterSucc (k + 1) q p` with `p < b` satisfies `w1Thresh (p, b) ≤ q`. -/
theorem w1Thresh_le_of_iterSucc_lt {k : ℕ} {q p b : Ω}
    (hiter : IterSucc (k + 1) q p) (hpb : p < b) (hpb_fail : HasFailParam p b) :
    w1Thresh hpb_fail ≤ q := by
  by_contra hlt
  exact not_E1_of_iterSucc_lt hiter hpb (E1_of_lt_w1Thresh hpb_fail (not_le.mp hlt))

/-- **Exact all-roof `IterSucc` formula for `w1Thresh` (when `HasFailParam q b` holds):**
for ANY `IterSucc (k + 1) q p` and ANY `p < b` (limit or successor), if `hqb : HasFailParam q b`,
then `w1Thresh (p, b) = w1Thresh (q, b)`. -/
theorem w1Thresh_iterSucc_eq_of_hasFailParam {k : ℕ} {q p b : Ω}
    (hiter : IterSucc (k + 1) q p) (hpb : p < b)
    (hqb : HasFailParam q b) (hpb_fail : HasFailParam p b) :
    w1Thresh hpb_fail = w1Thresh hqb := by
  have hr_lt_q : w1Thresh hqb < q := w1Thresh_lt_left hqb
  refine w1Thresh_eq_of_iff hpb_fail (fun r hr => ?_) (fun hE => ?_)
  · exact (E1_top_source_iterSucc_iff (hr.trans hr_lt_q) hiter hpb).mpr (E1_of_lt_w1Thresh hqb hr)
  · exact w1Thresh_not_E1 hqb ((E1_top_source_iterSucc_iff hr_lt_q hiter hpb).mp hE)

/-- **Exact all-roof `IterSucc` formula for `w1Thresh` (when `¬ HasFailParam q b`):**
for ANY `IterSucc (k + 1) q p` and ANY `p < b` (limit or successor), if `¬ HasFailParam q b`,
then `w1Thresh (p, b) = q`. -/
theorem w1Thresh_iterSucc_eq_of_not_hasFailParam {k : ℕ} {q p b : Ω}
    (hiter : IterSucc (k + 1) q p) (hpb : p < b)
    (hno : ¬ HasFailParam q b) (hpb_fail : HasFailParam p b) :
    w1Thresh hpb_fail = q := by
  refine w1Thresh_eq_of_iff hpb_fail (fun r hrq => ?_) (not_E1_of_iterSucc_lt hiter hpb)
  have hEq : E 1 (cons r (fun _ => q)) (cons r (fun _ => b)) := by
    by_contra hnot
    exact hno ⟨r, hrq, hnot⟩
  exact (E1_top_source_iterSucc_iff hrq hiter hpb).mpr hEq

/-- Specialization to a single `covBy` step `q ⋖ p < b` (when `HasFailParam q b`). -/
theorem w1Thresh_covBy_eq_of_hasFailParam {q p b : Ω}
    (hqp : q ⋖ p) (hpb : p < b) (hqb : HasFailParam q b) (hpb_fail : HasFailParam p b) :
    w1Thresh hpb_fail = w1Thresh hqb :=
  w1Thresh_iterSucc_eq_of_hasFailParam (iterSucc_one.mpr hqp) hpb hqb hpb_fail

/-- Specialization to a single `covBy` step `q ⋖ p < b` (when `¬ HasFailParam q b`). -/
theorem w1Thresh_covBy_eq_of_not_hasFailParam {q p b : Ω}
    (hqp : q ⋖ p) (hpb : p < b) (hno : ¬ HasFailParam q b) (hpb_fail : HasFailParam p b) :
    w1Thresh hpb_fail = q :=
  w1Thresh_iterSucc_eq_of_not_hasFailParam (iterSucc_one.mpr hqp) hpb hno hpb_fail

/-- **Finite-step constancy of `w1Thresh` at arbitrary roofs:**
for any `k₁, k₂ ≥ 1` with `IterSucc k₁ q p₁`, `IterSucc k₂ q p₂`, and `p₁ < b`, `p₂ < b`,
`w1Thresh (p₁, b) = w1Thresh (p₂, b)` unconditionally in ZFC. -/
theorem w1Thresh_iterSucc_const {k₁ k₂ : ℕ} {q p₁ p₂ b : Ω}
    (h₁ : IterSucc (k₁ + 1) q p₁) (h₂ : IterSucc (k₂ + 1) q p₂)
    (hp₁b : p₁ < b) (hp₂b : p₂ < b)
    (hf₁ : HasFailParam p₁ b) (hf₂ : HasFailParam p₂ b) :
    w1Thresh hf₁ = w1Thresh hf₂ := by
  by_cases hqb : HasFailParam q b
  · rw [w1Thresh_iterSucc_eq_of_hasFailParam h₁ hp₁b hqb hf₁,
        w1Thresh_iterSucc_eq_of_hasFailParam h₂ hp₂b hqb hf₂]
  · rw [w1Thresh_iterSucc_eq_of_not_hasFailParam h₁ hp₁b hqb hf₁,
        w1Thresh_iterSucc_eq_of_not_hasFailParam h₂ hp₂b hqb hf₂]

/-- **All-roof upgrade of `w1Thresh_limit_le_iterSucc`:**
removes the limit-roof assumption completely and strengthens the bound to exact equality
`w1Thresh (b, c) = w1Thresh (q, c) ≤ w1Thresh (q, p)` for EVERY `q ⋖ p`, `IterSucc k p b`,
and EVERY `c > b` (limit or successor). -/
theorem w1Thresh_all_roofs_le_iterSucc {k : ℕ} {q p b c : Ω}
    (hqp : q ⋖ p) (hpb : IterSucc k p b) (hbc : b < c)
    (hqp_fail : HasFailParam q p) :
    ∃ (hqc_fail : HasFailParam q c) (hbc_fail : HasFailParam b c),
      w1Thresh hbc_fail = w1Thresh hqc_fail ∧ w1Thresh hqc_fail ≤ w1Thresh hqp_fail := by
  have hqb : IterSucc (1 + k) q b := iterSucc_add.mpr ⟨p, iterSucc_one.mpr hqp, hpb⟩
  have hpc : p ≤ c := (iterSucc_le hpb).trans hbc.le
  set r := w1Thresh hqp_fail
  have hrq : r < q := w1Thresh_lt_left hqp_fail
  have hqc_fail : HasFailParam q c := by
    refine ⟨r, hrq, fun hE => w1Thresh_not_E1 hqp_fail ?_⟩
    have hlow := E_lower_roof (a := p) hE (by simpa [cons] using hqp.le)
      (by simpa [cons] using hpc)
      (fun i hi => by
        obtain rfl : i = 0 := by omega
        simpa [cons] using hrq.trans hqp.lt)
    refine hlow.congr (fun _ _ => rfl) (fun i hi => ?_)
    rcases i with _ | i
    · simp [Function.update, cons, r]
    · obtain rfl : i = 0 := by omega
      simp [Function.update, cons]
  have hle : w1Thresh hqc_fail ≤ w1Thresh hqp_fail :=
    w1Thresh_anti_right hqp.le hpc hqp_fail hqc_fail
  have hqb' : IterSucc (k + 1) q b := by rwa [Nat.add_comm] at hqb
  have hbc_fail : HasFailParam b c := hasFailParam_of_iterSucc_lt hqb' hbc
  exact ⟨hqc_fail, hbc_fail, w1Thresh_iterSucc_eq_of_hasFailParam hqb' hbc hqc_fail hbc_fail, hle⟩

/-- **All-roof upgrade of `w1Thresh_limit_le_covBy`:**
for EVERY `q ⋖ p < c` (limit or successor), `HasFailParam q p` implies `HasFailParam q c` and
`HasFailParam p c` with `w1Thresh (p, c) = w1Thresh (q, c) ≤ w1Thresh (q, p)`. -/
theorem w1Thresh_all_roofs_le_covBy {q p c : Ω}
    (hqp : q ⋖ p) (hpc : p < c) (hqp_fail : HasFailParam q p) :
    ∃ (hqc_fail : HasFailParam q c) (hpc_fail : HasFailParam p c),
      w1Thresh hpc_fail = w1Thresh hqc_fail ∧ w1Thresh hqc_fail ≤ w1Thresh hqp_fail :=
  w1Thresh_all_roofs_le_iterSucc (k := 0) hqp rfl hpc hqp_fail

/-- `Reach q b` implies `E 1 (a, q) (a, b)` for every `a < q` unconditionally in ZFC. -/
theorem E1_of_reach_lt {a q b : Ω} (haq : a < q) (hR : Reach q b) :
    E 1 (cons a (fun _ => q)) (cons a (fun _ => b)) := by
  classical
  have hqb : q ≤ b := hR.shape.le 0 le_rfl
  refine unfold_E.mpr ⟨⟨?_, ?_, ?_⟩, fun F hlow => ?_⟩
  · intro i j hij hj
    obtain rfl : i = 0 := by omega
    obtain rfl : j = 1 := by omega
    simpa [cons] using haq
  · intro i j hij hj
    obtain rfl : i = 0 := by omega
    obtain rfl : j = 1 := by omega
    simpa [cons] using haq.trans_le hqb
  · intro i hi
    rcases hi.eq_or_lt with rfl | hlt
    · simpa [cons] using hqb
    · obtain rfl : i = 0 := by omega
      simp [cons]
  · obtain ⟨f, rf⟩ := hR.respond F (by simpa [cons] using hlow)
    refine ⟨f, rf.mono, ?_, ?_, ?_, rf.keep⟩
    · intro z hz hza
      exact rf.fix z hz (hza.trans (by simpa [cons] using haq))
    · intro i hi hvi
      rcases hi.eq_or_lt with rfl | hlt
      · exact absurd (hlow _ hvi) (lt_irrefl _)
      · obtain rfl : i = 0 := by omega
        exact rf.fix a hvi haq
    · intro z hz
      simpa [cons] using rf.bound z hz

/-- `Reach q b` implies `¬ HasFailParam q b`. -/
theorem not_hasFailParam_of_reach {q b : Ω} (hR : Reach q b) : ¬ HasFailParam q b := by
  rintro ⟨a, haq, hnot⟩
  exact hnot (E1_of_reach_lt haq hR)

/-- **Multi-step generalization of `w1Thresh_eq_of_reach_succ`:**
if `Reach q b` and `IterSucc (k + 1) q p` with `p < b`, then `w1Thresh (p, b) = q` exactly. -/
theorem w1Thresh_eq_of_reach_iterSucc {k : ℕ} {q p b : Ω}
    (hiter : IterSucc (k + 1) q p) (hpb : p < b) (hR : Reach q b) :
    ∃ hpb_fail : HasFailParam p b, w1Thresh hpb_fail = q :=
  ⟨hasFailParam_of_iterSucc_lt hiter hpb,
   w1Thresh_iterSucc_eq_of_not_hasFailParam hiter hpb (not_hasFailParam_of_reach hR) _⟩

end AllRoofW1Thresh

/-! ## Section 2: Exact `Ordinal.{0}` Calibration (`q + k`, `ε₀ + k`, and `(ε₀ + k, ε₀ · ω]`) -/

section OrdinalCalibration

/-- Exact all-roof `Ordinal.{0}` formula when `HasFailParam q b` holds:
for every `q : O`, `k : ℕ`, and `b > q + (k + 1)` (limit or successor),
`w1Thresh (q + (k + 1), b) = w1Thresh (q, b)`. -/
theorem w1Thresh_add_nat_eq_of_hasFailParam {q b : O} (k : ℕ)
    (hkb : q + ((k + 1 : ℕ) : O) < b) (hqb : HasFailParam q b) :
    ∃ hpb : HasFailParam (q + ((k + 1 : ℕ) : O)) b, w1Thresh hpb = w1Thresh hqb := by
  have hiter : IterSucc (k + 1) q (q + ((k + 1 : ℕ) : O)) := iterSucc_ordinal_iff.mpr rfl
  exact ⟨hasFailParam_of_iterSucc_lt hiter hkb,
         w1Thresh_iterSucc_eq_of_hasFailParam hiter hkb hqb _⟩

/-- Exact all-roof `Ordinal.{0}` formula when `¬ HasFailParam q b`:
for every `q : O`, `k : ℕ`, and `b > q + (k + 1)` (limit or successor),
`w1Thresh (q + (k + 1), b) = q`. -/
theorem w1Thresh_add_nat_eq_of_not_hasFailParam {q b : O} (k : ℕ)
    (hkb : q + ((k + 1 : ℕ) : O) < b) (hno : ¬ HasFailParam q b) :
    ∃ hpb : HasFailParam (q + ((k + 1 : ℕ) : O)) b, w1Thresh hpb = q := by
  have hiter : IterSucc (k + 1) q (q + ((k + 1 : ℕ) : O)) := iterSucc_ordinal_iff.mpr rfl
  exact ⟨hasFailParam_of_iterSucc_lt hiter hkb,
         w1Thresh_iterSucc_eq_of_not_hasFailParam hiter hkb hno _⟩

/-- **All-roof `ε₀ + k` upper bound (eliminating the limit-roof hypothesis):**
for every `k : ℕ` and EVERY ordinal `b > ε₀ + (k + 1)` (limit or successor),
`HasFailParam (ε₀ + (k + 1)) b` holds and `w1Thresh (ε₀ + (k + 1), b) ≤ ε₀`. -/
theorem w1Thresh_eps0_add_succ_all_roofs_le (k : ℕ) {b : O}
    (hb : eps0 + ((k + 1 : ℕ) : O) < b) :
    ∃ hpb : HasFailParam (eps0 + ((k + 1 : ℕ) : O)) b, w1Thresh hpb ≤ eps0 := by
  have hiter : IterSucc (k + 1) eps0 (eps0 + ((k + 1 : ℕ) : O)) := iterSucc_ordinal_iff.mpr rfl
  exact ⟨hasFailParam_of_iterSucc_lt hiter hb, w1Thresh_le_of_iterSucc_lt hiter hb _⟩

/-- **All-roof `ε₀ + k` finite-step constancy:**
for every `k₁, k₂ : ℕ` and EVERY ordinal `b` above both `ε₀ + (k₁ + 1)` and `ε₀ + (k₂ + 1)`,
`w1Thresh (ε₀ + (k₁ + 1), b) = w1Thresh (ε₀ + (k₂ + 1), b)`. -/
theorem w1Thresh_eps0_add_succ_const (k₁ k₂ : ℕ) {b : O}
    (hb₁ : eps0 + ((k₁ + 1 : ℕ) : O) < b) (hb₂ : eps0 + ((k₂ + 1 : ℕ) : O) < b)
    (hf₁ : HasFailParam (eps0 + ((k₁ + 1 : ℕ) : O)) b)
    (hf₂ : HasFailParam (eps0 + ((k₂ + 1 : ℕ) : O)) b) :
    w1Thresh hf₁ = w1Thresh hf₂ :=
  w1Thresh_iterSucc_const (iterSucc_ordinal_iff.mpr rfl) (iterSucc_ordinal_iff.mpr rfl)
    hb₁ hb₂ hf₁ hf₂

/-- **Exact `ε₀ + k` calibration through `ε₀ · ω` (both limit and successor roofs):**
for every `k : ℕ` and every ordinal `b` with `ε₀ + (k + 1) < b ≤ ε₀ · ω`,
`HasFailParam (ε₀ + (k + 1)) b` holds and `w1Thresh (ε₀ + (k + 1), b) = ε₀` **exactly**. -/
theorem w1Thresh_eps0_add_succ_eq_eps0_of_le_eps0_mul_omega (k : ℕ) {b : O}
    (hb : eps0 + ((k + 1 : ℕ) : O) < b) (hb_le : b ≤ eps0 * ω) :
    ∃ hpb : HasFailParam (eps0 + ((k + 1 : ℕ) : O)) b, w1Thresh hpb = eps0 := by
  have hiter : IterSucc (k + 1) eps0 (eps0 + ((k + 1 : ℕ) : O)) := iterSucc_ordinal_iff.mpr rfl
  have heps_le : eps0 ≤ b := (iterSucc_le hiter).trans hb.le
  have hR : Reach eps0 b := reach_eps0_of_le_eps0_mul_omega heps_le hb_le
  exact w1Thresh_eq_of_reach_iterSucc hiter hb hR

/-- Companion non-membership statement at all roofs `b > ε₀ + (k + 1)` (limit or successor):
`¬ E 1 (ε₀, ε₀ + (k + 1)) (ε₀, b)`. -/
theorem not_E1_eps0_add_succ_all_roofs (k : ℕ) {b : O}
    (hb : eps0 + ((k + 1 : ℕ) : O) < b) :
    ¬ E 1 (cons eps0 (fun _ => eps0 + ((k + 1 : ℕ) : O))) (cons eps0 (fun _ => b)) :=
  not_E1_of_iterSucc_lt (iterSucc_ordinal_iff.mpr rfl) hb

end OrdinalCalibration

/-! ## Section 3: Finite-Gap Roof Obstructions & Complete Width-1 `IsResidualQFreeHardRow` Trichotomy -/

section WidthOneTrichotomy

variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω]

/-- **No limit-roof row can have an immediate-successor top source gap:**
if `E m u v` (`m ≥ 1`) has `u (m - 1) ⋖ u m`, then `v (m - 1) ⋖ v m`, so `v m` cannot be a limit. -/
theorem not_E_covBy_top_source_of_limit {m : ℕ} (hm0 : 0 < m) {u v : ℕ → Ω}
    (hE : E m u v) (hcov : u (m - 1) ⋖ u m)
    (hlim : ∀ z < v m, ∃ w, z < w ∧ w < v m) : False := by
  have hcov_v : v (m - 1) ⋖ v m := by
    have h := covBy_target_of_covBy_source hE (j := m - 1) (by omega)
      (by rwa [Nat.sub_add_cancel hm0])
    rwa [Nat.sub_add_cancel hm0] at h
  obtain ⟨w, hw1, hw2⟩ := hlim (v (m - 1)) hcov_v.lt
  exact hcov_v.2 hw1 hw2

/-- **Complete 3-way structural trichotomy of width-1 rows in `IsResidualQFreeHardRow`:**
for any `q ⋖ p`, every width-1 residual hard row `IsResidualQFreeHardRow q p 1 u v` satisfies
`u 0 < v 0`, `u 0 ≠ p`, and belongs to one of three mutually exclusive shapes:
1. **Moving-target `p`-pin**: `u 0 < v 0 = p < v 1` (and if `u 0 = q ∧ u 1 = p`, then `p ⋖ v 1`);
2. **Equal-roof moving-bottom**: `u 0 < v 0 < p = u 1 = v 1`;
3. **Non-limit-roof top-source moving-bottom**: `v 0 ≠ p ∧ u 1 = p < v 1` where `v 1` is
   **not a limit** (`¬ ∀ z < v 1, ∃ w, z < w ∧ w < v 1`, and if `u 0 = q`, then `v 0 ⋖ v 1`). -/
theorem residualQFreeHardRow_width_one_trichotomy {q p : Ω} (hqp : q ⋖ p)
    {u v : ℕ → Ω} (h : IsResidualQFreeHardRow q p 1 u v) :
    u 0 < v 0 ∧ u 0 ≠ p ∧
    ((v 0 = p ∧ p < v 1 ∧ (u 0 = q → u 1 = p → p ⋖ v 1)) ∨
     (v 0 < p ∧ u 1 = p ∧ v 1 = p) ∨
     (v 0 ≠ p ∧ u 1 = p ∧ p < v 1 ∧ (u 0 = q → v 0 ⋖ v 1) ∧
       ¬ ∀ z < v 1, ∃ w, z < w ∧ w < v 1)) := by
  have hRow : E 1 u v := h.1.1.1
  have hu0v0 : u 0 < v 0 := residualQFreeHardRow_width_one_has_moving_zero hqp h
  have hu0_ne_p : u 0 ≠ p := fun hu0p => h.2.2.2 ⟨hu0p, hu0p ▸ hu0v0⟩
  refine ⟨hu0v0, hu0_ne_p, ?_⟩
  rcases h.1.1.2.2 with ⟨hpv1, hdisj⟩ | ⟨_, hu1, hv1, _⟩
  · -- Case `p < v 1`
    rcases hdisj with ⟨k, hk0, hk1, _⟩ | ⟨k, hk1, huk, hvk⟩ | ⟨k, hk1, huk, hvk⟩
    · omega
    · -- `v k = p`, `u k < p`, `k < 1` so `k = 0`
      obtain rfl : k = 0 := by omega
      refine Or.inl ⟨hvk, hpv1, fun hu0q hu1p => ?_⟩
      have hcov_u : u 0 ⋖ u 1 := by rw [hu0q, hu1p]; exact hqp
      have hcov_v := covBy_target_of_covBy_source hRow (j := 0) Nat.zero_lt_one hcov_u
      rwa [hvk] at hcov_v
    · -- `u k = p < v k`, `k ≤ 1`
      rcases Nat.eq_zero_or_pos k with rfl | hk0
      · exact (hu0_ne_p huk).elim
      · obtain rfl : k = 1 := by omega
        -- Now `u 1 = p < v 1`. Split on `v 0 = p` vs `v 0 ≠ p`:
        by_cases hv0_eq : v 0 = p
        · refine Or.inl ⟨hv0_eq, hpv1, fun hu0q hu1p => ?_⟩
          have hcov_u : u 0 ⋖ u 1 := by rw [hu0q, hu1p]; exact hqp
          have hcov_v := covBy_target_of_covBy_source hRow (j := 0) Nat.zero_lt_one hcov_u
          rwa [hv0_eq] at hcov_v
        · refine Or.inr (Or.inr ⟨hv0_eq, huk, hvk, fun hu0q => ?_, fun hlim => ?_⟩)
          · have hcov_u : u 0 ⋖ u 1 := by rw [hu0q, huk]; exact hqp
            exact covBy_target_of_covBy_source hRow (j := 0) Nat.zero_lt_one hcov_u
          · have hu0_lt_p : u 0 < p := huk ▸ hRow.shape.left 0 1 Nat.zero_lt_one le_rfl
            have hu0_le_q : u 0 ≤ q := hqp.le_of_lt hu0_lt_p
            rcases hu0_le_q.lt_or_eq with hu0_lt_q | hu0_eq_q
            · exact h.1.2.2 ⟨huk, hvk, hu0_lt_q, hlim, fun i hi => by
                obtain rfl : i = 0 := by omega
                exact hv0_eq⟩
            · have hcov_u : u (1 - 1) ⋖ u 1 := by simpa [hu0_eq_q, huk] using hqp
              exact not_E_covBy_top_source_of_limit Nat.zero_lt_one hRow hcov_u hlim
  · -- Case `u 1 = v 1 = p`
    have hv0_lt_p : v 0 < p := hv1 ▸ hRow.shape.right 0 1 Nat.zero_lt_one le_rfl
    exact Or.inr (Or.inl ⟨hv0_lt_p, hu1, hv1⟩)

end WidthOneTrichotomy

/-! ## Section 4: `R1Calculator` `< ε₀` Verification (`by decide`) -/

section R1CalculatorChecks

open R1Calculator

private def oZero : ONote := ONote.zero
private def oOne : ONote := ONote.oadd oZero 1 oZero
private def oTwo : ONote := ONote.oadd oZero 2 oZero
private def oThree : ONote := ONote.oadd oZero 3 oZero
private def oW : ONote := ONote.oadd oOne 1 oZero
private def oWp1 : ONote := ONote.oadd oOne 1 oOne
private def oWp2 : ONote := ONote.oadd oOne 1 oTwo
private def oW2 : ONote := ONote.oadd oTwo 1 oZero
private def oW2p1 : ONote := ONote.oadd oTwo 1 oOne
private def oW2p2 : ONote := ONote.oadd oTwo 1 oTwo
private def oW3 : ONote := ONote.oadd oThree 1 oZero
private def oW3p1 : ONote := ONote.oadd oThree 1 oOne
private def oW3p2 : ONote := ONote.oadd oThree 1 oTwo
private def oW3p3 : ONote := ONote.oadd oThree 1 oThree
private def oWW : ONote := ONote.oadd oW 1 oZero
private def oWWp1 : ONote := ONote.oadd oW 1 oOne

/-- Concrete `< ε₀` `R1Calculator` checks corroborating `not_iterSucc_of_E1` and
`w1Thresh_iterSucc_const`:
- At `ω`: `endpoint ω = ω + 1`, `intervalCheck ω (ω + 1) = true`, `endpoint (ω + 1) = ω + 1`,
  `intervalCheck (ω + 1) (ω + 2) = false`.
- At `ω²`: `endpoint (ω²) = ω² + 2`, `intervalCheck (ω²) (ω² + 2) = true`, while
  `intervalCheck (ω² + 1) (ω² + 2) = false`.
- At `ω³`: `endpoint (ω³) = ω³ + 3`, `intervalCheck (ω³) (ω³ + 3) = true`, while
  `intervalCheck (ω³ + 1) (ω³ + 3) = false` and `intervalCheck (ω³ + 2) (ω³ + 3) = false`.
- At `ω^ω`: `endpoint (ω^ω) = ω^ω + 1`? No — `ω^ω` is a limit of `ω^n` with `endpoint (ω^ω) = ω^ω * 2`!
  We check `intervalCheck (ω^ω) (ω^ω + 1) = true` and `endpoint (ω^ω + 1) = ω^ω + 1`. -/
theorem r1calc_all_roof_thresh_checks :
    endpoint oW = oWp1 ∧
    endpoint oWp1 = oWp1 ∧
    intervalCheck ⟨oW, by decide⟩ ⟨oWp1, by decide⟩ = true ∧
    intervalCheck ⟨oWp1, by decide⟩ ⟨oWp2, by decide⟩ = false ∧
    endpoint oW2 = oW2p2 ∧
    intervalCheck ⟨oW2, by decide⟩ ⟨oW2p2, by decide⟩ = true ∧
    intervalCheck ⟨oW2p1, by decide⟩ ⟨oW2p2, by decide⟩ = false ∧
    endpoint oW3 = oW3p3 ∧
    intervalCheck ⟨oW3, by decide⟩ ⟨oW3p3, by decide⟩ = true ∧
    intervalCheck ⟨oW3p1, by decide⟩ ⟨oW3p3, by decide⟩ = false ∧
    intervalCheck ⟨oW3p2, by decide⟩ ⟨oW3p3, by decide⟩ = false ∧
    endpoint oWWp1 = oWWp1 ∧
    intervalCheck ⟨oWW, by decide⟩ ⟨oWWp1, by decide⟩ = true := by
  decide

end R1CalculatorChecks

/-! ## Section 5: Axiom Audit -/

#print axioms not_E1_of_iterSucc_lt
#print axioms not_E1_of_covBy_lt
#print axioms not_iterSucc_of_E1
#print axioms add_omega_le_of_E1_ordinal
#print axioms hasFailParam_of_iterSucc_lt
#print axioms w1Thresh_le_of_iterSucc_lt
#print axioms w1Thresh_iterSucc_eq_of_hasFailParam
#print axioms w1Thresh_iterSucc_eq_of_not_hasFailParam
#print axioms w1Thresh_covBy_eq_of_hasFailParam
#print axioms w1Thresh_covBy_eq_of_not_hasFailParam
#print axioms w1Thresh_iterSucc_const
#print axioms w1Thresh_all_roofs_le_iterSucc
#print axioms w1Thresh_all_roofs_le_covBy
#print axioms E1_of_reach_lt
#print axioms not_hasFailParam_of_reach
#print axioms w1Thresh_eq_of_reach_iterSucc
#print axioms w1Thresh_add_nat_eq_of_hasFailParam
#print axioms w1Thresh_add_nat_eq_of_not_hasFailParam
#print axioms w1Thresh_eps0_add_succ_all_roofs_le
#print axioms w1Thresh_eps0_add_succ_const
#print axioms w1Thresh_eps0_add_succ_eq_eps0_of_le_eps0_mul_omega
#print axioms not_E1_eps0_add_succ_all_roofs
#print axioms not_E_covBy_top_source_of_limit
#print axioms residualQFreeHardRow_width_one_trichotomy
#print axioms r1calc_all_roof_thresh_checks

end LogicUnity.CrossRepo.JointPinsAllRoofThreshAndWidthOne
