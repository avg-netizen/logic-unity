-- Origin: logic-unity, module LogicUnity.CrossRepo.RnDepthTwoBound; 55 of 296 lines, cut by cut.py.
-- Author: Claude Opus 5.5 (co-author line of the commit).
import Mathlib.SetTheory.Ordinal.Notation
import LogicUnity.CrossRepo.RnLimitRowCode

/-! # RnDepthTwoBound

3 of the 19 declarations of the library file are kept. Used by other files, or end theorems, in the namespace LogicUnity.CrossRepo.RnDepthTwo:
`lt_add_cases`, `opow_succ_dvd_of_cofinal`, `opow_dvd_of_forall_lt`.
-/

namespace LogicUnity.CrossRepo.RnDepthTwo

open OriginalProblems.Patterns Ordinal

open Proofs.N61

variable {rows : Rows}

local notation "B" => RnLimitRowCode.value

/-- Splitting an ordinal below a sum. -/
theorem lt_add_cases {a b β : Ord} (h : β < a + b) : β < a ∨ ∃ β' < b, β = a + β' := by
  rcases lt_or_ge β a with h1 | h1
  · exact .inl h1
  · refine .inr ⟨β - a, ?_, (Ordinal.add_sub_cancel_of_le h1).symm⟩
    rw [← Ordinal.add_sub_cancel_of_le h1] at h
    exact (add_lt_add_iff_left a).1 h

/-! ### 3. Divisibility by powers of `ω` -/

/-- A limit of multiples of `ω ^ β` is a multiple of `ω ^ (β + 1)`. -/
theorem opow_succ_dvd_of_cofinal {x β : Ord}
    (h : ∀ u < x, ∃ x', u < x' ∧ x' < x ∧ ω ^ β ∣ x') : ω ^ (β + 1) ∣ x := by
  have hpos : (0 : Ord) < ω ^ β := opow_pos _ omega0_pos
  set d : Ord := ω ^ β with hd
  have hdm := div_add_mod x d
  have hr : x % d < d := mod_lt x hpos.ne'
  have hr0 : x % d = 0 := by
    by_contra hne
    have hlt : d * (x / d) < x := by
      conv_rhs => rw [← hdm]
      exact lt_add_of_pos_right _ (pos_of_ne_zero hne)
    obtain ⟨x', h1, h2, q, rfl⟩ := h _ hlt
    have hq : x / d < q := (mul_lt_mul_iff_of_pos_left hpos).1 h1
    have h3 : d * (x / d) + d ≤ d * q := by
      rw [← mul_add_one]
      exact mul_le_mul_right (Order.add_one_le_of_lt hq) d
    have h4 : x < d * (x / d) + d := by
      conv_lhs => rw [← hdm]
      exact (add_lt_add_iff_left _).2 hr
    exact absurd (h2.trans h4) (not_lt.2 h3)
  rw [hr0, add_zero] at hdm
  have hlim : Order.IsSuccPrelimit (x / d) := by
    refine Order.isSuccPrelimit_of_succ_lt fun a ha => ?_
    have h1 : d * a < x := by
      conv_rhs => rw [← hdm]
      exact (mul_lt_mul_iff_of_pos_left hpos).2 ha
    obtain ⟨x', h2, h3, q, rfl⟩ := h _ h1
    have haq : a < q := (mul_lt_mul_iff_of_pos_left hpos).1 h2
    have hqx : q < x / d := by
      rw [← hdm] at h3
      exact (mul_lt_mul_iff_of_pos_left hpos).1 h3
    exact (Order.succ_le_of_lt haq).trans_lt hqx
  rw [opow_add, opow_one, ← hd, ← hdm]
  exact mul_dvd_mul_left d (isSuccPrelimit_iff_omega0_dvd.1 hlim)

/-- Multiples of `ω ^ (β + 1)` for all `β < v` are multiples of `ω ^ v`. -/
theorem opow_dvd_of_forall_lt {x v : Ord} (h : ∀ β < v, ω ^ (β + 1) ∣ x) : ω ^ v ∣ x := by
  rcases zero_or_succ_or_isSuccLimit v with rfl | ⟨β, rfl⟩ | hv
  · rw [opow_zero]; exact one_dvd x
  · exact h β (Order.lt_succ β)
  · rw [dvd_iff_mod_eq_zero]
    by_contra hne
    have hlt : x % ω ^ v < ω ^ v := mod_lt x (opow_ne_zero v omega0_ne_zero)
    obtain ⟨β, hβ, hr⟩ := (lt_opow_of_isSuccLimit omega0_ne_zero hv).1 hlt
    have h1 : ω ^ β ∣ x := (opow_dvd_opow ω (Order.le_succ β)).trans (h β hβ)
    rw [← div_add_mod x (ω ^ v),
      dvd_add_iff ((opow_dvd_opow ω hβ.le).trans (dvd_mul_right _ _))] at h1
    exact hr.not_ge (le_of_dvd hne h1)

end LogicUnity.CrossRepo.RnDepthTwo
