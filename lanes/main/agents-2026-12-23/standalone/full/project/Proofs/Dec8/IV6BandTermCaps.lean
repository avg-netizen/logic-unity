-- Origin: logic-lineages, module Proofs.Dec8.IV6BandTermCaps; 39 of 119 lines, cut by cut.py.
-- Author: Claude and GPT Sol, by the README of that repository.
import Proofs.Dec8.IV6BandTerms
import Proofs.Dec8.IV6ShortTerminal

/-! # IV6BandTermCaps

3 of the 8 declarations of the library file are kept. Used by other files, or end theorems, in the namespace Proofs.Dec8:
`trailingPower_of_pure_term`, `trailingPower_of_sum_term`, `nonEpsilonCap_of_power`.
-/

namespace Proofs.Dec8

open OriginalProblems.Patterns Ordinal Proofs.N61 Proofs.N27 Classical

open scoped Ordinal

theorem trailingPower_of_pure_term (u : Ord) {n : ℕ} (hn : 0<n) :
    trailingPower ((ω : Ord)^u*n)=u := by
  have hU := omega_term_ge_head u hn 0
  simp only [add_zero] at hU
  have h0 : 0<(ω : Ord)^u*n := (opow_pos _ omega0_pos).trans_le hU
  apply le_antisymm
  · by_contra! hLt
    have hS := (powOmega_dvd_trailingPower_iff h0 (Order.succ u)).mpr (Order.succ_le_of_lt hLt)
    have hLe := Ordinal.le_of_dvd h0.ne' hS
    have hLt' := omega_term_lt_next_head u n (opow_pos u omega0_pos)
    exact (by simpa only [add_zero] using hLt' : (ω : Ord)^u*n<ω^(Order.succ u)).not_ge hLe
  · exact (powOmega_dvd_trailingPower_iff h0 u).mp ⟨(n : Ord),rfl⟩

theorem trailingPower_of_sum_term (u : Ord) (n : ℕ) {r : Ord}
    (hr : 0<r) (hP : r<(ω : Ord)^u) :
    trailingPower ((ω : Ord)^u*n+r)=trailingPower r := by
  let v := trailingPower r
  let x := (ω : Ord)^u*n
  have hV : (ω : Ord)^v ∣ r := (powOmega_dvd_trailingPower_iff hr v).mpr le_rfl
  have hvu : v<u :=
    (Ordinal.isNormal_opow one_lt_omega0).strictMono.lt_iff_lt.mp
      ((Ordinal.le_of_dvd hr.ne' hV).trans_lt hP)
  have h0 : 0<x+r := hr.trans_le le_add_self
  change trailingPower (x+r)=v
  apply le_antisymm
  · by_contra! hv
    have hS := (powOmega_dvd_trailingPower_iff h0 (Order.succ v)).mpr (Order.succ_le_of_lt hv)
    have hDV : (ω : Ord)^(Order.succ v) ∣ x :=
      dvd_mul_of_dvd_left (power_dvd_power (Order.succ_le_of_lt hvu)) _
    have hR := (Ordinal.dvd_add_iff hDV).mp hS
    exact (Order.lt_succ v).not_ge ((powOmega_dvd_trailingPower_iff hr (Order.succ v)).mp hR)
  · have hDV : (ω : Ord)^v ∣ x := dvd_mul_of_dvd_left (power_dvd_power hvu.le) _
    exact (powOmega_dvd_trailingPower_iff h0 v).mp ((Ordinal.dvd_add_iff hDV).mpr hV)

theorem nonEpsilonCap_of_power {u : Ord} (hu : 0<u) :
    nonEpsilonCap ((ω : Ord)^u)=ω^u+trailingPower u := by
  unfold nonEpsilonCap
  have h : ∃ z : Ord, 0<z ∧ (ω : Ord)^u=ω^z := ⟨u,hu,rfl⟩
  rw [dif_pos h]
  have hU : h.choose=u := (Ordinal.isNormal_opow one_lt_omega0).strictMono.injective h.choose_spec.2.symm
  rw [hU]

end Proofs.Dec8
