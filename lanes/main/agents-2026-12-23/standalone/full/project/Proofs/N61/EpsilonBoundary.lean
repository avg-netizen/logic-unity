-- Origin: logic-lineages, module Proofs.N61.EpsilonBoundary; 53 of 100 lines, cut by cut.py.
-- Author: Claude and GPT Sol, by the README of that repository.
import Proofs.N61.AdditiveDivision

/-! # EpsilonBoundary

2 of the 5 declarations of the library file are kept. Used by other files, or end theorems, in the namespace Proofs.N61:
`rowOne_double_iff`, `epsilon_pos`.
-/

namespace Proofs.N61

open Classical OriginalProblems.Patterns Ordinal

open scoped Ordinal

theorem rowOne_double_iff {R : Rows} (hR : presents (· ≤ 1) true R) {a : Ord} (ha : 0 < a) :
    R 1 a (a+a) ↔ (ω : Ord)^a = a := by
  constructor
  · intro h
    have hOne : 1 ≤ a := Order.one_le_iff_pos.mpr ha
    have hS : R 1 a (a+1) := rowOne_between hR le_rfl le_self_add
      ((Ordinal.isNormal_add_right a).monotone hOne) h
    obtain ⟨y,hy,hAy,hd⟩ := (shortReach_one_iff hR a).mp hS
    have hY : Order.IsSuccLimit y := Ordinal.isSuccLimit_iff.mpr
      ⟨hy.ne',isSuccPrelimit_iff_omega0_dvd.mpr (by simpa only [opow_one] using hd)⟩
    have hA : Order.IsSuccLimit a := hAy.symm ▸ (Ordinal.isNormal_opow one_lt_omega0).map_isSuccLimit hY
    have hyA : y ≤ a := hAy.symm ▸ right_le_opow y one_lt_omega0
    have hyA' : a ≤ y := by
      by_contra! hh
      let q := Order.succ y
      have hqa : q < a := hA.isSuccPrelimit.succ_lt hh
      have hq : 0 < q := hy.trans (Order.lt_succ _)
      have hR' : R 1 a (a+q) := rowOne_between hR le_rfl le_self_add
        ((Ordinal.isNormal_add_right a).monotone hqa.le) h
      have hDiv := exponent_dvd_of_reach hAy ((additive_short_by_division hR a q hq hqa).mp hR')
      obtain ⟨t,ht⟩ := hDiv
      have hPos : 0 < t := pos_of_ne_zero (fun h0 => hy.ne' (by simpa only [h0,mul_zero] using ht))
      have hPow : (ω : Ord)^q ≤ y := by
        rw [ht]
        simpa only [mul_one] using (Ordinal.isNormal_mul_right (opow_pos q omega0_pos)).monotone
          (Order.one_le_iff_pos.mpr hPos)
      exact (hyA.trans_lt ((Ordinal.isNormal_opow one_lt_omega0).strictMono (Order.lt_succ y)
        |> (hAy.symm ▸ ·))).not_ge hPow
    simpa only [le_antisymm hyA hyA'] using hAy.symm
  · intro h
    have ha1 : 1 < a := by
      by_contra! hLe
      have eq : a = 1 := le_antisymm hLe (Order.one_le_iff_pos.mpr ha)
      rw [eq,opow_one] at h
      exact one_lt_omega0.ne' h
    have haP : IsPrincipal (· + ·) a := h ▸ isPrincipal_add_omega0_opow a
    have haL := isSuccLimit_of_isPrincipal_add ha1 haP
    have hbL := isSuccLimit_add a haL
    have hab : a < a+a := lt_add_of_pos_right _ ha
    apply rowOne_right_at_limit hR le_rfl hab (fun _ hx => hbL.isSuccPrelimit.lt_iff_exists_lt.mp hx)
    intro b hB hb
    let q := b-a
    have hq : a+q=b := Ordinal.add_sub_cancel_of_le hB
    have hqa : q < a := (Ordinal.isNormal_add_right a).strictMono.lt_iff_lt.mp (by simpa only [hq] using hb)
    by_cases h0 : q=0
    · have he : a = b := by simpa only [h0,add_zero] using hq
      rw [← he]
      exact row_reflexive hR Nat.one_pos le_rfl _
    · rw [← hq]
      apply (additive_short_by_division hR a q (pos_of_ne_zero h0) hqa).mpr
      exact ⟨a,ha,h.symm,h ▸ power_dvd_power hqa.le⟩

theorem epsilon_pos {a : Ord} (h : (ω : Ord)^a = a) : 0 < a :=
  h ▸ opow_pos a omega0_pos

end Proofs.N61
