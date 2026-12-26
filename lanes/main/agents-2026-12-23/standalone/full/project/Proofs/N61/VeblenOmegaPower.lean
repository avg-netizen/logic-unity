-- Origin: logic-lineages, module Proofs.N61.VeblenOmegaPower; 64 of 116 lines, cut by cut.py.
-- Author: Claude and GPT Sol, by the README of that repository.
import Proofs.N61.AdditiveInitial
import Proofs.N61.PureInitial
import Proofs.N61.ScaleCoefficients
import Proofs.N61.ScaleIndex

/-! # VeblenOmegaPower

3 of the 6 declarations of the library file are kept. Used by other files, or end theorems, in the namespace Proofs.N61:
`rowOne_to_epsilon_veblen_power`.
-/

namespace Proofs.N61

open Classical OriginalProblems.Patterns Ordinal

open scoped Ordinal

theorem two_small_coefficient {l : Ord} (hl : l < PureCut) : 2+l < PureCut := by
  have h2 : (2 : Ord) < ω := by simpa using natCast_lt_omega0 2
  exact (isPrincipal_add_omega0_opow ω) (h2.trans_le (right_le_opow _ one_lt_omega0)) hl

theorem veblen_range_of_scale_reach {R : Rows} {A : ℕ → Prop} (hR : presents A true R) (h1 : A 1)
    (l : Ord) (hl : l < PureCut) (a : Ord) (ha : 0 < a) (h : R 1 a (a*(2+l))) :
    a ∈ Set.range (veblen l) := by
  revert a
  induction l using WellFoundedLT.induction with
  | ind l ih =>
    intro a ha h
    rcases Ordinal.zero_or_succ_or_isSuccLimit l with rfl|⟨q,rfl⟩|hL
    · have eq : a*(2+0)=a+a := by
        rw [add_zero,← one_add_one_eq_two,mul_add,mul_one]
      rw [eq] at h
      have hE := additive_double_necessary_general hR h1 ha h
      exact ⟨a,by simpa only [veblen_zero_apply] using hE⟩
    · have hQ : q < PureCut := (Order.lt_succ q).trans hl
      have h1Q : (0 : Ord) < 2+q := (zero_lt_two : (0 : Ord) < 2).trans_le le_self_add
      obtain ⟨s,hs⟩ := AddScale.exists_coefficient h1Q (two_small_coefficient hQ)
      have hBase (x : Ord) (hx : 0 < x) (hX : R 1 x (s.value x)) : x∈Set.range (veblen q) := by
        rw [hs x] at hX
        exact ih q (Order.lt_succ _) hQ x hx hX
      have hAA : a+a ≤ s.value a := by
        rw [hs a]
        have H : a*2 ≤ a*(2+q) := mul_le_mul_right le_self_add _
        have E : a*(2 : Ord)=a+a := by rw [← one_add_one_eq_two,mul_add,mul_one]
        exact E ▸ H
      have hS : R 1 a (s.value a+a) := by
        have E : a*(2+Order.succ q)=s.value a+a := by
          rw [Order.succ_eq_add_one,← add_assoc,mul_add,mul_one,hs a]
        exact E ▸ h
      have hFix := fixed_of_scale_successor hR h1 (veblen q) (isNormal_veblen _) s hBase ha hAA hS
      rw [Order.succ_eq_add_one,veblen_add_one]
      exact (mem_range_deriv (isNormal_veblen _)).mpr hFix
    · apply (mem_range_veblen hL.bot_lt.ne').mpr
      intro q hq
      have hqS : Order.succ q < l := hL.isSuccPrelimit.succ_lt hq
      have hEq : a ≤ a*(2+Order.succ q) := by
        simpa only [mul_one] using mul_le_mul_right
          ((one_le_two : (1 : Ord) ≤ 2).trans le_self_add) a
      have hUp : a*(2+Order.succ q) ≤ a*(2+l) :=
        mul_le_mul_right ((isNormal_add_right _).monotone hqS.le) a
      have hr := ih _ hqS (hqS.trans hl) a ha (rowOne_between hR h1 hEq hUp h)
      have hn : 0 < Order.succ q := zero_le.trans_lt (Order.lt_succ _)
      exact (mem_range_veblen hn.ne').mp hr q (Order.lt_succ _)

theorem rowOne_to_epsilon_veblen_power {R : Rows} {A : ℕ → Prop} (hR : presents A true R) (h1 : A 1)
    {a c : Ord} (hac : a < c) (hc : (ω : Ord)^c=c) (h : R 1 a c) :
    a∈Set.range (veblen PureCut) := by
  have hPc : PureCut < c := (opow_le_opow_right omega0_pos
    (right_le_opow ω one_lt_omega0)).trans_lt (epsilon_gt_additiveCut hc)
  have hP : IsPrincipal (· * ·) c := epsilon_mul_principal hc
  have hL : Order.IsSuccLimit PureCut := (isNormal_opow one_lt_omega0).map_isSuccLimit isSuccLimit_omega0
  have ha := (strict_row_source_isLimit hR Nat.one_pos h1 hac h).bot_lt
  apply (mem_range_veblen hL.bot_lt.ne').mpr
  intro q hq
  have hqS := hL.isSuccPrelimit.succ_lt hq
  have hD := two_small_coefficient hqS
  have hLe : a ≤ a*(2+Order.succ q) := by
    simpa only [mul_one] using mul_le_mul_right
      ((one_le_two : (1 : Ord) ≤ 2).trans le_self_add) a
  have H := rowOne_between hR h1 hLe (hP hac (hD.trans hPc)).le h
  have hr := veblen_range_of_scale_reach hR h1 (Order.succ q) hqS a ha H
  have hs : 0 < Order.succ q := zero_le.trans_lt (Order.lt_succ _)
  exact (mem_range_veblen hs.ne').mp hr q (Order.lt_succ _)

end Proofs.N61
