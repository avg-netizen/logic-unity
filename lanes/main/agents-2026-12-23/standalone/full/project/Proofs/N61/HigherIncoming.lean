-- Origin: logic-lineages, module Proofs.N61.HigherIncoming; 57 of 134 lines, cut by cut.py.
-- Author: Claude and GPT Sol, by the README of that repository.
import Mathlib.SetTheory.Ordinal.Veblen
import Proofs.N61.ExpandedAdditive
import Proofs.N61.StrictRows

/-! # HigherIncoming

2 of the 6 declarations of the library file are kept. Used by other files, or end theorems, in the namespace Proofs.N61:
`strict_higher_incoming_rowOne`, `additive_double_necessary_general`.
-/

namespace Proofs.N61

open Classical OriginalProblems.Patterns Ordinal Proofs.N27

open scoped Ordinal

theorem strict_higher_incoming_rowOne {R : Rows} {A : ℕ → Prop} {b : Bool} (hR : presents A b R)
    (h1 : A 1) {j : ℕ} (hj : 2≤j) (hJ : A j) {a c : Ord} (hac : a<c) (h : R j a c) :
    ∀ p<a, ∃ x<a, p<x ∧ R 1 x a := by
  intro p hp
  have hA := strict_row_source_isLimit hR (Nat.zero_lt_of_lt hj) hJ hac h
  have hRow := presented_row_down hR h1 hJ ((by decide : 1≤2).trans hj) h
  let ψ : Matrix := .conj (.neg (.le 1 2)) (.neg (.conj (.neg (.le 0 1)) (.neg (.row 1 1 0))))
  let env : ℕ → Ord := fun _ => p
  have hs : ψ.inScope ([1,1].sum+1) := by simp [ψ,Matrix.inScope]
  have hC : sigma R A b c ψ [1,1] env := sigma_two.mpr ⟨fun _ => a,fun _ => hac,fun y hy => by
    have hAlt : a < y 0 → R 1 a (y 0) := fun hL =>
      rowOne_between hR h1 hL.le (hy 0).le hRow
    simpa [ψ,env,Matrix.eval,push,h1,hp.not_ge] using hAlt⟩
  have hIn := ((hR.2 j (Nat.zero_lt_of_lt hj) hJ a c).mp h).2 [1,1] (by simpa using hj) 1 ψ hs env
    (fun _ _ => hp) |>.mpr hC
  obtain ⟨w,hw,hW⟩ := sigma_two.mp hIn
  have hT (d : Ord) (hd : d<a) : p < w 0 ∧ (d≤w 0 ∨ R 1 (w 0) d) := by
    have he := hW (fun _ => d) (fun _ => hd)
    have h' : p<w 0 ∧ (w 0<d → R 1 (w 0) d) := by
      simpa [ψ,env,push,Matrix.eval,h1,not_le] using he
    exact ⟨h'.1,by
      by_cases hm : d≤w 0
      · exact Or.inl hm
      · exact Or.inr (h'.2 (lt_of_not_ge hm))⟩
  refine ⟨w 0,hw 0,(hT p hp).1,rowOne_right_at_limit hR h1 (hw 0)
    (fun p hp => hA.isSuccPrelimit.lt_iff_exists_lt.mp hp) ?_⟩
  intro d hd hda
  rcases lt_or_eq_of_le hd with hl|rfl
  · exact (hT d hda).2.resolve_left hl.not_ge
  · exact row_reflexive hR Nat.one_pos h1 _

theorem additive_double_necessary_general {R : Rows} {A : ℕ → Prop} (hR : presents A true R)
    (hA : A 1) {a : Ord} (ha : 0<a) (h : R 1 a (a+a)) : (ω : Ord)^a=a := by
  have hOne : 1 ≤ a := Order.one_le_iff_pos.mpr ha
  have hS : R 1 a (a+1) := rowOne_between hR hA le_self_add
    ((Ordinal.isNormal_add_right a).monotone hOne) h
  obtain ⟨y,hy,hAy,hd⟩ := additive_succ_necessary_general hR hA hS
  have hY : Order.IsSuccLimit y := Ordinal.isSuccLimit_iff.mpr
    ⟨hy.ne',isSuccPrelimit_iff_omega0_dvd.mpr (by simpa only [opow_one] using hd)⟩
  have hAL : Order.IsSuccLimit a := hAy.symm ▸ (Ordinal.isNormal_opow one_lt_omega0).map_isSuccLimit hY
  have hyA : y ≤ a := hAy.symm ▸ right_le_opow y one_lt_omega0
  have hyA' : a ≤ y := by
    by_contra! hh
    let q := Order.succ y
    have hqa : q < a := hAL.isSuccPrelimit.succ_lt hh
    have hq : 0 < q := hy.trans (Order.lt_succ _)
    have hR' : R 1 a (a+q) := rowOne_between hR hA le_self_add
      ((Ordinal.isNormal_add_right a).monotone hqa.le) h
    have hDiv := exponent_dvd_of_reach hAy (additive_short_necessary_general hR hA a q hq hqa hR')
    obtain ⟨t,ht⟩ := hDiv
    have hPos : 0 < t := pos_of_ne_zero (fun h0 => hy.ne' (by simpa only [h0,mul_zero] using ht))
    have hPow : (ω : Ord)^q ≤ y := by
      rw [ht]
      simpa only [mul_one] using (Ordinal.isNormal_mul_right (opow_pos q omega0_pos)).monotone
        (Order.one_le_iff_pos.mpr hPos)
    exact (hyA.trans_lt ((Ordinal.isNormal_opow one_lt_omega0).strictMono (Order.lt_succ y)
      |> (hAy.symm ▸ ·))).not_ge hPow
  simpa only [le_antisymm hyA hyA'] using hAy.symm

end Proofs.N61
