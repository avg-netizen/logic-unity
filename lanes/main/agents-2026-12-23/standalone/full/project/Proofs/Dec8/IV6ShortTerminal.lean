-- Origin: logic-lineages, module Proofs.Dec8.IV6ShortTerminal; 106 of 186 lines, cut by cut.py.
-- Author: Claude and GPT Sol, by the README of that repository.
import Mathlib.Computability.Halting
import Mathlib.Computability.TuringDegree
import Mathlib.Data.Nat.Count
import Mathlib.ModelTheory.Order
import Mathlib.Order.WellQuasiOrder
import Mathlib.SetTheory.Ordinal.Veblen
import Mathlib.Tactic.DeriveCountable
import Mathlib.Tactic.FinCases
import Proofs.N61.EpsilonBoundary
import Proofs.N61.StrictRows

/-! # IV6ShortTerminal

8 of the 11 declarations of the library file are kept. Used by other files, or end theorems, in the namespace Proofs.Dec8:
`trailingPower`, `trailingPower_le`, `powOmega_dvd_trailingPower_iff`, `nonEpsilonCap`,
`rowOne_iff_nonEpsilonCap`, `tail_rowOne_of_cap_map`.
-/

namespace Proofs.Dec8

open OriginalProblems.Patterns Ordinal Proofs.N61 Proofs.N27 Classical

open scoped Ordinal

theorem powOmega_dvd_exponent_le {v u : Ord} (hu : 0<u) (h : (ω : Ord)^v ∣ u) : v≤u := by
  obtain ⟨m,hm⟩ := h
  have hM : 0<m := pos_of_ne_zero (fun hm0 => hu.ne' (by simpa only [hm0,mul_zero] using hm))
  have hP : (ω : Ord)^v≤u := by
    have hLe : (ω : Ord)^v*1≤ω^v*m :=
      (Ordinal.isNormal_mul_right (opow_pos _ omega0_pos)).monotone (Order.one_le_iff_pos.mpr hM)
    simpa only [mul_one,←hm] using hLe
  exact (right_le_opow v one_lt_omega0).trans hP

noncomputable def trailingPower (u : Ord) : Ord := sSup {v : Ord | (ω : Ord)^v ∣ u}

theorem trailingPower_le {u : Ord} (hu : 0<u) : trailingPower u≤u := by
  apply csSup_le (show ({v : Ord | (ω : Ord)^v ∣ u} : Set Ord).Nonempty from ⟨0,by simp⟩)
  exact fun _ h => powOmega_dvd_exponent_le hu h

theorem powOmega_dvd_trailingPower_iff {u : Ord} (hu : 0<u) (v : Ord) :
    (ω : Ord)^v ∣ u ↔ v≤trailingPower u := by
  let S := {v : Ord | (ω : Ord)^v ∣ u}
  have hS : BddAbove S := ⟨u,fun _ h => powOmega_dvd_exponent_le hu h⟩
  have hN : S.Nonempty := ⟨0,by simp [S]⟩
  refine ⟨fun h => le_csSup hS h,fun hv => ?_⟩
  obtain hlt|he := lt_or_eq_of_le hv
  · obtain ⟨t,ht,hvt⟩ := (lt_csSup_iff hS hN).mp hlt
    exact (power_dvd_power hvt.le).trans ht
  · rw [he]
    let w := trailingPower u
    rcases Ordinal.zero_or_succ_or_isSuccLimit w with h0|⟨q,hq⟩|hl
    · change (ω : Ord)^w ∣ u
      simp [h0]
    · have hLt : q<w := hq.symm ▸ Order.lt_succ _
      obtain ⟨t,ht,hqt⟩ := (lt_csSup_iff hS hN).mp hLt
      have hwt : w≤t := hq.symm ▸ Order.succ_le_of_lt hqt
      exact (power_dvd_power hwt).trans ht
    · apply (limit_power_dvd hl).mpr
      intro q hq _
      obtain ⟨t,ht,hqt⟩ := (lt_csSup_iff hS hN).mp hq
      exact (power_dvd_power hqt.le).trans ht

theorem nonEpsilon_rowOne_exact_terminal {R : Rows} (hR : presents (· ≤ 1) true R)
    {u y : Ord} (hu : 0<u) (hNE : (ω : Ord)^u≠u) :
    R 1 (ω^u) y ↔ (ω : Ord)^u≤y ∧ y≤ω^u+trailingPower u := by
  let x : Ord := ω^u
  change R 1 x y ↔ x≤y ∧ y≤x+trailingPower u
  have hx : 0<x := opow_pos _ omega0_pos
  have hux : u<x := lt_of_le_of_ne (right_le_opow _ one_lt_omega0) hNE.symm
  have hCut : trailingPower u<x := (trailingPower_le hu).trans_lt hux
  constructor
  · intro h
    have hxy := presented_row_le hR le_rfl h
    refine ⟨hxy,?_⟩
    obtain hxy'|rfl := lt_or_eq_of_le hxy
    · have hSum : x+(y-x)=y := Ordinal.add_sub_cancel_of_le hxy
      have hLT : y<x+x := by
        by_contra! hy
        have hDouble := rowOne_between hR le_rfl le_self_add hy h
        have hF : (ω : Ord)^x=x := (rowOne_double_iff hR hx).mp hDouble
        exact hux.ne ((Ordinal.isNormal_opow one_lt_omega0).strictMono.injective (hF.symm : x=ω^x))
      have hl : 0<y-x := pos_of_ne_zero (fun h0 => hxy'.ne (by simpa only [h0,add_zero] using hSum))
      have hlx : y-x<x := (Ordinal.isNormal_add_right x).strictMono.lt_iff_lt.mp (hSum.symm ▸ hLT)
      have hS := (additive_short_by_division hR x (y-x) hl hlx).mp (hSum.symm ▸ h)
      have hD := (powOmega_dvd_trailingPower_iff hu (y-x)).mp (exponent_dvd_of_reach rfl hS)
      exact hSum ▸ (Ordinal.isNormal_add_right x).monotone hD
    · exact le_self_add
  · rintro ⟨hxy,hy⟩
    by_cases h0 : trailingPower u=0
    · have E : y=x := le_antisymm (by simpa only [h0,add_zero] using hy) hxy
      exact E ▸ row_reflexive hR Nat.one_pos le_rfl x
    · apply rowOne_between hR le_rfl hxy hy
      exact (additive_short_by_division hR x _ (pos_of_ne_zero h0) hCut).mpr
        ⟨u,hu,rfl,(powOmega_dvd_trailingPower_iff hu _).mpr le_rfl⟩

noncomputable def nonEpsilonCap (x : Ord) : Ord :=
  if h : ∃ u>0, x=(ω : Ord)^u then x+trailingPower h.choose else x

theorem rowOne_iff_nonEpsilonCap {R : Rows} (hR : presents (· ≤ 1) true R)
    {x y : Ord} (hX : (ω : Ord)^x≠x) :
    R 1 x y ↔ x≤y ∧ y≤nonEpsilonCap x := by
  unfold nonEpsilonCap
  split
  · rename_i h
    let u := h.choose
    have hEq : x=(ω : Ord)^u := h.choose_spec.2
    have hNE : (ω : Ord)^u≠u := by
      intro e
      have eX : x=u := hEq.trans e
      exact hX ((congrArg (fun v : Ord => ω^v) eX).trans (e.trans eX.symm))
    change R 1 x y ↔ x≤y ∧ y≤x+trailingPower u
    calc
      R 1 x y ↔ R 1 (ω^u) y := by rw [←hEq]
      _ ↔ (ω : Ord)^u≤y ∧ y≤ω^u+trailingPower u :=
        nonEpsilon_rowOne_exact_terminal hR h.choose_spec.1 hNE
      _ ↔ x≤y ∧ y≤x+trailingPower u := by rw [←hEq]
  · rename_i hn
    refine ⟨fun h => ⟨presented_row_le hR le_rfl h,?_⟩,?_⟩
    · by_contra! hxy
      have hSucc : x+1≤y := by
        simpa only [Order.succ_eq_add_one] using Order.succ_le_of_lt hxy
      obtain ⟨u,hu,hU,_⟩ := (shortReach_one_iff hR x).mp
        (rowOne_between hR le_rfl le_self_add hSucc h)
      exact hn ⟨u,hu,hU⟩
    · rintro ⟨hxy,hyx⟩
      rw [le_antisymm hxy hyx]
      exact row_reflexive hR Nat.one_pos le_rfl _

theorem tail_rowOne_of_cap_map {R : Rows} (hR : presents (· ≤ 1) true R)
    {x y : Ord} {F : Finset Ord} {g : Ord → Ord}
    (hx : x∈F) (hy : y∈F) (hc : nonEpsilonCap x∈F)
    (hX : (ω : Ord)^x≠x) (hG : (ω : Ord)^(g x)≠g x)
    (hO : ∀ i∈F, ∀ j∈F, i≤j ↔ g i≤g j)
    (hC : g (nonEpsilonCap x)=nonEpsilonCap (g x)) :
    R 1 x y ↔ R 1 (g x) (g y) := by
  rw [rowOne_iff_nonEpsilonCap hR hX,rowOne_iff_nonEpsilonCap hR hG,←hC]
  exact and_congr (hO x hx y hy) (hO y hy _ hc)

end Proofs.Dec8
