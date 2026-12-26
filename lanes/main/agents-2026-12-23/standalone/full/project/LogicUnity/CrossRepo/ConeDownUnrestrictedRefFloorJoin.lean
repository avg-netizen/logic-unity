-- Origin: logic-unity, module LogicUnity.CrossRepo.ConeDownUnrestrictedRefFloorJoin; 49 of 846 lines, cut by cut.py.
-- Author: no record of the author, added 2026-12-19.
import LogicUnity.CrossRepo.ConeBuchholzNCardinal

/-! # ConeDownUnrestrictedRefFloorJoin

3 of the 52 declarations of the library file are kept. Used by other files, or end theorems, in the namespace LogicUnity.CrossRepo.ConeDownUnrestrictedRefFloorJoin:
`E_iSup_of_E_monotone`, `finiteSupport_gen_linearOrder`.
-/

namespace LogicUnity.CrossRepo.ConeDownUnrestrictedRefFloorJoin

open Ordinal

open Cardinal

open O6Gain2 (E ep plus pow big)

open LogicUnity.CrossRepo.ConeBuchholzNCardinal

private abbrev O := Ordinal.{0}

section UnrestrictedNextRef

/-- Any supremum of a monotone family of epsilon numbers over a nonempty linear order is an
epsilon number (whether or not the supremum is attained). -/
theorem E_iSup_of_E_monotone {ι : Type u} [Nonempty ι] [Small.{0} ι]
    {g : ι → O} (hE : ∀ i, E (g i)) :
    E (⨆ i, g i) := by
  by_cases hmax : ∃ i, g i = ⨆ j, g j
  · obtain ⟨i, hi⟩ := hmax
    exact hi ▸ hE i
  · push Not at hmax
    have hlt_sup : ∀ i, g i < ⨆ j, g j := fun i =>
      lt_of_le_of_ne (Ordinal.le_iSup g i) (hmax i)
    have hlim : Order.IsSuccLimit (⨆ j, g j) := by
      rw [Order.isSuccLimit_iff]
      refine ⟨?_, fun b hb => ?_⟩
      · obtain ⟨i₀⟩ := ‹Nonempty ι›
        exact not_isMin_of_lt ((ep (hE i₀)).trans_le (Ordinal.le_iSup g i₀))
      · obtain ⟨i, hi⟩ := Ordinal.lt_iSup_iff.mp hb.lt
        exact hb.2 hi (hlt_sup i)
    rw [O6Gain2.E]
    apply le_antisymm
    · rw [(isNormal_opow one_lt_omega0).apply_of_isSuccLimit hlim]
      apply Ordinal.iSup_le
      intro ⟨x, hx⟩
      obtain ⟨i, hi⟩ := Ordinal.lt_iSup_iff.mp hx
      exact (pow (hE i) hi).le.trans (Ordinal.le_iSup g i)
    · exact right_le_opow _ one_lt_omega0

/-- Finite support of `GenHull` along a monotone family over any nonempty linear order. -/
theorem finiteSupport_gen_linearOrder {ι : Type u} [Nonempty ι] [LinearOrder ι] [Small.{0} ι]
    {const : List O} {fs : List (O → O)} {g : ι → O} (hmono : Monotone g)
    {z : O} (hz : GenHull const fs (⨆ i, g i) z) :
    ∃ i : ι, GenHull const fs (g i) z := by
  induction hz with
  | old h =>
    obtain ⟨i, hi⟩ := Ordinal.lt_iSup_iff.mp h
    exact ⟨i, .old hi⟩
  | c hc =>
    obtain ⟨i₀⟩ := ‹Nonempty ι›
    exact ⟨i₀, .c hc⟩
  | add _ _ ih₁ ih₂ =>
    obtain ⟨i, hi⟩ := ih₁
    obtain ⟨j, hj⟩ := ih₂
    exact ⟨max i j, .add (hi.up (hmono (le_max_left i j))) (hj.up (hmono (le_max_right i j)))⟩
  | exp _ ih =>
    obtain ⟨i, hi⟩ := ih
    exact ⟨i, .exp hi⟩
  | app hf _ ih =>
    obtain ⟨i, hi⟩ := ih
    exact ⟨i, .app hf hi⟩

end UnrestrictedNextRef

end LogicUnity.CrossRepo.ConeDownUnrestrictedRefFloorJoin
