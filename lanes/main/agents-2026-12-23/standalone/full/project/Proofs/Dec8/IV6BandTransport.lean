-- Origin: logic-lineages, module Proofs.Dec8.IV6BandTransport; 88 of 126 lines, cut by cut.py.
-- Author: Claude and GPT Sol, by the README of that repository.
import Mathlib.Computability.Halting
import Mathlib.Computability.TuringDegree
import Mathlib.Data.Nat.Count
import Mathlib.ModelTheory.Order
import Mathlib.Order.WellQuasiOrder
import Mathlib.SetTheory.Ordinal.Veblen
import Mathlib.Tactic.DeriveCountable
import Mathlib.Tactic.FinCases
import Proofs.N61.FiniteSourceBridge
import Proofs.N61.StrictRows

/-! # IV6BandTransport

3 of the 4 declarations of the library file are kept. Used by other files, or end theorems, in the namespace Proofs.Dec8:
`EpsilonBandTransport`, `epsilonBandTransport_closes`.
-/

namespace Proofs.Dec8

open OriginalProblems.Patterns Ordinal Proofs.N61 Proofs.N27 Classical

structure EpsilonBandTransport (R : Rows) (a d top : Ord) (F : Finset Ord) (g : Ord → Ord) : Prop where
  old : ∀ x∈F, x<a → g x=x
  new : ∀ x∈F, a≤x → d≤g x ∧ g x<top
  anchor : g a=d
  order : ∀ x∈F, ∀ y∈F, x≤y ↔ g x≤g y
  add : ∀ x∈F, ∀ y∈F, ∀ z∈F, x+y=z ↔ g x+g y=g z
  tail : ∀ x∈F, ∀ y∈F, a<x → a≤y → (R 1 x y ↔ R 1 (g x) (g y))

theorem epsilonBandTransport_closes_bounded {R : Rows} (hR : presents (· ≤ 1) true R)
    {a b : Ord} (hab : a≤b) (ha : Order.IsSuccLimit a)
    (hMove : ∀ F : Finset Ord, (∀ x∈F, x<b) → ∀ p<a,
      ∃ d top g, p<d ∧ d≤top ∧ top≤a ∧
        (∀ y∈F, a≤y → R 1 d (g y)) ∧ EpsilonBandTransport R a d top F g) :
    R 1 a b := by
  induction b using WellFoundedLT.induction with
  | ind b ih =>
    apply (rowOne_iff_finiteCopy hR le_rfl a b).mpr
    refine ⟨hab,?_⟩
    intro F hF
    have finiteOld (x : F) : ∃ t<a, x.val<a →
        x.val≤t ∧ (¬ R 1 x.val a → ¬ R 1 x.val t) := by
      by_cases hxa : x.val<a
      · by_cases hX : R 1 x.val a
        · exact ⟨x.val,hxa,fun _ => ⟨le_rfl,fun h => False.elim (h hX)⟩⟩
        · have hBad : ∃ t<a, x.val≤t ∧ ¬R 1 x.val t := by
            by_contra! h
            exact hX (rowOne_right_at_limit hR le_rfl hxa
              (fun _ ht => ha.isSuccPrelimit.lt_iff_exists_lt.mp ht)
              (fun d hd hda => h d hda hd))
          obtain ⟨t,ht,hxt,hB⟩ := hBad
          exact ⟨t,ht,fun _ => ⟨hxt,fun _ => hB⟩⟩
      · exact ⟨0,pos_of_ne_zero (Ordinal.isSuccLimit_iff.mp ha).1,fun e => False.elim (hxa e)⟩
    choose t ht hT using finiteOld
    let p := Finset.univ.sup t
    have h0 : 0<a := pos_of_ne_zero (Ordinal.isSuccLimit_iff.mp ha).1
    have hp : p<a := (Finset.sup_lt_iff h0).mpr (fun x _ => ht x)
    obtain ⟨d,top,g,hpd,hDT,hTa,hRDT,hG⟩ := hMove F hF p hp
    have hOld (x : Ord) (hx : x∈F) (hxa : x<a) :
        x<d ∧ (¬ R 1 x a → ¬ R 1 x (t ⟨x,hx⟩)) := by
      have htp : t ⟨x,hx⟩≤p := Finset.le_sup (f := t) (Finset.mem_univ (⟨x,hx⟩ : F))
      exact ⟨((hT ⟨x,hx⟩ hxa).1.trans htp).trans_lt hpd,(hT ⟨x,hx⟩ hxa).2⟩
    have hNew (y : Ord) (hy : y∈F) (hay : a≤y) : R 1 a y := by
      exact ih y (hF y hy) hay (fun G hG' => hMove G (fun x hx => (hG' x hx).trans (hF y hy)))
    refine ⟨g,fun x hx => ?_,hG.old,hG.order,?_,fun _ => hG.add⟩
    · by_cases hxA : x<a
      · rw [hG.old x hx hxA]
        exact hxA
      · exact ((hG.new x hx (le_of_not_gt hxA)).2).trans_le hTa
    · intro k hk x hx y hy
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hk with rfl|rfl
      · simpa only [hR.1] using hG.order x hx y hy
      · by_cases hxA : x<a
        · rw [hG.old x hx hxA]
          by_cases hyA : y<a
          · rw [hG.old y hy hyA]
          · have hay := le_of_not_gt hyA
            have hGX := (hG.new y hy hay)
            have hXG := (hOld x hx hxA).1.le.trans hGX.1
            by_cases hXA : R 1 x a
            · exact ⟨fun _ => rowOne_between hR le_rfl hXG (hGX.2.le.trans hTa) hXA,
                fun _ => rowOne_transitive hR le_rfl hXA (hNew y hy hay)⟩
            · refine ⟨fun H => False.elim (hXA (rowOne_between hR le_rfl hxA.le hay H)),?_⟩
              intro H
              have htG : t ⟨x,hx⟩≤g y :=
                (Finset.le_sup (f := t) (Finset.mem_univ (⟨x,hx⟩ : F))).trans (hpd.le.trans hGX.1)
              exact False.elim ((hOld x hx hxA).2 hXA
                (rowOne_between hR le_rfl (hT ⟨x,hx⟩ hxA).1 htG H))
        · have hax := le_of_not_gt hxA
          by_cases hyA : y<a
          · rw [hG.old y hy hyA]
            have hYG := (hOld y hy hyA).1.trans_le (hG.new x hx hax).1
            exact iff_of_false
              (fun H => (hyA.trans_le hax).not_ge (presented_row_le hR le_rfl H))
              (fun H => hYG.not_ge (presented_row_le hR le_rfl H))
          · have hay := le_of_not_gt hyA
            rcases lt_or_eq_of_le hax with hax|rfl
            · exact hG.tail x hx y hy hax hay
            · rw [hG.anchor]
              exact ⟨fun _ => hRDT y hy hay,fun _ => hNew y hy hay⟩

theorem epsilonBandTransport_closes {R : Rows} (hR : presents (· ≤ 1) true R)
    {a b : Ord} (hab : a≤b) (ha : Order.IsSuccLimit a)
    (hMove : ∀ F : Finset Ord, (∀ x∈F, x<b) → ∀ p<a,
      ∃ d top g, p<d ∧ d≤top ∧ top≤a ∧ R 1 d top ∧ EpsilonBandTransport R a d top F g) :
    R 1 a b := by
  apply epsilonBandTransport_closes_bounded hR hab ha
  intro F hF p hp
  obtain ⟨d,q,g,hpd,hd,hqa,hRq,hG⟩ := hMove F hF p hp
  refine ⟨d,q,g,hpd,hd,hqa,fun y hy hay => ?_,hG⟩
  exact rowOne_between hR le_rfl (hG.new y hy hay).1 (hG.new y hy hay).2.le hRq

end Proofs.Dec8
