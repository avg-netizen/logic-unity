import LogicUnity.CrossRepo.RealizePairRepresentation
import LogicUnity.CrossRepo.RealizeFirstAlgebra

/-! # The two incarnations of the extension -/

namespace LogicUnity.CrossRepo.RealizePair
open TriplesMeasureSeeds SubtleOmega AlgebraGappedShift
open MixedIter (First)
open RealizeFirstAction
variable {Ω : Type} [LinearOrder Ω] [WellFoundedLT Ω] (U : NormalMeasure Ω)

noncomputable def collapse : Representation U (First U) where
  into := bridge U
  push f a := act U (OrderEmbedding.ofStrictMono f a)
  incl := bridge_el U
  cofinal := cofinal U
  el _ := act_el U _
  commute m x := bridge_shift U (OrderEmbedding.ofStrictMono _ m) x
  mul m n x := (act_comp U (OrderEmbedding.ofStrictMono _ n)
    (OrderEmbedding.ofStrictMono _ m) x).symm
  low m i l y b := by
    rw [bridge_seed] at b
    exact ((act_prefix U (OrderEmbedding.ofStrictMono _ m) (RelEmbedding.refl _) i).mpr
      l _ b).trans (act_id U y)

theorem smallest : Extension (shift U thin thin_spacing.mono)
    (shift U (first thin) (first_mono _)) (shift U (second thin) (second_mono _))
    (shift U (third thin) (third_mono _)) := (iterate U).realize thin_spacing.canonical

theorem five : Extension (shift U pGap gapped.mono) (jGap U) (kGap U) (rGap U) :=
  (iterate U).realize gapped

theorem fixed_smallest : Extension (bridge U ∘ shift U thin thin_spacing.mono)
    ((collapse U).push (first thin) (first_mono _))
    ((collapse U).push (second thin) (second_mono _))
    ((collapse U).push (third thin) (third_mono _)) :=
  (collapse U).realize thin_spacing.canonical

theorem compare {p j k r : ℕ → ℕ} (h : Plan p j k r) (x : IterUlt U) :
    (collapse U).includeOld h.mono x = bridge U ((iterate U).includeOld h.mono x) ∧
    (collapse U).push r h.strictR (bridge U x) = bridge U (shift U r h.strictR x) :=
  ⟨rfl,(collapse U).commute h.strictR x⟩


end LogicUnity.CrossRepo.RealizePair

#print axioms LogicUnity.CrossRepo.RealizePair.collapse
#print axioms LogicUnity.CrossRepo.RealizePair.smallest
#print axioms LogicUnity.CrossRepo.RealizePair.five
#print axioms LogicUnity.CrossRepo.RealizePair.fixed_smallest
#print axioms LogicUnity.CrossRepo.RealizePair.compare
