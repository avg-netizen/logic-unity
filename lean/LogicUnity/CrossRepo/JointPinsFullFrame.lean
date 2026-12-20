import LogicUnity.CrossRepo.JointPinsFullAlgebra

/-!
# Common properties of projections obtained by different placements

All constructions below share the two native diagrams and the exact
inverse on a specified subsequence. Commutation away from that
subsequence will depend on the placement.
-/
namespace LogicUnity.CrossRepo.JointPinsRoom
open LogicUnity.TrackA LaverFBridge AppRibbonCopy
open JointPins ImageMover FactLogic SubtleOmega TriplesMeasureSeeds CompletionLos
open RealizeAbstractTables LaverDoughertyJech AppDyadicCritical RealizeLaverLists
open RealizeClosedShifts RealizeQiSource
namespace Full
set_option linter.unusedSectionVars false
universe u v w
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω] {M : NormalMeasure Ω}
open Cardinal
local notation "I" => IterUlt M
local notation "s" => seed (M:=M)
variable {H A : Set (IterUlt M)} {p q r : ℕ → ℕ} {i n : ℕ}
variable {f : H → IterUlt M}
open RealizePair (slots slots_seed slots_shift slot_agree range_iff LocallyFinite)


structure Frame (p : ℕ → ℕ) (H : Set I) (f : H → I) : Prop extends SeedHull H where
  blocks : Blocks p
  elementary : Elementary f
  signs : ∀ n x y, E n x y ↔ E n (f ∘ x) (f ∘ y)
  back : ∀ x, f (toSeedHull.act blocks.mono x) = x.val

namespace Frame

theorem ofInside (v : Inside p H f) : Frame p H f :=
  ⟨v.toSeedHull,v.blocks,v.elementary,v.signs,v.back⟩

variable (v : Frame p H f)
include v

theorem cover : H ⊆ Set.range f := fun x hx => ⟨_,v.back ⟨x,hx⟩⟩

theorem at_seed (i : ℕ) : f (v.point (p i)) = s i := by
  rw [←v.toSeedHull.act_point v.blocks.mono]
  exact v.back _

theorem act_old (a : StrictMono q) (b : StrictMono r)
    (h : q ∘ p = p ∘ r) (x : H) :
    f (v.toSeedHull.act a (v.toSeedHull.act v.blocks.mono x)) = shift M r b x.val := by
  have e := v.toSeedHull.act_congr (a.comp v.blocks.mono) (v.blocks.mono.comp b) h
  have d := (v.toSeedHull.act_comp a v.blocks.mono x).symm.trans
    ((congrFun e x).trans (v.toSeedHull.act_comp v.blocks.mono b x))
  exact (congrArg f d).trans (v.back (v.toSeedHull.act b x))

end Frame

end Full

end LogicUnity.CrossRepo.JointPinsRoom

#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Frame.ofInside
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Frame.at_seed
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Frame.act_old
