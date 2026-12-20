import LogicUnity.CrossRepo.JointPinsFullStrength
import LogicUnity.CrossRepo.JointPinsGapAddress

/-!
# Which lifted maps are actually the old shifts on the larger domain?

The old shift is the least lift with the specified action on the old
hull. Equality throughout the larger domain is the much stronger
requirement of preserving every offset, including those between seeds.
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
namespace Source
variable (v : Frame p H f)


open RealizePair (Spacing slots_below)
include v

theorem above_old (x : I) (hx : x ∈ H) (l : x < s (n+1)) (b : p n < i) :
    x < (point v.toSeedHull (chart v) i).val := by
  have m : shift M _ v.blocks.mono x < s i := by
    rw [slots_below,slots_shift]
    intro k h
    obtain ⟨j,g,rfl⟩ := Finset.mem_image.mp h
    exact (v.blocks.mono.monotone (Nat.le_of_lt_succ ((slots_below _ _).mp l j g))).trans_lt b
  exact (v.back ⟨x,hx⟩).symm.trans_lt (v.elementary.mono
    (show v.toSeedHull.act v.blocks.mono ⟨x,hx⟩ < v.point i from m))

theorem lift_min (a : StrictMono q) (t : q ∘ p = p ∘ r) (i : ℕ) :
    Blocks.lift p r i ≤ q i := by
  have l := (v.blocks.interval i).1
  have m := RealizePair.stretch a l
  have b : q (p (Blocks.floor p i)) = p (r (Blocks.floor p i)) :=
    congrFun t _
  have g := a.monotone l
  unfold Blocks.lift Blocks.col
  omega

end Source

namespace Source
open RealizePair (Spacing)
variable (v : Inside p H f) (w : Spacing p)
include v w

theorem inc (a : StrictMono q) (b : StrictMono r) (t : q ∘ p = p ∘ r) (x : Set.range f) :
    shift M r b x.val ≤ (push v.toSeedHull (chart (Frame.ofInside v)) a x).val := by
  obtain ⟨u,rfl⟩ := (chart (Frame.ofInside v)).surjective x
  rw [along]
  change shift M _ _ (f u) ≤ f (v.act a u)
  rw [←v.lift_eq w b]
  exact v.elementary.mono.monotone (show v.act _ u ≤ v.act a u from
    ShiftOrder.all (v.blocks.lift_strict w b) a (lift_min (Frame.ofInside v) a t) _)

theorem all_equiv (a : StrictMono q) (b : StrictMono r) :
    (∀ x : Set.range f, (push v.toSeedHull (chart (Frame.ofInside v)) a x).val = shift M r b x.val) ↔
      q = Blocks.lift p r := by
  have h (x : Set.range f) : (push v.toSeedHull (chart (Frame.ofInside v)) (v.blocks.lift_strict w b) x).val =
      shift M r b x.val := by
    obtain ⟨u,rfl⟩ := (chart (Frame.ofInside v)).surjective x
    rw [along]
    exact v.lift_eq w b u
  simp only [←h,Subtype.val_injective.eq_iff,←funext_iff,faithful]

theorem point_slots (i : ℕ) :
    slots (point v.toSeedHull (chart (Frame.ofInside v)) i).val = {Blocks.floor p i} := by
  change slots (f (v.point i)) = _
  rw [v.supports w]
  change (slots (s i)).image _ = _
  rw [slots_seed,Finset.image_singleton]

theorem mapped_slots (a : StrictMono q) (x : H) :
    slots (push v.toSeedHull (chart (Frame.ofInside v)) a (old (Frame.ofInside v) x)).val =
      (slots x.val).image (Blocks.floor p ∘ q ∘ p) := by
  rw [old_at,along,←v.act_comp a v.blocks.mono]
  change slots (f _) = _
  rw [v.supports w]
  change (slots (shift M _ (a.comp v.blocks.mono) x.val)).image _ = _
  rw [slots_shift,Finset.image_image]

end Source

end Full

end LogicUnity.CrossRepo.JointPinsRoom

#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Source.above_old
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Source.lift_min
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Source.inc
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Source.all_equiv
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Source.point_slots
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Source.mapped_slots
