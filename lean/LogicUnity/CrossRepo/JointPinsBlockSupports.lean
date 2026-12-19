import LogicUnity.CrossRepo.JointPinsBlockLifts
import LogicUnity.CrossRepo.RealizeChartRange

/-!
# The least old support is the image of the least new support

Testing agreement at a single block is possible with two increasing
maps that disagree at just one old index.
-/
namespace LogicUnity.CrossRepo.JointPinsRoom
open JointPins SubtleOmega TriplesMeasureSeeds CompletionLos DotBetweenSeedApplication
open FactLogic
set_option linter.unusedSectionVars false
universe u v
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω] {M : NormalMeasure Ω}
open Cardinal
local notation "I" => IterUlt M
variable {p : ℕ → ℕ}
open ImageMover
variable {H : Set (IterUlt M)} {q r : ℕ → ℕ}
local notation "s" => seed (M:=M)
open RealizePair
variable {f : H → IterUlt M}

def skipAt (n i : ℕ) := if i < n then i else i+1

theorem skipAt_mono (n : ℕ) : StrictMono (skipAt n) := by
  intro i j l
  unfold skipAt
  split_ifs <;> omega

theorem skipAt_test (n i : ℕ) : skipAt n i = skipAt (n+1) i ↔ i ≠ n := by
  unfold skipAt
  split_ifs <;> omega

namespace Inside
variable (v : Inside p H f) (w : Spacing p)
include v

theorem agree (a : StrictMono q) (b : StrictMono r) (x : H) :
    f (v.toSeedHull.act a x) = f (v.toSeedHull.act b x) ↔
      ∀ i ∈ slots x.val, q i = r i := by
  rw [v.elementary.mono.injective.eq_iff,←Subtype.val_injective.eq_iff]
  exact slot_agree a b x.val

include w

theorem agrees_lift (a : StrictMono q) (b : StrictMono r) (x : H) :
    f (v.toSeedHull.act a x) = shift M r b (f x) ↔
      ∀ i ∈ slots x.val, q i = Blocks.lift p r i := by
  rw [←v.lift_eq w b]
  exact v.agree _ _ _

theorem block_test (a : StrictMono q) (b : StrictMono r) (x : H) :
    shift M q a (f x) = shift M r b (f x) ↔
      ∀ i ∈ slots x.val, q (Blocks.floor p i) = r (Blocks.floor p i) := by
  rw [←v.lift_eq w a,←v.lift_eq w b,v.agree]
  exact forall₂_congr fun i _ => by
    unfold Blocks.lift
    rw [Nat.add_right_cancel_iff,v.blocks.mono.injective.eq_iff]

theorem supports (x : H) : slots (f x) = (slots x.val).image (Blocks.floor p) := by
  ext n
  have b := v.block_test w (skipAt_mono n) (skipAt_mono (n+1)) x
  rw [slot_agree] at b
  simp only [skipAt_test] at b
  apply not_iff_not.mp
  rw [Finset.mem_image]
  constructor
  · rintro h ⟨i,m,e⟩
    exact b.mp (fun j t z => h (z ▸ t)) i m e
  exact fun h l => b.mpr (fun i m e => h ⟨i,m,e⟩) n l rfl

theorem in_range (a : StrictMono q) (x : H) :
    f x ∈ Set.range (shift M q a) ↔ ∀ i ∈ slots x.val, Blocks.floor p i ∈ Set.range q := by
  rw [range_iff a,v.supports w]
  constructor
  · exact fun j i m => j _ (Finset.mem_image_of_mem _ m)
  intro h j k
  obtain ⟨i,m,rfl⟩ := Finset.mem_image.mp k
  exact h i m

theorem avoids_first (x : H) (u : f x ∈ Set.range (kShift M)) :
    ∀ i ∈ slots x.val, Blocks.floor p i ≠ 1 := by
  intro i m l
  obtain ⟨j,e⟩ := (v.in_range w skipSecond_strict x).mp u i m
  rw [l] at e
  cases j <;> simp [skipSecond] at e

end Inside


end LogicUnity.CrossRepo.JointPinsRoom

#print axioms LogicUnity.CrossRepo.JointPinsRoom.skipAt_test
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Inside.agrees_lift
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Inside.block_test
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Inside.supports
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Inside.in_range
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Inside.avoids_first
