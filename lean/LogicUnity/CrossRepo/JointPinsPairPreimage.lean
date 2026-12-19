import LogicUnity.CrossRepo.JointPinsPairCopy

/-!
# Exact least support and invariance in both directions

A base coordinate occurs in the compressed value precisely when it
occurs in the dependencies of at least one original support slot.
Thus every shift preimage of a point in the copy stays in the copy.
-/
namespace LogicUnity.CrossRepo.JointPinsRoom
open JointPins SubtleOmega TriplesMeasureSeeds CompletionLos DotBetweenSeedApplication
open FactLogic
set_option linter.unusedSectionVars false
universe u v
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω] {M : NormalMeasure Ω}
open Cardinal
local notation "I" => IterUlt M
namespace PairSlots
variable {H : Set (IterUlt M)} {q r : ℕ → ℕ} {i n a b : ℕ}
variable {g : Ω → Ω → Ω → Ω} {t : ℕ → Ω}
local notation "s" => seed (M:=M)
variable {f : H → IterUlt M}
open RealizePair (slots slots_seed slots_shift slot_agree range_iff)


namespace Copy
variable (v : Copy H f)
include v

theorem support (x : H) : slots (f x) = (slots x.val).biUnion deps := by
  ext n
  have e := v.deps_agree (skipAt_mono n) (skipAt_mono (n+1)) x
  rw [slot_agree] at e
  simp only [skipAt_test] at e
  apply not_iff_not.mp
  rw [Finset.mem_biUnion]
  constructor
  · rintro h ⟨i,b,g⟩
    exact e.mp (fun j l u => h (u ▸ l)) i b n g rfl
  intro h b
  exact e.mpr (fun i m j w t => h ⟨i,m,t ▸ w⟩) n b rfl

theorem point_support (i : ℕ) : slots (f (v.point i)) = deps i := by
  rw [v.support]
  change (slots (s _)).biUnion _ = _
  rw [slots_seed,Finset.singleton_biUnion]

theorem range (u : StrictMono q) (x : H) :
    f x ∈ Set.range (shift M _ u) ↔ x.val ∈ Set.range (shift M _ (lift_strict u)) := by
  rw [range_iff,range_iff,v.support]
  constructor
  · exact fun h i m => (lift_range u i).mpr fun j w =>
      h j (Finset.mem_biUnion.mpr ⟨i,m,w⟩)
  intro h j l
  obtain ⟨i,m,w⟩ := Finset.mem_biUnion.mp l
  exact (lift_range u i).mp (h _ m) j w

theorem preimage (u : StrictMono q) (z : I) :
    shift M _ u z ∈ Set.range f ↔ z ∈ Set.range f := by
  refine ⟨?_,fun h => v.shifts u h⟩
  rintro ⟨x,e⟩
  obtain ⟨y,t⟩ := (v.range u x).mp ⟨z,e.symm⟩
  have b : y ∈ H := v.reflects (lift_strict u) _ (t.symm ▸ x.property)
  have d : v.toSeedHull.act (lift_strict u) ⟨y,b⟩ = x := Subtype.ext t
  refine ⟨⟨y,b⟩,(shift_strictMono M _ u).injective ?_⟩
  rw [←v.along u,d,e]

theorem lower_point {n i : ℕ} (l : i < P n) : f (v.point i) < s n := by
  rw [←v.seed_at n]
  exact v.elementary.mono (v.toSeedHull.point_strict l)

theorem above_old (x : I) (hx : x ∈ H) {n : ℕ} (l : x < s (n+1)) {i : ℕ} (b : P n < i) :
    x < f (v.point i) := by
  have m : shift M P inc x < s i := by
    rw [RealizePair.slots_below,slots_shift]
    intro k h
    obtain ⟨j,g,rfl⟩ := Finset.mem_image.mp h
    exact (inc.monotone (Nat.le_of_lt_succ ((RealizePair.slots_below _ _).mp l j g))).trans_lt b
  exact (v.back ⟨x,hx⟩).symm.trans_lt
    (v.elementary.mono (show v.toSeedHull.act inc ⟨x,hx⟩ < v.point i from m))

end Copy


end PairSlots

end LogicUnity.CrossRepo.JointPinsRoom

#print axioms LogicUnity.CrossRepo.JointPinsRoom.PairSlots.Copy.support
#print axioms LogicUnity.CrossRepo.JointPinsRoom.PairSlots.Copy.point_support
#print axioms LogicUnity.CrossRepo.JointPinsRoom.PairSlots.Copy.range
#print axioms LogicUnity.CrossRepo.JointPinsRoom.PairSlots.Copy.preimage
#print axioms LogicUnity.CrossRepo.JointPinsRoom.PairSlots.Copy.lower_point
#print axioms LogicUnity.CrossRepo.JointPinsRoom.PairSlots.Copy.above_old
