import LogicUnity.CrossRepo.JointPinsPairReplies
import LogicUnity.CrossRepo.JointPinsPairAddresses

/-!
# Support at the gap and at every chosen answer

Every request point lies in the block just above the inner critical
point. Its chosen image depends on all three consecutive coordinates.
For an input in the old hull there is an exact formula for every slot.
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
local notation "K" => omitSlot M
open RealizePair (atSeed pair iterate)
local notation "Ft" => SubtleOmega.Fact


def changeAt (n i : ℕ) : Finset ℕ :=
  if i = n+1 then {n,n+1,n+2} else {dest n i}

theorem change_base (n i : ℕ) : deps (R n (P i)) = changeAt n i := by
  rw [base,changeAt]
  split
  · exact deps_D n
  exact deps_base _

theorem change_right (l : level i = n+1) :
    {n,n+1,n+2} ⊆ deps (R n i) := by
  rw [right l,deps_tag (right_pair l).1 (right_pair l).2,deps_base]
  have z := top i
  rw [l] at z
  intro a h
  simp only [Finset.mem_insert,Finset.mem_singleton,Finset.mem_union] at h ⊢
  rcases h with rfl|rfl|rfl <;> tauto

theorem has_top {x : I} (l : s n ≤ x) (r : x < s (n+1)) : n ∈ slots x := by
  by_contra e
  apply l.not_gt
  apply (RealizePair.slots_below _ _).mpr
  intro j v
  have h := (RealizePair.slots_below x _).mp r j v
  exact lt_of_le_of_ne (Nat.le_of_lt_succ h) (fun t => e (t ▸ v))

namespace Copy
variable (v : Copy H f)

theorem action_support (n : ℕ) (x : H) :
    slots (v.action n (f x)) = (slots x.val).biUnion fun i => deps (R n i) := by
  rw [v.carry,v.support]
  change (slots (shift M _ (strict n) x.val)).biUnion _ = _
  rw [slots_shift]
  ext j
  simp [Finset.mem_biUnion]

theorem old_support (n : ℕ) {x : I} (h : x ∈ H) :
    slots (v.action n x) = (slots x).biUnion (changeAt n) := by
  have a := v.action_support n (v.toSeedHull.act inc ⟨x,h⟩)
  rw [v.back] at a
  change slots (v.action n x) = (slots (shift M _ inc x)).biUnion _ at a
  rw [a,slots_shift]
  ext j
  simp [Finset.mem_biUnion,change_base]

theorem includes (n : ℕ) {x : I} (h : x ∈ Set.range f)
    (l : s (n+1) ≤ x) (r : x < s (n+2)) :
    {n,n+1,n+2} ⊆ slots (v.action n x) := by
  obtain ⟨x,rfl⟩ := h
  have a := has_top l r
  rw [v.support] at a
  obtain ⟨i,u,d⟩ := Finset.mem_biUnion.mp a
  have b := (RealizePair.slots_below _ _).mp r
  rw [v.support] at b
  have z := b (level i) (Finset.mem_biUnion.mpr ⟨i,u,top i⟩)
  have t : level i = n+1 := le_antisymm (Nat.le_of_lt_succ z) (below_top i _ d)
  rw [v.action_support]
  exact fun j m => Finset.mem_biUnion.mpr ⟨i,u,change_right t m⟩

theorem supports_gap (n : ℕ) : slots (v.action n (s (n+1))) = {n,n+1,n+2} := by
  rw [v.new,v.point_support,deps_D]

theorem split_at (n : ℕ) :
    let d := v.action n (s (n+1))
    v.action n d = K (n+2) d ∧ v.action n d < K (n+1) d ∧ K (n+1) d < K n d := by
  dsimp only
  rw [v.new,v.act_at,v.shift_at,v.shift_at,v.shift_at]
  have l := PairSlots.split n
  have z := v.elementary.mono.comp v.toSeedHull.point_strict
  exact ⟨congrArg (f ∘ v.point) l.1,z l.2.1,z l.2.2⟩

end Copy


end PairSlots

end LogicUnity.CrossRepo.JointPinsRoom

#print axioms LogicUnity.CrossRepo.JointPinsRoom.PairSlots.change_right
#print axioms LogicUnity.CrossRepo.JointPinsRoom.PairSlots.Copy.action_support
#print axioms LogicUnity.CrossRepo.JointPinsRoom.PairSlots.Copy.old_support
#print axioms LogicUnity.CrossRepo.JointPinsRoom.PairSlots.Copy.includes
#print axioms LogicUnity.CrossRepo.JointPinsRoom.PairSlots.Copy.supports_gap
#print axioms LogicUnity.CrossRepo.JointPinsRoom.PairSlots.Copy.split_at
