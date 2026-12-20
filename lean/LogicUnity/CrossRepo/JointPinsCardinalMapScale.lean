import LogicUnity.CrossRepo.JointPinsCardinalMapMotion

/-!
# First-position motion by the same high block recursion
-/
namespace LogicUnity.CrossRepo.JointPinsRoom.CardinalGap
open JointPins SubtleOmega TriplesMeasureSeeds CompletionLos DotBetweenSeedApplication
open FactLogic Cardinal
set_option linter.unusedSectionVars false
universe u v w
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω] {M : NormalMeasure Ω}
local notation "I" => IterUlt M
local notation "δ" => Order.cof (Set.Iio (seed (M:=M) 1))

namespace Ground
open Direct ImageCore
namespace Segment
open LogicUnity.TrackA LaverFBridge AppRibbonCopy
open RealizeAbstractTables LaverDoughertyJech AppDyadicCritical RealizeLaverLists
open RealizeClosedShifts RealizeQiSource




namespace SingleMap
open First
variable {L : Leveled} {n i j : ℕ} {p q r f g : ℕ → ℕ}
variable {F H : Set (IterUlt M)} {x y z : IterUlt M}
local notation "σ" => seed (M:=M)

open AnySlot
local notation "O" => AnySlot.zero M

variable (a : Blocks p) (u : Motion 0 q) (v : Motion 0 r)
variable (s : ∀ i, q (p i) = p (r i)) (m : Smooth M a u.mono v.mono)
local notation "P" => shift M p a.mono
local notation "Q" => shift M q u.mono
local notation "R" => shift M r v.mono

include a s in
theorem base_zero : q 0 = p (r 0) := by simpa [a.zero] using s 0

include s in
theorem move_index (x : I) : u.act (P x) = P (v.act x) := by
  rw [Motion.act,Motion.act,commute a u.mono v.mono s,base_zero a s,shift_start]

include s m in
theorem reflects (y : u.act x ∈ Set.range P) : x ∈ Set.range P := by
  obtain ⟨z,t⟩ := y
  apply m.reflects
  refine ⟨AnySlot.first (r 0) z,?_⟩
  rw [←shift_first,t,Motion.act,base_zero a s,start,AnySlot.head _ (below M _)]

include s m in
theorem interpolate (l : P z < u.act x) : ∃ w, P w ≤ x ∧ z < v.act w := by
  rw [Motion.act,base_zero a s,start_bound,shift_first] at l
  obtain ⟨w,y,k⟩ := m.lower _ _ l
  exact ⟨w,y,(start_bound _ _ _).mpr k⟩

noncomputable def scale : Scale M p where
  toBlocks := a
  source := u.act
  target := v.act
  src := u.strict
  tgt := v.strict
  moves := fun _ => u.all
  jumps := fun _ => v.all
  high := fun _ _ => v.high
  commute := move_index a u v s
  preimage := fun _ => reflects a u v s m
  lower := fun _ _ => interpolate a u v s m

end SingleMap

end Segment
end Ground

end LogicUnity.CrossRepo.JointPinsRoom.CardinalGap

#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Segment.SingleMap.base_zero
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Segment.SingleMap.move_index
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Segment.SingleMap.reflects
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Segment.SingleMap.interpolate
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Segment.SingleMap.scale
