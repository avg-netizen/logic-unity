import LogicUnity.CrossRepo.JointPinsCardinalAnyAction

/-!
# Interpolation on elements passes to interval indices

Once the left action reflects membership in the range and the
lower comparison can be interpolated on elements, these same two
properties hold for the actions on the indices. This provides all
hypotheses of the commuting inverse theorem.
-/
namespace LogicUnity.CrossRepo.JointPinsRoom.CardinalGap
open JointPins SubtleOmega TriplesMeasureSeeds CompletionLos DotBetweenSeedApplication
open FactLogic Cardinal
set_option linter.unusedSectionVars false
universe u v
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω] {M : NormalMeasure Ω}
local notation "I" => IterUlt M

local notation "s" => seed (M:=M)
namespace Ground
open Direct ImageCore

namespace AnySlot
open First
variable {H F G K : Set (IterUlt M)} {x y z u : IterUlt M} {p q r : ℕ → ℕ}
variable {α : Type u} {i j n : ℕ} {c : Cardinal.{u}}
local notation "δ" => Order.cof (Set.Iio (s 1))


local notation "O" => zero M
variable {a d t : IterUlt M} {k m : ℕ}

structure Comparison (n : ℕ) (p q r : ℕ → ℕ) : Prop extends Blocks p where
  src : Action (p n) q
  tgt : Action n r
  on_index : ∀ i, q (p i) = p (r i)


namespace Comparison
variable (v : Comparison n p q r)
local notation "P" => shift M p v.mono
local notation "Q" => shift M q v.src.mono
local notation "R" => shift M r v.tgt.mono

structure Smooth : Prop where
  reflects : ∀ x, Q x ∈ Set.range P → x ∈ Set.range P
  lower : ∀ x z, P z < Q x → ∃ w, P w ≤ x ∧ z < R w

theorem commute (x : I) : Q (P x) = P (R x) := by
  rw [←shift_comp,←shift_comp]
  exact (RealizePair.slot_agree _ _ _).mpr fun i _ => v.on_index i

theorem along (x : I) : v.src.act (P x) = P (v.tgt.act x) := by
  rw [Action.act,Action.act,v.commute,v.on_index,shift_start]

variable (b : v.Smooth (M:=M))

include b in
theorem reflects (e : v.src.act x ∈ Set.range P) : x ∈ Set.range P := by
  obtain ⟨z,t⟩ := e
  apply b.reflects
  refine ⟨first (r n) z,?_⟩
  rw [←shift_first,t,Action.act,v.on_index,start,head _ (below M _)]

include b in
theorem lower (l : P z < v.src.act x) : ∃ w, P w ≤ x ∧ z < v.tgt.act w := by
  rw [Action.act,v.on_index,start_bound,shift_first] at l
  obtain ⟨w,u,k⟩ := b.lower _ _ l
  exact ⟨w,u,(start_bound _ _ _).mpr k⟩

noncomputable def scale (b : v.Smooth (M:=M)) : Scale M p where
  toBlocks := v.toBlocks
  source := v.src.act
  target := v.tgt.act
  src := v.src.strict
  tgt := v.tgt.strict
  moves := fun _ => v.src.all
  jumps := fun _ => v.tgt.all
  high := fun _ _ => v.tgt.high
  commute := v.along
  preimage := fun _ => v.reflects b
  lower := fun _ _ => v.lower b

end Comparison
end AnySlot
end Ground

end LogicUnity.CrossRepo.JointPinsRoom.CardinalGap

#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.AnySlot.Comparison.commute
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.AnySlot.Comparison.along
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.AnySlot.Comparison.reflects
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.AnySlot.Comparison.lower
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.AnySlot.Comparison.scale
