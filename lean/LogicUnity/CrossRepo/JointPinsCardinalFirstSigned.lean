import LogicUnity.CrossRepo.JointPinsCardinalFirstIntertwine

/-!
# Equivariant signed left inverses

The order recursion applies to all labels in a natural decomposition
of the tested points. Evaluation transfers both the inverse equation
and the equation for the first shift, now with the signed diagram.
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

namespace First
variable {H F G K : Set (IterUlt M)} {x y z u : IterUlt M} {p q r : ℕ → ℕ}
variable {α : Type u} {i j n : ℕ} {c : Cardinal.{u}}
local notation "δ" => Order.cof (Set.Iio (s 1))
local notation "R" => up M

namespace Axis
variable (v : Axis p q)
local notation "P" => shift M p v.mono
local notation "Q" => shift M q v.inc


theorem signed (a : Small F) :
    ∃ g : I → I, Function.LeftInverse g P ∧ DiagramOn F g ∧
      ∀ x ∈ F, g (Q x) = R (g x) := by
  obtain ⟨H,_,⟨A⟩⟩ := atlas M
  obtain ⟨C,n⟩ := Atlas.Code.natural A
  have m : Small (C.support F) := C.size.trans_lt (max_lt (lower M) a)
  obtain ⟨g,e,l,j,_⟩ := v.inverse m
  exact ⟨C.change g,C.left n _ e,C.signed l,promote n v.inc succ_strict j⟩

theorem frame (a : Small H) (d : SeedHull H) :
    ∃ f : H → I, Full.Frame p H f ∧ ∀ x : H, f (d.act v.inc x) = R (f x) := by
  obtain ⟨g,e,t,k⟩ := v.signed a
  refine ⟨g ∘ Subtype.val,⟨d,v.toBlocks,?_,?_,fun x => e x.val⟩,fun x => k _ x.property⟩
  · intro φ x
    exact (t.formulas _ _ (fun i _ => (x i).property)).symm.trans (d.incl φ x)
  intro n x y
  exact (d.rows n x y).trans (t.rows _ _ _ (fun i _ => ⟨(x i).property,(y i).property⟩))

end Axis
end First
end Ground

end LogicUnity.CrossRepo.JointPinsRoom.CardinalGap

#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.First.Axis.signed
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.First.Axis.frame
