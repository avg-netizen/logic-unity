import LogicUnity.CrossRepo.JointPinsCardinalAnyInduction

/-!
# Formula and row diagrams for one prescribed omission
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
variable {a b d t : IterUlt M} {k m : ℕ}

namespace Preserves

theorem signed (v : Preserves n p q) (a : First.Small F) :
    ∃ g : I → I, Function.LeftInverse g (shift M _ v.mono) ∧ DiagramOn F g ∧
      Square F g v.inc (skipAt_mono n) := by
  obtain ⟨H,_,⟨A⟩⟩ := atlas M
  obtain ⟨C,j⟩ := Atlas.Code.natural A
  have m : First.Small (C.support F) := C.size.trans_lt (max_lt (First.lower M) a)
  obtain ⟨g,e,l,d⟩ := v.inverse m
  exact ⟨C.change g,C.left j _ e,C.signed l,promote j _ _ d⟩

theorem frame (v : Preserves n p q) (a : First.Small H) (d : SeedHull H) :
    ∃ f : H → I, Full.Frame p H f ∧ ∀ x : H, f (d.act v.inc x) = omitSlot M n (f x) := by
  obtain ⟨g,e,t,k⟩ := v.signed a
  refine ⟨g ∘ Subtype.val,⟨d,v.toBlocks,?_,?_,fun x => e x.val⟩,fun x => k _ x.property⟩
  · intro φ x
    exact (t.formulas _ _ (fun i _ => (x i).property)).symm.trans (d.incl φ x)
  intro n x y
  exact (d.rows n x y).trans (t.rows _ _ _ (fun i _ => ⟨(x i).property,(y i).property⟩))

end Preserves
end AnySlot
end Ground

end LogicUnity.CrossRepo.JointPinsRoom.CardinalGap

#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.AnySlot.Preserves.signed
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.AnySlot.Preserves.frame
