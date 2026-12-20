import LogicUnity.CrossRepo.JointPinsCardinalLayerReduction

/-!
# Simultaneous finite diagrams under a prescribed shift

At each level one map must satisfy the diagrams on all the specified
pieces. Peeling off a coordinate changes the equation on the entire
old range. A correction there fixes it everywhere and preserves
every prescribed value almost everywhere.
-/
namespace LogicUnity.CrossRepo.JointPinsRoom.CardinalGap
open JointPins SubtleOmega TriplesMeasureSeeds CompletionLos DotBetweenSeedApplication
open FactLogic Cardinal
set_option linter.unusedSectionVars false
universe u v
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω] {M : NormalMeasure Ω}
local notation "I" => IterUlt M

local notation "s" => seed (M:=M)
namespace Families
open Traces.Layer (On number)

variable {n : ℕ} {f : IterUlt M → IterUlt M} {A : Set (Finset (IterUlt M))}

def Fits (n : ℕ) (A : Set (Finset I)) :=
  ∃ f : I → I, (∀ z, f (kShift M z) = Direct.advance M n z) ∧
    ∀ B ∈ A, DiagramOn (B : Set I) f

theorem step (M : NormalMeasure Ω) (n : ℕ) (z : IterUlt M) :
    Direct.advance M (n+1) z = up M (Direct.advance M n z) := by
  rw [up,Direct.advance,Direct.advance,←shift_comp]
  rfl

theorem corrected (v : ∀ z, f (kShift M z) = Direct.advance M (n+1) z) :
    ∃ g : Ω → I → I, (∀ a z, g a (kShift M z) = Direct.advance M n z) ∧
      ∀ p, {a | slice (f p) a = g a p} ∈ M.U := by
  classical
  haveI : Nonempty I := ⟨s 0⟩
  let g (a : Ω) (p : I) := if p ∈ Set.range (kShift M) then
    Direct.advance M n (Function.invFun (kShift M) p) else slice (f p) a
  have h (a : Ω) (z : I) : g a (kShift M z) = Direct.advance M n z := by
    exact (if_pos (Set.mem_range_self (f:=kShift M) z)).trans (congrArg (Direct.advance M n)
      (Function.leftInverse_invFun (skip_mover M).mono.injective z))
  refine ⟨g,h,fun p => ?_⟩
  by_cases t : p ∈ Set.range (kShift M)
  · obtain ⟨z,rfl⟩ := t
    simp only [h,v,step]
    exact slice_up _
  exact Filter.mem_of_superset Filter.univ_mem fun _ _ => (if_neg t).symm

theorem next_iff : Fits (n+1) A ↔
    ∃ B : Ω → Set (Finset I), (∀ a, Fits n (B a)) ∧
      ∀ X ∈ A, {a | X ∈ B a} ∈ M.U := by
  constructor
  · rintro ⟨f,t,h⟩
    obtain ⟨g,u,w⟩ := corrected t
    let B (a : Ω) := {X : Finset I | DiagramOn (X : Set I) (g a)}
    exact ⟨B,fun a => ⟨g a,u a,fun _ m => m⟩,fun X m =>
      (slice_iff g w).mp (h X m) X Set.Subset.rfl⟩
  rintro ⟨B,d,u⟩
  choose g h v using d
  choose f w using fun p => assemble fun a => g a p
  refine ⟨f,fun z => ?_,fun X m => (slice_iff g w).mpr ?_⟩
  · rw [step]
    apply slice_eq_iff.mpr
    refine Filter.mem_of_superset (M.U.inter_mem (w (kShift M z)) (slice_up (Direct.advance M n z))) ?_
    rintro a ⟨l,r⟩
    exact (Eq.trans l (h a z)).trans (Eq.symm r)
  intro Y e
  exact Filter.mem_of_superset (u X m) fun a l => (v a X l).restrict e

end Families

end LogicUnity.CrossRepo.JointPinsRoom.CardinalGap

#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Families.corrected
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Families.next_iff
