import LogicUnity.CrossRepo.JointPinsCardinalDiagonalTests

/-!
# A partition theorem without a size restriction

The obstruction persists through any prescribed coloring with fewer
than the second gap number of colors. A monochromatic family with
one fixed syntax and sign realizes every finite pattern on one
measure-one set, even after the removal of any prescribed smaller
number of traces. The set and syntax may depend on that number.
-/
namespace LogicUnity.CrossRepo.JointPinsRoom.CardinalGap
open JointPins SubtleOmega TriplesMeasureSeeds CompletionLos DotBetweenSeedApplication
open FactLogic Cardinal
set_option linter.unusedSectionVars false
universe u v
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω] {M : NormalMeasure Ω}
local notation "I" => IterUlt M

namespace Traces
variable {α : Type u} {F : Set (IterUlt M)} {G : Ω → Ω → IterUlt M → IterUlt M}

def cells (G : Ω → Ω → I → I) (R : Finset F → Set Ω)
    (C : Finset F → Syntax → α) (i : α) (P : Syntax) :=
  {S | ∃ B, C B P = i ∧ cell G R B P = S}

theorem partition_cells (n : ¬ Signed F) (inv : Returns G)
    (v : ∀ B : Finset F, active G B ∈ M.U)
    (R : Finset F → Set Ω) (w : ∀ B, R B ∈ M.U)
    (C : Finset F → Syntax → α) (m : #α < gapSize M 2)
    {c : Cardinal.{u}} (b : c < gapSize M 2) :
    ∃ i P, ∃ H ∈ M.U, Many c (cells G R C i P) H := by
  let J := α × ULift.{u} Syntax
  let A (j : J) := cells G R C j.1 j.2.down
  have l : #J < gapSize M 2 := by
    have t : #(ULift.{u} Syntax) ≤ max ℵ₀ (#α) := mk_le_aleph0.trans (le_max_left _ _)
    simp only [J,mk_prod,lift_id]
    exact (mul_le_of_le (le_max_left _ _) (le_max_right _ _) t).trans_lt
      (max_lt (Tuple.large_gap M) m)
  have u : ∀ j, ∀ T ∈ A j, T ∈ M.U := by
    rintro j _ ⟨B,_,rfl⟩
    exact cell_large G R B _
  have r : ¬ Hits M 2 (⋃ j, A j) := by
    rintro ⟨y,t,h,a⟩
    refine n (by_cells inv v R w ⟨y,t,h,?_⟩)
    rintro _ ⟨B,P,rfl⟩
    exact a _ (Set.mem_iUnion.mpr ⟨(C B P,⟨P⟩),B,rfl,rfl⟩)
  obtain ⟨j,h⟩ := gap_partition A l u r b
  exact ⟨j.1,j.2.down,h⟩

theorem robust {A : Set (Set Ω)} {H : Set Ω} {c : Cardinal.{u}}
    (p : Many c A H) {E : Set (Set Ω)} (e : #E ≤ c) :
    Shatters (A \ E) H := by
  intro L l u w m
  have q : ¬ witnesses A L w ⊆ E := fun t =>
    (p L l u w m).not_ge ((mk_le_mk_of_subset t).trans e)
  obtain ⟨T,⟨h,j⟩,t⟩ := Set.not_subset.mp q
  exact ⟨T,⟨h,t⟩,j⟩

theorem signed_partition (n : ¬ Signed F) :
    ∃ G : Ω → Ω → I → I, Returns G ∧ (∀ B : Finset F, active G B ∈ M.U) ∧
      ∀ R : Finset F → Set Ω, (∀ B, R B ∈ M.U) →
      ∀ (α : Type u) (C : Finset F → Syntax → α), #α < gapSize M 2 →
      ∀ c < gapSize M 2, ∃ i P, ∃ H ∈ M.U,
        ∀ E : Set (Set Ω), #E ≤ c → Shatters (cells G R C i P \ E) H := by
  obtain ⟨G,t,v⟩ := coordinate_returns M
  refine ⟨fun _ => G,fun _ => t,good_rows v,fun R w α C m c b => ?_⟩
  obtain ⟨i,P,H,h,p⟩ := partition_cells n (G:=fun _ => G)
    (fun _ => t) (good_rows v) R w C m b
  exact ⟨i,P,H,h,fun _ e => robust p e⟩

end Traces

end LogicUnity.CrossRepo.JointPinsRoom.CardinalGap

#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Traces.partition_cells
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Traces.robust
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Traces.signed_partition
