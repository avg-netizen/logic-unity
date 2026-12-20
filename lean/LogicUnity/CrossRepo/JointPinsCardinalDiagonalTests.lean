import LogicUnity.CrossRepo.JointPinsCardinalPartitions

/-!
# Diagonal tests with a fixed sign

The set for a finite piece and a signed formula or row asks for
agreement on the selected earlier coordinates. A common witness
in gap two suffices for the whole diagram, with no size bound.
The return at a column can depend on the row as well.
-/
namespace LogicUnity.CrossRepo.JointPinsRoom.CardinalGap
open JointPins SubtleOmega TriplesMeasureSeeds CompletionLos DotBetweenSeedApplication
open FactLogic Cardinal
set_option linter.unusedSectionVars false
universe u v
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω] {M : NormalMeasure Ω}
local notation "I" => IterUlt M

namespace Traces

theorem lift_countable {α : Type v} [Countable α] [Nonempty α] {p : I} (A : α → Set Ω)
    (h : ∀ i, MemLift M (A i) p) : MemLift M {b | ∀ i, b ∈ A i} p := by
  rw [←rep_spec p] at h ⊢
  exact prodMem_countable (fun i => {xs | (rep p).fn xs ∈ A i}) h

variable {F : Set (IterUlt M)} {G : Ω → Ω → IterUlt M → IterUlt M}

def active (G : Ω → Ω → I → I) (B : Finset F) :=
  {a | {b | DiagramOn (part B) (array G a b)} ∈ M.U}

def cell (G : Ω → Ω → I → I) (R : Finset F → Set Ω)
    (B : Finset F) (P : Syntax) :=
  {b | ∀ a < b, a ∈ R B ∩ active G B →
    ∀ T ∈ sections (part B) (array G a) P, b ∈ T}

theorem cell_large (G : Ω → Ω → I → I) (R : Finset F → Set Ω)
    (B : Finset F) (P : Syntax) : cell G R B P ∈ M.U := by
  let A (a : Ω) := {b | a ∈ R B ∩ active G B →
    ∀ T ∈ sections (part B) (array G a) P, b ∈ T}
  refine M.diag A (fun a => ?_)
  by_cases h : a ∈ R B ∩ active G B
  · refine Filter.mem_of_superset h.2 fun b q _ T w => ?_
    rcases P with ⟨φ|n,s⟩
    · obtain ⟨x,u,_,rfl⟩ := w
      exact DiagramOn.formulas q φ x u
    obtain ⟨x,y,u,_,rfl⟩ := w
    exact DiagramOn.rows q n x y u
  exact Filter.mem_of_superset Filter.univ_mem fun _ _ k => (h k).elim

theorem cell_agrees (R : Finset F → Set Ω) (B : Finset F) {a b : Ω}
    (u : a ∈ R B ∩ active G B) (l : a < b) (h : ∀ P, b ∈ cell G R B P) :
    DiagramOn (part B) (array G a b) := by
  classical
  constructor
  · intro φ x m
    exact h (.inl φ,decide (Sat φ x)) a l u _ ⟨x,m,decide_eq_true_eq.symm.to_iff,rfl⟩
  intro n x y m
  exact h (.inr n,decide (E n x y)) a l u _ ⟨x,y,m,decide_eq_true_eq.symm.to_iff,rfl⟩

theorem by_cells (inv : Returns G) (v : ∀ B : Finset F, active G B ∈ M.U)
    (R : Finset F → Set Ω) (w : ∀ B, R B ∈ M.U)
    (h : Hits M 2 {S | ∃ B P, cell G R B P = S}) : Signed F := by
  classical
  let T (B : Finset F) := {b | ∀ P, b ∈ cell G R B P}
  have hit : Hits M 2 (Set.range T) := by
    obtain ⟨y,l,t,q⟩ := h
    refine ⟨y,l,t,?_⟩
    rintro _ ⟨B,rfl⟩
    exact lift_countable (cell G R B) (fun P => q _ ⟨B,P,rfl⟩)
  have step (A : Set (Set Ω)) (_ : A ⊆ Set.range T) (hit : Hits M 0 A) :
      ∃ g, Function.LeftInverse g (kShift M) ∧ ∀ B, T B ∈ A → DiagramOn (part B) g := by
    obtain ⟨p,u,t⟩ := hits_zero.mp hit
    let J (a : Ω) := array G a (p a)
    choose g e using fun x => assemble fun a => J a x
    refine ⟨g,?_,fun B m => (slice_iff J e).mpr ?_⟩
    · intro z
      apply slice_eq_iff.mpr
      refine Filter.mem_of_superset (M.U.inter_mem (e (kShift M z)) (slice_k z)) ?_
      rintro a ⟨l,q⟩
      exact (Eq.trans l (congrArg (G a (p a)) q)).trans (inv _ _ (slice z a))
    intro L q
    refine Filter.mem_of_superset (M.U.inter_mem (M.U.inter_mem u (t _ m))
      (M.U.inter_mem (w B) (v B))) ?_
    rintro a ⟨⟨l,k⟩,r⟩
    exact (cell_agrees R B r l k).restrict q
  obtain ⟨r,u,d⟩ := promote T part hit step
  refine ⟨r,from_finite ?_,fun z => (u z).trans (Direct.two M z)⟩
  intro B m
  let L := B.attach.image (fun x => (⟨x.val,m x.property⟩ : F))
  refine (d L (Set.mem_range_self L)).restrict ?_
  intro x p
  exact ⟨⟨x,m p⟩,Finset.mem_image.mpr ⟨⟨x,p⟩,Finset.mem_attach _ _,rfl⟩,rfl⟩

end Traces

end LogicUnity.CrossRepo.JointPinsRoom.CardinalGap

#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Traces.lift_countable
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Traces.cell_large
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Traces.cell_agrees
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Traces.by_cells
