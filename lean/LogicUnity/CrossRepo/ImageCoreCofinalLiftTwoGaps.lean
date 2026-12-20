import LogicUnity.CrossRepo.ImageCoreCofinalLiftOffsetCopies

/-!
# All diagrams of upper gap at most two without overlap or completion

The width comparison at the second position is automatically nested
on the free entries. Stretching those positions therefore removes all
competition between different heads. At the same time every earlier
position retains its exact index.
-/
namespace LogicUnity.CrossRepo.ImageCoreCofinalLift

open SubtleOmega SubtleReflection ReflectionCompletion
open ImageCore ImageCoreStageOne ImageCoreNoCrossingCollapse
open ImageCorePosCollapseAndTruncation ImageCoreBlocks
open ImageCoreStoppedComponentsAndJumpRoot ImageCoreJumpThresholdAndReachCut

universe u
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω]
variable {a b c d e z p q r x y : Ω} {xs ys zs us : List Ω} {l n m : ℕ}
variable {A F G L R H : Finset Ω} {f g h k : Ω → Ω}


def UpperBound (reg : Reg Ω) (G : Finset Ω) (n : ℕ) :=
  ∀ x ∈ G, ∀ y ∈ G, ∀ z ∈ G, Fact [x,y,z] 1 → z ≤ run reg y n

variable {reg : Reg Ω} {B : Ω → Ω} {i : Ω → ℕ}

theorem UpperBound.finite (t : UpperBound reg G n) : FiniteDiagram reg G :=
  fun _ u _ v _ l p => (t _ u _ v _ l p).trans_lt (run_lt_crest reg _ _)

theorem UpperBound.offsets (t : UpperBound reg G n) (s : FreeRuns reg G B i) :
    ∀ x ∈ G, i x ≤ n := by
  intro x j
  rcases (s.le j).lt_or_eq with l|l
  · obtain ⟨y,k,p⟩ := s.edge j rfl l
    exact (run_strict reg (B x)).le_iff_le.mp ((s.run_eq _ j).le.trans
      (t _ k _ (s.mem _ j) _ j p))
  rw [(s.zero j).mpr l]
  exact Nat.zero_le _

variable (reg : Reg Ω)
local notation "D" => leastPosCoreI reg
local notation "O" => botI reg

theorem Generated.two_gap (t : Generated reg D G) (b : UpperBound reg G 2)
    (o : ¬Overlap G) (p : ¬HasCompletion G) : ClearLift D G := by
  obtain ⟨B,i,s⟩ := free_runs b.finite o
  exact s.top_lift t (b.offsets s) (s.filled_one t (separates_D reg))
    (t.nested_one (separates_D reg) s) p

theorem Generated.two_gap_signed (t : Generated reg D G) (m : UpperBound reg G 2)
    (o : ¬Overlap G) (p : ¬HasCompletion G) (v : b < D) :
    ∃ f, Copy O G f ∧ ∀ x ∈ G, b < f x ∧ f x < D := by
  obtain ⟨f,_,c,l⟩ := (t.two_gap reg m o p).lift ∅ (by simp) b v
  exact ⟨f,copy_param c (botI_le reg _),l⟩

theorem Generated.two_gap_residual (t : Generated reg D G) (v : ¬ClearLift D G) :
    (Contact D ∧ Overlap G) ∨ HasCompletion G ∨ ¬ UpperBound reg G 2 := by
  by_contra! h
  have o : ¬Overlap G := fun p => h.1 (t.overlap_contact reg h.2.2.finite p) p
  exact v (t.two_gap reg h.2.2 o h.2.1)


end LogicUnity.CrossRepo.ImageCoreCofinalLift

#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.Generated.two_gap
#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.Generated.two_gap_signed
#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.Generated.two_gap_residual

