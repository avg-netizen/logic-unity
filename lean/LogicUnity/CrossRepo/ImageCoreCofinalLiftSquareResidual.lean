import LogicUnity.CrossRepo.ImageCoreCofinalLiftSquares

/-!
# The remaining generated diagrams at small upper gaps

At gaps of at most two there are just two remaining configurations:
a pivot occurring as a roof, which forces contact, or an arithmetic
square on five consecutive positions. Beyond two positions one still
needs an infinite gap, a true completion, or competing widths.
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


def LongTriple (reg : Reg Ω) (G : Finset Ω) :=
  ∃ x ∈ G, ∃ y ∈ G, ∃ z ∈ G, run reg y 2 < z ∧ Fact [x,y,z] 1

def SquareResidual (reg : Reg Ω) (G : Finset Ω) :=
  (Contact (leastPosCoreI reg) ∧ Overlap G) ∨ Square reg G ∨
    (LongTriple reg G ∧ (¬FiniteDiagram reg G ∨ HasCompletion G ∨ Competing reg G))

variable {reg : Reg Ω}

theorem long_iff : LongTriple reg G ↔ ¬UpperBound reg G 2 := by
  unfold LongTriple UpperBound
  push Not
  simp only [and_comm]

open ImageCoreEscapeBandAndSignedLimit
variable (reg : Reg Ω)
local notation "D" => leastPosCoreI reg
local notation "O" => botI reg

theorem Generated.square_residual (t : Generated reg D G) (v : ¬ClearLift D G) :
    SquareResidual reg G := by
  by_cases contact : Contact D ∧ Overlap G
  · exact .inl contact
  right
  by_cases short : UpperBound reg G 2
  · exact .inl (short.square
      (((t.two_gap_residual reg v).resolve_left contact).resolve_right (not_not.mpr short)))
  refine .inr ⟨long_iff.mpr short,?_⟩
  rcases t.needed reg v with l|l
  · exact .inl l
  exact .inr (l.resolve_left contact)

theorem square_test : CofinalSignedCopy reg D ↔
    ∀ G : Finset Ω, Generated reg D G → SquareResidual reg G → ∀ b < D,
      ∃ f, Copy O G f ∧ ∀ x ∈ G, b < f x ∧ f x < D := by
  rw [generated_iff_cofinal]
  refine ⟨fun t G h _ => t G h,?_⟩
  intro t G h b bd
  by_cases v : ClearLift D G
  · obtain ⟨f,_,c,r⟩ := v.lift ∅ (by simp) b bd
    exact ⟨f,copy_param c (botI_le reg _),r⟩
  exact t G h (h.square_residual reg v) b bd

theorem generated_square_loss (k : HighLoss D F G) (t : Generated reg D H) (sub : G ⊆ H) :
    SquareResidual reg H := by
  apply t.square_residual reg
  intro v
  apply v.lift.no_loss ((botI_lt_posStageOneI reg).trans_le (posStageOneI_le_leastPosCoreI reg))
    (F:=F)
  refine ⟨k.1,t.high,?_⟩
  intro f p l
  have u := Finset.union_subset_union (Finset.Subset.refl F) sub
  obtain ⟨zs,m,w,j⟩ := k.2.2 f (posCopy_mono_subset p u) (fun _ i => l _ (u i))
  exact ⟨zs,m,fun _ i => sub (w _ i),j⟩

theorem proper_limit_square_iff (lim : ∀ n, positive reg n < D) :
    D = leastCoreI reg ↔
    ∀ G : Finset Ω, Generated reg D G → SquareResidual reg G → ∀ b < D,
      ∃ f, Copy O G f ∧ ∀ x ∈ G, b < f x ∧ f x < D :=
  (proper_limit_eq_signed_iff reg lim).trans (square_test reg)


end LogicUnity.CrossRepo.ImageCoreCofinalLift

#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.Generated.square_residual
#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.square_test
#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.generated_square_loss
#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.proper_limit_square_iff

