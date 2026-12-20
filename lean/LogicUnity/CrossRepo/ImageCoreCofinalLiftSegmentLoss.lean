import LogicUnity.CrossRepo.ImageCoreCofinalLiftCompetingWidths

/-!
# Three residual cases for the cofinal signed copy problem

The universally quantified test can be confined to generated sets
with an infinite upper gap, a pivot a finite distance after an earlier
label, or two heads competing at the same pivot. The last case carries
a further positive demand on the shorter head. The test and its
reduction use the actual relation throughout.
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


def InteriorPivot (reg : Reg Ω) (G : Finset Ω) : Prop :=
  ∃ x ∈ G, ∃ y ∈ G, ∃ z ∈ G, Fact [x,y,z] 1 ∧ ∃ p ∈ G, p < y ∧ y < crest reg p

def SegmentObstacle (reg : Reg Ω) (G : Finset Ω) : Prop :=
  ¬ FiniteDiagram reg G ∨ InteriorPivot reg G ∨ Competing reg G

variable {reg : Reg Ω} {B : Ω → Ω} {i : Ω → ℕ}

theorem Segments.starts (s : Segments reg G n B i) (v : FiniteDiagram reg G)
    (w : ¬ InteriorPivot reg G) : Starts G B := by
  intro x j y k z l h
  have ey : B y = y := (s.base_le k).eq_of_not_lt fun e =>
    w ⟨x,j,y,k,z,l,h,B y,s.mem _ k,e,(s.run_eq _ k).symm.trans_lt (run_lt_crest reg _ _)⟩
  exact ⟨ey,(s.same k l (triple_shape h).2.le (v _ j _ k _ l h)).symm.trans ey⟩

theorem Generated.segment_forest (t : Generated reg d G) (sep : Separates d Set.univ)
    (v : ¬SegmentObstacle reg G) :
    ∃ n B i w, SegmentForest reg G n B i w Desc := by
  obtain ⟨n,B,i,s⟩ := segments reg G
  have h := s.starts (of_not_not (fun k => v (.inl k))) (fun k => v (.inr (.inl k)))
  exact ⟨n,B,i,s.forest_iff.mpr ⟨h,fun _ j _ k _ l e =>
    v (.inr (.inr (t.competing s h sep j k l e)))⟩⟩

open ImageCoreEscapeBandAndSignedLimit
variable (reg : Reg Ω)
local notation "D" => leastPosCoreI reg
local notation "O" => botI reg

theorem segment_test : CofinalSignedCopy reg D ↔
    ∀ G : Finset Ω, Generated reg D G → SegmentObstacle reg G → ∀ b < D,
      ∃ f, Copy O G f ∧ ∀ x ∈ G, b < f x ∧ f x < D := by
  rw [generated_iff_cofinal]
  refine ⟨fun t G h _ => t G h,?_⟩
  intro t G h b bd
  by_cases v : SegmentObstacle reg G
  · exact t _ h v b bd
  obtain ⟨_,_,_,_,s⟩ := h.segment_forest (separates_D reg) v
  obtain ⟨f,c,_,u⟩ := s.signed h.high bd
  exact ⟨f,c,u⟩

theorem generated_segment_loss (k : HighLoss D F G) (t : Generated reg D H) (sub : G ⊆ H) :
    SegmentObstacle reg H := by
  by_contra v
  obtain ⟨_,_,_,_,s⟩ := t.segment_forest (separates_D reg) v
  apply s.no_loss (F:=F)
  refine ⟨k.1,t.high,?_⟩
  intro f p l
  have u := Finset.union_subset_union (Finset.Subset.refl F) sub
  obtain ⟨zs,m,w,j⟩ := k.2.2 f (posCopy_mono_subset p u) (fun _ i => l _ (u i))
  exact ⟨zs,m,fun _ i => sub (w _ i),j⟩


end LogicUnity.CrossRepo.ImageCoreCofinalLift

#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.Generated.segment_forest
#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.segment_test
#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.generated_segment_loss

