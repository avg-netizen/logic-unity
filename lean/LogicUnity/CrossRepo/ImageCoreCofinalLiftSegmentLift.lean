import LogicUnity.CrossRepo.ImageCoreCofinalLiftSegmentForests

/-!
# Full signed copies for weighted segment forests

For any finite ordered forest, vertex bounds can be assigned
independently. Its successor diagram has a signed copy arbitrarily
late below D. All successor distances are retained, as are positive
terminal tests over prescribed lower parameters.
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


variable {reg : Reg Ω} {P : Ω → Ω → Prop} {B : Ω → Ω} {i w : Ω → ℕ}

namespace SegmentForest
variable (s : SegmentForest reg G n B i w P)
include s

theorem split : SplitTriples reg G := by
  intro x u y v z k h
  obtain ⟨xy,yz⟩ := triple_shape h
  obtain ⟨_,ey,_,ez,_⟩ := (s.row _ u _ v _ k xy yz).mp h
  have a := s.seg.earlier _ v _ u (xy.trans_eq ey.symm)
  have e := s.seg.run_eq _ k
  rw [ey] at a
  rw [ez] at e
  exact ⟨a,e.symm.trans_lt (run_lt_crest reg _ _)⟩

theorem embed (high : ∀ x ∈ G, d ≤ x) (t : WeightedForest reg F (G.image B) a b d P w f) :
    Copy d G (placeSegments reg f B i) ∧
      StepCopy reg G (placeSegments reg f B i) ∧
      (∀ x ∈ G, Inside F b d (placeSegments reg f B i x)) ∧
      ∀ x ∈ G, Cap reg (w (B x)) (placeSegments reg f B i x) := by
  have k := s.seg.steps t
  refine ⟨k.signed high s.split (fun _ j _ l _ m p q =>
    (s.seg.triple t s.bound j l m p q).trans (s.row _ j _ l _ m p q).symm),k,
    fun _ j => t.inside _ (Finset.mem_image_of_mem _ j) _ (s.bound _ j),?_⟩
  intro x j
  rw [placeSegments]
  cases i x with
  | zero => exact t.cap _ (Finset.mem_image_of_mem _ j)
  | succ z => exact fun _ h => h.pin.no_prev _ (run_cov reg _ z)

local notation "D" => leastPosCoreI reg

theorem place (high : ∀ x ∈ G, D ≤ x) (low : ∀ x ∈ F, x ≤ b) (bd : b < D) :
    ∃ g, Copy D G g ∧ StepCopy reg G g ∧
      (∀ x ∈ G, Inside F b D (g x)) ∧
      ∀ x ∈ G, Cap reg (w (B x)) (g x) := by
  obtain ⟨_,_,t⟩ := s.forest.weighted reg w low bd
  exact ⟨_,s.embed high t⟩

theorem clearLift (high : ∀ x ∈ G, D ≤ x) : ClearLift D G := by
  intro F low b bd
  obtain ⟨p,v,l,t⟩ := ((least_blocks reg).stopped reg).screen bd low
  obtain ⟨f,c,_,k,e⟩ := s.place high (fun _ j => (t _ j).1) v
  have clear : Clear D (G.image f) := by
    intro x j y _ h
    obtain ⟨z,u,rfl⟩ := Finset.mem_image.mp j
    apply (e _ u).no_limit _ _ h
    intro r m
    obtain ⟨_,q,g⟩ := leastPosCoreI_isLimit reg m.1
    exact m.2 q g
  obtain ⟨h,j,m,r,o⟩ := clear_of_tests reg t v high c
    (fun _ i => ⟨(k _ i).1,(k _ i).2.1⟩) (fun _ i => (k _ i).2.2) clear
  exact ⟨h,j,m,fun _ i => ⟨l.trans_lt (r _ i).1,(r _ i).2⟩,o⟩

theorem signed (high : ∀ x ∈ G, D ≤ x) (bd : b < D) :
    ∃ f, Copy (botI reg) G f ∧ StepCopy reg G f ∧ ∀ x ∈ G, b < f x ∧ f x < D := by
  obtain ⟨g,c,v,h,_⟩ := s.place high (F:=∅) (by simp) bd
  exact ⟨g,copy_param c (botI_le reg _),v,fun _ j => ⟨(h _ j).1,(h _ j).2.1⟩⟩

theorem no_loss : ¬ HighLoss D F G := by
  intro k
  exact (s.clearLift k.2.1).lift.no_loss
    ((botI_lt_posStageOneI reg).trans_le (posStageOneI_le_leastPosCoreI reg)) k

end SegmentForest


end LogicUnity.CrossRepo.ImageCoreCofinalLift

#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.SegmentForest.split
#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.SegmentForest.place
#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.SegmentForest.clearLift
#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.SegmentForest.signed
#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.SegmentForest.no_loss

