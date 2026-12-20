import LogicUnity.CrossRepo.ImageCoreCofinalLiftAnchoredDescent

/-!
# Positive tests forcing a point to stay at least as high

Every point in the finite successor string of a fixed endpoint
can be prevented from moving down. These finite tests can be
imposed simultaneously within any given higher bound.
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


def FixedMarker (b z y : Ω) :=
  ∃ A : Finset Ω, (∀ a ∈ A, a ≤ y) ∧ y ∈ A ∧
    ∀ f, PosCopy b A f → (∀ a ∈ A, f a < z) → f y = y

def Floor (b z y : Ω) :=
  ∃ A : Finset Ω, (∀ a ∈ A, a ≤ y) ∧ y ∈ A ∧
    ∀ f, PosCopy b A f → (∀ a ∈ A, f a < z) → y ≤ f y

theorem Anchors.locked (s : Anchors b x q r z) : FixedMarker b z r := by
  obtain ⟨A,k,_,_,i,t⟩ := s
  exact ⟨A,k,i,fun _ v h => (t _ v h).2.2⟩

theorem FixedMarker.floor (s : FixedMarker b z y) : Floor b z y := by
  obtain ⟨A,k,i,t⟩ := s
  exact ⟨A,k,i,fun _ v h => (t _ v h).ge⟩

theorem Floor.step (s : Floor b z y) (c : y ⋖ p) : Floor b z p := by
  obtain ⟨A,k,i,t⟩ := s
  have v := Finset.subset_insert p A
  refine ⟨insert p A,fun _ j => (Finset.mem_insert.mp j).elim Eq.le
    (fun h => (k _ h).trans c.1.le),Finset.mem_insert_self _ _,?_⟩
  intro f u w
  have h := t f (posCopy_mono_subset u v) (fun _ j => w _ (v j))
  exact le_of_not_gt fun l => c.2 (h.trans_lt (u.1 _ (v i) _ (Finset.mem_insert_self _ _) c.1)) l

theorem Floor.before_crest (reg : Reg Ω) (s : Floor b z y)
    (yp : y ≤ p) (lim : p < crest reg y) : Floor b z p := by
  obtain ⟨_,u⟩ := ImageCoreCofinalLift.before_crest lim
  obtain ⟨n,_,rfl⟩ := run_member yp u
  suffices h : ∀ i, Floor b z (run reg y i) from h n
  intro i
  induction i with
  | zero => exact s
  | succ i ih => exact ih.step (run_cov reg y _)

theorem floor_support (lim : ∀ y ∈ F, y < p)
    (s : ∀ y ∈ F, x ≤ y → Floor b z y) :
    ∃ G : Finset Ω, F ⊆ G ∧ (∀ a ∈ G, a < p) ∧
      ∀ f, PosCopy b G f → (∀ a ∈ G, f a < z) → ∀ y ∈ F, x ≤ y → y ≤ f y := by
  induction F using Finset.induction_on with
  | empty => exact ⟨∅,Finset.Subset.refl _,by simp,by simp⟩
  | @insert y F _ ih =>
    have sub := Finset.subset_insert y F
    have i := Finset.mem_insert_self y F
    obtain ⟨G,k,h,u⟩ := ih (fun _ j => lim _ (sub j)) (fun _ j => s _ (sub j))
    have t : ∃ A : Finset Ω, y ∈ A ∧ (∀ a ∈ A, a ≤ y) ∧
        ∀ f, PosCopy b A f → (∀ a ∈ A, f a < z) → x ≤ y → y ≤ f y := by
      rcases lt_or_ge y x with l|l
      · exact ⟨{y},by simp,by simp,fun _ _ _ m => (l.not_ge m).elim⟩
      obtain ⟨A,w,j,a⟩ := s _ i l
      exact ⟨A,j,w,fun _ m n _ => a _ m n⟩
    obtain ⟨A,j,w,a⟩ := t
    have left : A ⊆ A ∪ G := Finset.subset_union_left
    have right : G ⊆ A ∪ G := Finset.subset_union_right
    refine ⟨A ∪ G,?_,fun _ m => (Finset.mem_union.mp m).elim
      (fun t => (w _ t).trans_lt (lim _ i)) (h _),?_⟩
    · intro t m
      exact (Finset.mem_insert.mp m).elim (fun l => l.symm ▸ left j) (fun l => right (k l))
    intro f v l t m
    rcases Finset.mem_insert.mp m with rfl|m
    · exact a _ (posCopy_mono_subset v left) (fun _ j => l _ (left j))
    exact u _ (posCopy_mono_subset v right) (fun _ j => l _ (right j)) _ m

end LogicUnity.CrossRepo.ImageCoreCofinalLift

#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.Anchors.locked
#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.Floor.before_crest
#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.floor_support

