import LogicUnity.CrossRepo.ImageCoreCofinalLiftConfinement

/-!
# Positive supports in the interval ending at the next cut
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


theorem Confined.no_cut (v : Confined d x y) (dr : d < r) (ry : r ≤ y) : ¬Cut r := by
  obtain ⟨F,_,_,_,t⟩ := v
  exact fun s => ry.not_gt (t _ _ (ImageCorePosCollapseAndTruncation.posCopy_id d F) _ s dr)

theorem confined_iff (reg : Reg Ω) (s : Cut x) (dx : d < x) (yx : y < x) :
    Confined d x y ↔ ∀ t, d < t → t ≤ y → ¬Cut t :=
  ⟨fun v _ i j => v.no_cut i j,confined_of_connected reg s dx yx⟩

theorem NextCut.confined_support (reg : Reg Ω) (v : NextCut d x) (F : Finset Ω) :
    ∃ H : Finset Ω, (∀ t ∈ H, t ≤ x) ∧ d ∈ H ∧
      ∀ b f, PosCopy b H f → ∀ r, Cut r → f d < r → ∀ y ∈ F, y < x → f y < r := by
  induction F using Finset.induction_on with
  | empty => exact ⟨{d},by simp [v.lt.le],by simp,by simp⟩
  | @insert a F _ ih =>
    obtain ⟨H,l,i,t⟩ := ih
    rcases lt_or_ge a x with ax|ax
    · obtain ⟨G,m,_,_,k⟩ := v.confines reg ax
      have sh : H ⊆ H ∪ G := Finset.subset_union_left
      have sg : G ⊆ H ∪ G := Finset.subset_union_right
      refine ⟨_,fun _ o => (Finset.mem_union.mp o).elim (l _) (m _),sh i,?_⟩
      intro b f u r s w y j yx
      rcases Finset.mem_insert.mp j with rfl|j
      exacts [k _ _ (posCopy_mono_subset u sg) _ s w,
        t _ _ (posCopy_mono_subset u sh) _ s w _ j yx]
    refine ⟨H,l,i,?_⟩
    intro b f u r s w y j yx
    rcases Finset.mem_insert.mp j with rfl|j
    exacts [(ax.not_gt yx).elim,t _ _ u _ s w _ j yx]


end LogicUnity.CrossRepo.ImageCoreCofinalLift

#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.confined_iff
#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.NextCut.confined_support

