import LogicUnity.CrossRepo.ImageCoreCofinalLiftOnePoint

/-!
# Finite tests for fixing the least positive core

A failure of signed universality at D can be witnessed by forcing the
single coordinate D to stay high, even when other coordinates are
allowed to move arbitrarily far. The analogous criterion for high
loss asks for positive copies that reflect signs just on high points.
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


variable (reg : Reg Ω)
local notation "D" => leastPosCoreI reg
local notation "C" => leastCoreI reg

theorem signed_class (a : Ω) : CopyClass a (Copy a) :=
  ⟨fun h => posCopy_of_copy h,fun h e => copy_mono_subset h e⟩

theorem Separates.core_iff (s : Separates a Set.univ) (reg : Reg Ω) :
    CoreI a ↔ ∀ H, ∃ f, Copy a H f ∧ f a < a := by
  refine ⟨?_,(signed_class a).one_point reg s⟩
  intro h H
  obtain ⟨f,k,t⟩ := h (insert a H)
  exact ⟨f,copy_mono_subset k (Finset.subset_insert _ _),t _ (Finset.mem_insert_self _ _)⟩

theorem signed_limit_iff :
    D = C ↔ ∀ H, ∃ f, Copy D H f ∧ f D < D := by
  rw [← (separates_D reg).core_iff reg]
  exact ⟨fun e => e.symm ▸ (leastCoreI_spec reg).2.2.1,
    fun h => (leastPosCoreI_le_leastCoreI reg).antisymm ((leastCoreI_spec reg).2.2.2.2 _ h)⟩

theorem signed_failure_iff : D < C ↔ HoldsUp D (Copy D) D := by
  rw [(leastPosCoreI_le_leastCoreI reg).lt_iff_ne,ne_eq,signed_limit_iff reg]
  constructor
  · intro v
    push Not at v
    obtain ⟨H,t⟩ := v
    exact ⟨insert D H,Finset.mem_insert_self _ _,
      fun f k => t f (copy_mono_subset k (Finset.subset_insert _ _))⟩
  rintro ⟨H,_,k⟩ v
  obtain ⟨f,j,u⟩ := v H
  exact u.not_ge (k _ j)

def MixedCopy (d : Ω) (F : Finset Ω) (f : Ω → Ω) : Prop :=
  PosCopy d F f ∧ Copy d (F.filter (d ≤ ·)) f

theorem mixed_class (d : Ω) : CopyClass d (MixedCopy d) := by
  refine ⟨fun k => k.1,?_⟩
  intro F G f k e
  refine ⟨posCopy_mono_subset k.1 e,copy_mono_subset k.2 ?_⟩
  intro x i
  obtain ⟨j,m⟩ := Finset.mem_filter.mp i
  exact Finset.mem_filter.mpr ⟨e j,m⟩

theorem mixed_of_no_loss (v : ∀ F G, ¬HighLoss d F G) (H : Finset Ω) :
    ∃ f, MixedCopy d H f ∧ ∀ x ∈ H, f x < d := by
  let F := H.filter (· < d)
  let G := H.filter (d ≤ ·)
  have low (x) (i : x ∈ F) := (Finset.mem_filter.mp i).2
  have high (x) (i : x ∈ G) := (Finset.mem_filter.mp i).2
  have e : F ∪ G = H := by ext x; simp [F,G,← and_or_left,lt_or_ge x d]
  have t : ¬∀ f, PosCopy d H f → (∀ x ∈ H, f x < d) → Adds G f :=
    fun k => v F G ⟨low,high,by rw [e];exact k⟩
  push Not at t
  obtain ⟨f,k,l,m⟩ := t
  exact ⟨f,⟨k,(no_add_iff (posCopy_mono_subset k (Finset.filter_subset _ _))).mp m⟩,l⟩

theorem no_loss_of_mixed (v : ∀ H, ∃ f, MixedCopy d H f ∧ ∀ x ∈ H, f x < d)
    (F G : Finset Ω) : ¬HighLoss d F G := by
  intro u
  obtain ⟨f,k,m⟩ := v (F ∪ G)
  have sub : G ⊆ (F ∪ G).filter (d ≤ ·) :=
    fun _ i => Finset.mem_filter.mpr ⟨Finset.mem_union_right _ i,u.2.1 _ i⟩
  exact (no_add_iff (posCopy_mono_subset k.1 Finset.subset_union_right)).mpr
    (copy_mono_subset k.2 sub) (u.2.2 _ k.1 m)

theorem no_high_loss_iff :
    (∀ F G, ¬HighLoss D F G) ↔ ∀ H, ∃ f, MixedCopy D H f ∧ f D < D := by
  refine ⟨?_,fun h => no_loss_of_mixed ((mixed_class D).one_point reg (separates_D reg) h)⟩
  intro v H
  obtain ⟨f,k,t⟩ := mixed_of_no_loss v (insert D H)
  exact ⟨f,(mixed_class D).restrict k (Finset.subset_insert _ _),t _ (Finset.mem_insert_self _ _)⟩

theorem high_loss_iff :
    (∃ F G, HighLoss D F G) ↔ HoldsUp D (MixedCopy D) D := by
  constructor
  · rintro ⟨F,G,t⟩
    have v := mt (no_high_loss_iff reg).mpr (fun k => k F G t)
    push Not at v
    obtain ⟨H,w⟩ := v
    exact ⟨insert D H,Finset.mem_insert_self _ _,
      fun _ k => w _ ((mixed_class D).restrict k (Finset.subset_insert _ _))⟩
  rintro ⟨H,_,k⟩
  by_contra! no
  obtain ⟨f,j,u⟩ := (no_high_loss_iff reg).mp no H
  exact u.not_ge (k _ j)


end LogicUnity.CrossRepo.ImageCoreCofinalLift

#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.signed_limit_iff
#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.signed_failure_iff
#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.no_high_loss_iff
#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.high_loss_iff
