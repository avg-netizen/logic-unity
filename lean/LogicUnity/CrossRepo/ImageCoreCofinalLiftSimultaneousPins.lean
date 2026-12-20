import LogicUnity.CrossRepo.ImageCoreCofinalLiftTerminalCriterion

/-!
# Simultaneous reflection of all finite tests for true root pins

A single earlier point with no incoming pin accepts every terminal
test on a prescribed finite part of the interval above D, at every
pivot pinned from D. The point may be smaller than the positive
image of D. Every member of the image passes the low tests, as
does the selected point.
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


theorem first_ancestor (a : Ω) : ∃ x, First x ∧ (x = a ∨ Pin x a) := by
  by_cases s : First a
  · exact ⟨a,s,.inl rfl⟩
  unfold First at s
  push Not at s
  obtain ⟨r,t⟩ := s
  obtain ⟨x,_,k,m⟩ := t.first_below
  exact ⟨x,k,.inr m⟩

structure RootImage (d x : Ω) (G : Finset Ω) (f : Ω → Ω) : Prop where
  first : First x
  below : x ≤ f d
  positive : PosCopy d G f
  rooted : ∀ y ∈ G, Pin d y → Pin x (f y)

theorem RootImage.test (v : RootImage d x G f) (id : d ∈ G)
    (s : H ⊆ G) (iy : y ∈ H) (high : ∀ t ∈ H, d ≤ t ∧ t ≤ y)
    (k : Pin d y) : Echo x H (H.erase y) := by
  have sub : H.erase y ⊆ G := (Finset.erase_subset _ _).trans s
  refine AtPin.echo (f:=f) ⟨v.rooted _ (s iy) k,?_,
    fun _ i _ j => v.positive.1 _ (sub i) _ (sub j),
    fun _ _ h => v.positive.2.2 _ _ (fun _ i => sub (h _ i)),?_⟩
  · intro t i
    obtain ⟨n,j⟩ := Finset.mem_erase.mp i
    refine ⟨v.below.trans ?_,v.positive.1 _ (s j) _ (s iy) ((high _ j).2.lt_of_ne n)⟩
    rcases (high _ j).1.lt_or_eq with l|l
    exacts [(v.positive.1 _ id _ (s j) l).le,(congrArg f l).le]
  intro xs n u t i j w
  have m : t = y := of_not_not (fun a => j (Finset.mem_erase.mpr ⟨a,i⟩))
  have z := v.positive.2.2 (xs ++ [t]) n
    (fun _ r => (List.mem_append.mp r).elim (fun a => sub (u _ a))
      (fun a => (List.mem_singleton.mp a).symm ▸ s i)) w
  rwa [List.map_append,List.map_singleton,m] at z

variable (reg : Reg Ω)
local notation "D" => leastPosCoreI reg

theorem root_image (id : D ∈ G) (high : ∀ z ∈ G, D ≤ z)
    (low : ∀ z ∈ F, z ≤ b) (bd : b < D) :
    ∃ x f, Inside F b D x ∧ RootImage D x G f ∧ ∀ y ∈ G, Inside F b D (f y) := by
  obtain ⟨p,e,l,s⟩ := exists_stopped_between reg bd
  let H := G ∪ G.image (stepUp reg)
  have sub : G ⊆ H := Finset.subset_union_left
  have small (t) (i : t ∈ F) := (low _ i).trans_lt l
  have up (y) (i : y ∈ H) : D ≤ y := by
    rcases Finset.mem_union.mp i with j|j
    · exact high _ j
    obtain ⟨z,q,rfl⟩ := Finset.mem_image.mp j
    exact (high _ q).trans (cov_step reg z).1.le
  obtain ⟨f,k,t,m⟩ := screened_positive reg (fun _ i => (small _ i).trans e) up e
  obtain ⟨x,h,r⟩ := first_ancestor (f D)
  have reach : Reach x (f D) := by
    rcases r with j|j
    · rw [j]; exact ⟨le_rfl,.of_le le_rfl⟩
    exact j.reach
  have px : p ≤ x := le_of_not_gt fun a => s _ a (reach.trim a.le (t _ (sub id)).1.le)
  have q := (reach_tests reg s px small reach).mpr (m _ (sub id))
  refine ⟨x,f,⟨l.trans_le px,reach.1.trans_lt (t _ (sub id)).2,q⟩,
    ⟨h,reach.1,posCopy_mono_subset k sub,?_⟩,fun _ i =>
      ⟨l.trans (t _ (sub i)).1,(t _ (sub i)).2,m _ (sub i)⟩⟩
  intro y i u
  have j : stepUp reg y ∈ H := Finset.mem_union_right _ (Finset.mem_image_of_mem _ i)
  have v : Pin (f D) (f y) := ⟨f (stepUp reg y),k.2.2 [D,y,stepUp reg y] 1
    (by simp [sub id,sub i,j]) (u.at_succ (cov_step reg y))⟩
  exact r.elim (fun a => a.symm ▸ v) (fun a => a.trans v)

theorem simultaneous_tests (high : ∀ z ∈ G, D ≤ z) (low : ∀ z ∈ F, z ≤ b) (bd : b < D) :
    ∃ x, Inside F b D x ∧ First x ∧
      ∀ y, Pin D y → ∀ H : Finset Ω, H ⊆ G → y ∈ H →
        (∀ t ∈ H, t ≤ y) → Echo x H (H.erase y) := by
  obtain ⟨x,_,k,h,_⟩ := root_image reg (G:=insert D G) (Finset.mem_insert_self _ _)
    (fun _ i => (Finset.mem_insert.mp i).elim Eq.ge (high _)) low bd
  exact ⟨x,k,h.first,fun _ u _ s i l =>
    h.test (Finset.mem_insert_self _ _) (s.trans (Finset.subset_insert _ _)) i
      (fun _ j => ⟨high _ (s j),l _ j⟩) u⟩

theorem first_contacts (u : Contact D) (low : ∀ z ∈ F, z ≤ b) (bd : b < D) :
    ∃ x, Inside F b D x ∧ First x ∧ Contact x ∧ ∃ a y z, x ≤ a ∧ Fact [a,y,z] 1 ∧ Pin x z := by
  let y := run reg D 1
  let z := run reg D 2
  let G : Finset Ω := {D,y,z}
  have i : D ∈ G := by simp [G]
  have j : y ∈ G := by simp [G]
  have a : z ∈ G := by simp [G]
  have t (x) (m : x ∈ G) : D ≤ x := by
    simp only [G,Finset.mem_insert,Finset.mem_singleton] at m
    rcases m with h|h|h <;> rw [h]
    all_goals exact run_ge reg _ _
  obtain ⟨x,f,m,h,_⟩ := root_image reg i t low bd
  have v : Fact [D,y,z] 1 := mark_one reg ((least_blocks reg).stopped reg)
    ⟨run_ge reg _ _,Local.of_covers (leastPosCoreI_posCoreI reg)⟩
  have w : Fact [f D,f y,f z] 1 := h.positive.2.2 [D,y,z] 1 (by simp [i,j,a]) v
  have q := h.rooted _ a ⟨_,(mark_two_iff_contact reg).mpr u⟩
  exact ⟨x,m,h.first,q.contact h.below w,_,_,_,h.below,w,q⟩


end LogicUnity.CrossRepo.ImageCoreCofinalLift

#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.RootImage.test
#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.root_image
#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.simultaneous_tests
#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.first_contacts
