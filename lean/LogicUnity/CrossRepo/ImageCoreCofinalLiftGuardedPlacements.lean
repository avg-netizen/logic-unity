import LogicUnity.CrossRepo.ImageCoreCofinalLiftRootObstruction

/-!
# Cofinal positive placements with a fixed test for every extra root sign

The guard is chosen before any lower bound or low support.
The possible new terminal tests range over subsets of this
one finite set.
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
local notation "O" => botI reg

def GuardedImage (d : Ω) (G H : Finset Ω) (f : Ω → Ω) :=
  PosCopy d H f ∧ KeepsGaps G f ∧ Rooted d G f

theorem guarded_images (high : ∀ z ∈ G, D ≤ z) :
    ∃ H, PinGuard D G H ∧ ∀ b < D, ∀ F : Finset Ω, (∀ z ∈ F, z < D) →
      ∃ f, GuardedImage D G H f ∧ ∀ y ∈ H, Inside F b D (f y) := by
  let T := insert D G
  have ne : T.Nonempty := ⟨_,Finset.mem_insert_self ..⟩
  have dp := T.le_max' D (show D ∈ T from Finset.mem_insert_self ..)
  obtain ⟨H,k,_⟩ := pin_guard reg (G:=G)
    (cut_of_stopped ((least_blocks reg).stopped reg)) dp
    (fun _ i => ⟨high _ i,T.le_max' _ (Finset.mem_insert_of_mem i)⟩)
  let K := H ∪ G.image (stepUp reg)
  have hs : H ⊆ K := Finset.subset_union_left
  have sk : G.image (stepUp reg) ⊆ K := Finset.subset_union_right
  have up (t) (i : t ∈ K) : D ≤ t := by
    rcases Finset.mem_union.mp i with j|j
    · exact k.high _ j
    obtain ⟨z,w,rfl⟩ := Finset.mem_image.mp j
    exact (high _ w).trans (cov_step reg _).1.le
  have guard : PinGuard D G K := by
    refine ⟨hs k.start,k.sub.trans hs,up,?_⟩
    intro y i dy w
    obtain ⟨A,j,u⟩ := k.missing _ i dy w
    exact ⟨_,j.trans hs,u⟩
  refine ⟨K,guard,?_⟩
  intro b bd F low
  obtain ⟨f,p,t,m⟩ := screened_positive reg low up bd
  refine ⟨f,⟨p,keeps_gaps reg guard.sub sk p,posCopy_mono_subset p guard.sub,?_⟩,
    fun _ i => ⟨(t _ i).1,(t _ i).2,m _ i⟩⟩
  intro y i v
  have j := sk (Finset.mem_image_of_mem _ i)
  exact ⟨_,p.2.2 [D,y,stepUp reg y] 1 (by simp [guard.start,guard.sub i,j])
    (v.at_succ (cov_step reg _))⟩

theorem Adds.split (t : Adds G f) (high : ∀ z ∈ G, d ≤ z) :
    RootExtra d G f ∨ Adds (G.erase d) f := by
  obtain ⟨xs,l,u,n,h,k,m⟩ := t
  by_cases i : d ∈ xs
  · obtain ⟨j,v,rfl⟩ := List.mem_iff_getElem.mp i
    have eq := le_antisymm (high _ (u _ (List.getElem_mem (n:=0) (by omega))))
      (low_of_at h.1 v (Nat.zero_le _) le_rfl)
    exact .inl ⟨xs,l,u,by rw [List.head?_eq_getElem?,List.getElem?_eq_getElem (by omega),eq],m,k⟩
  exact .inr ⟨xs,l,fun _ j => Finset.mem_erase.mpr ⟨fun e => i (e ▸ j),u _ j⟩,n,h,k,m⟩

theorem guarded_extra (s : PinGuard D G H) (k : GuardedImage D G H f) (t : Adds G f)
    (p : x = f D ∨ Pin x (f D)) :
    Adds (G.erase D) f ∨ Wider reg D G f ∨ NewTest D x G H := by
  rcases Adds.split t (fun _ i => s.high _ (s.sub i)) with u|u
  · exact .inr (u.alternative reg (sparse_of_stopped ((least_blocks reg).stopped reg))
      s k.1 k.2.1 p)
  exact .inl u

end LogicUnity.CrossRepo.ImageCoreCofinalLift

#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.guarded_images
#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.Adds.split
#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.guarded_extra
