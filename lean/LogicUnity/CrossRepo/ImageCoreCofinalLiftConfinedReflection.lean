import LogicUnity.CrossRepo.ImageCoreCofinalLiftConfinedSupports

/-!
# Reflection past an entire interval of consecutive cuts

For rows with proper entries strictly between d and its
next cut x, a reflected support can force every label below x
to stay below x. It suffices to descend terminal types from
x onward. There is no need for x to have a predecessor.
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
local notation "T" => stepUp reg d

theorem NextCut.transfer (s : NextCut d x) (xp : x ≤ p) (py : p ≤ y) (xy : x < y) (yz : y ≤ z)
    (fl : ∀ t, x ≤ t → t < p → Floor T z t)
    (ih : ∀ t, x ≤ t → t < p → DescendsTo d x z t) : Transfers T x y p := by
  intro xs l ne lo r F lim
  obtain ⟨A,bnd,ia,v⟩ := s.confined_support reg F
  obtain ⟨G,sub,small,k⟩ := floor_support lim (fun _ j q => fl _ q (lim _ j))
  let H := A ∪ G
  have sa : A ⊆ H := Finset.subset_union_left
  have sg : G ⊆ H := Finset.subset_union_right
  have sf := sub.trans sg
  have low (t) (j : t ∈ H) : t < y := (Finset.mem_union.mp j).elim
    (fun q => (bnd _ q).trans_lt xy) (fun q => (small _ q).trans_le py)
  obtain ⟨g,u,m,w,j,t⟩ := bounded_refl
    (fun _ h => (lo _ h).2.trans_le (xp.trans py)) r low
  have k' : PosCopy T H g := ⟨m,fun _ i h => w _ i (fun _ o => h.trans_le (lo _ o).1),
    fun _ _ a b => t _ _ b a⟩
  have gz (y) (i : y ∈ H) := (u _ i).trans_le yz
  have fixed := k'.2.1 _ (sa ia) (cov_step reg d).1
  have down := v _ _ (posCopy_mono_subset k' sa) _ s.right (fixed.trans_lt s.lt)
  have bound (t) (i : t ∈ H) (q : d ≤ t) : d ≤ g t := by
    rcases q.eq_or_lt with rfl|q
    exacts [fixed.ge,(fixed.symm.trans_lt (m _ (sa ia) _ i q)).le]
  have gt := k g (posCopy_mono_subset k' sg) (fun _ i => gz _ (sg i))
  have yes := Cut.preserve_high s.right s.left s.lt.le
    (posCopy_mono_param (cov_step reg d).1.le k') sf down bound (fun _ i l =>
      ih _ l (lim _ i) _ (gt _ i l) (gz _ (sf i)).le)
  let f (t) := if t < x then g t else t
  have below (a) (i : a ∈ F) : f a < p := by
    unfold f
    split
    · next h => exact (down _ i h).trans_le xp
    exact lim _ i
  refine ⟨f,yes.1,?_,?_,fun ys n old o => ⟨yes.2.2 _ _ o old.1,?_⟩⟩
  · intro y i h
    have b' := List.head_mem ne
    exact (if_pos ((h _ b').trans (lo _ b').2)).trans (w _ (sf i) h)
  · intro n a c ia ic q
    exact (if_pos (lo _ (List.mem_of_getElem? ic)).2).trans (j _ _ _ ia ic (sf q))
  intro y i
  obtain ⟨_,q,rfl⟩ := List.mem_map.mp (List.mem_of_getLast? i)
  exact below _ (o _ q)


end LogicUnity.CrossRepo.ImageCoreCofinalLift

#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.NextCut.transfer

