import LogicUnity.CrossRepo.ImageCoreCofinalLiftFloor

/-!
# Descending a whole segment of terminal types

A fixed endpoint immediately before a cut suffices. If all
higher points up to a bound can be kept from moving down,
the terminal types above the cut decrease throughout this
segment, even when the source is farther to the right.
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


structure FixedBoundary (b x z : Ω) : Prop where
  below : b ≤ x
  stop : Cut b
  cut : Cut x
  prev : ∃ a, a ⋖ b
  marker : ∃ e, e ⋖ x ∧ FixedMarker b z e

def DescendsTo (b x z p : Ω) :=
  ∀ y, p ≤ y → y ≤ z → ∀ (xs : List Ω) l, (∀ a ∈ xs, b ≤ a ∧ a < x) →
    Fact (xs ++ [y]) l → Fact (xs ++ [p]) l

namespace FixedBoundary
variable (s : FixedBoundary b x z)
include s

theorem transfer (xp : x ≤ p) (py : p ≤ y) (yz : y ≤ z)
    (fl : ∀ t, x ≤ t → t < p → Floor b z t)
    (ih : ∀ t, x ≤ t → t < p → DescendsTo b x z t) : Transfers b x y p := by
  intro xs l ne lo r F lim
  obtain ⟨a,c⟩ := s.prev
  obtain ⟨e,d,A,bnd,ie,v⟩ := s.marker
  obtain ⟨G,sub,small,k⟩ := floor_support lim (fun _ j q => fl _ q (lim _ j))
  let H := insert a (A ∪ G)
  have ia : a ∈ H := Finset.mem_insert_self _ _
  have sa : A ⊆ H := Finset.subset_union_left.trans (Finset.subset_insert _ _)
  have sg : G ⊆ H := Finset.subset_union_right.trans (Finset.subset_insert _ _)
  have sf := sub.trans sg
  have low (t) (j : t ∈ H) : t < y := by
    rcases Finset.mem_insert.mp j with h|h
    · exact h.trans_lt (c.1.trans_le (s.below.trans (xp.trans py)))
    exact (Finset.mem_union.mp h).elim
      (fun q => (bnd _ q).trans_lt (d.1.trans_le (xp.trans py)))
      (fun q => (small _ q).trans_le py)
  obtain ⟨g,u,m,w,j,t⟩ := bounded_refl
    (fun _ h => (lo _ h).2.trans_le (xp.trans py)) r low
  have k' : PosCopy b H g := ⟨m,fun _ i h => w _ i (fun _ o => h.trans_le (lo _ o).1),
    fun _ _ a b => t _ _ b a⟩
  have gz (y) (i : y ∈ H) := (u _ i).trans_le yz
  have ge := v g (posCopy_mono_subset k' sa) (fun _ i => gz _ (sa i))
  have down (t) (i : t ∈ F) (o : t < x) : g t < x := by
    have te : t ≤ e := le_of_not_gt fun h => d.2 h o
    rcases te.lt_or_eq with t'|rfl
    · exact ((m _ (sf i) _ (sa ie) t').trans_eq ge).trans d.1
    exact ge.trans_lt d.1
  have bound (t) (i : t ∈ H) (q : b ≤ t) : b ≤ g t := le_of_not_gt fun l => c.2
    ((k'.2.1 _ ia c.1).symm.trans_lt (m _ ia _ i (c.1.trans_le q))) l
  have gt := k g (posCopy_mono_subset k' sg) (fun _ i => gz _ (sg i))
  have yes := Cut.preserve_high s.cut s.stop s.below k' sf down bound (fun _ i l =>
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

theorem descends (xp : x ≤ p) (fl : ∀ t, x ≤ t → t < p → Floor b z t) :
    DescendsTo b x z p := by
  induction p using (show WellFounded ((· < ·) : Ω → Ω → Prop) from wellFounded_lt).induction with
  | h p ih =>
    intro y py yz xs l lim v
    exact (s.transfer xp py yz fl (fun t xt tp =>
      ih t tp xt (fun _ i j => fl _ i (j.trans tp)))).down s.cut xp lim v

end FixedBoundary

end LogicUnity.CrossRepo.ImageCoreCofinalLift

#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.FixedBoundary.transfer
#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.FixedBoundary.descends
