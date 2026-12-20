import LogicUnity.CrossRepo.ImageCoreCofinalLiftRoomBarrier

/-!
# Resetting a joint reflection at the first room

A reflection challenge can include the whole finite barrier.
Its image of the cut is either unchanged or can be sent back
to the cut, fixing every lower target. All alignments and
all clauses fixing the lower labels survive this composition.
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


theorem reset_top (v : x = f x ∨ Pin x (f x)) (i : x ∈ H)
    (k : PosCopy b H f) (lim : ∀ a ∈ H, a ≤ x) :
    ∃ g, PosCopy b H g ∧ g x = x ∧ ∀ z ∈ H, f z < x → g z = f z := by
  rcases v with e|t
  · exact ⟨f,k,e.symm,fun _ _ _ => rfl⟩
  have sub (p) (j : p ∈ H) := Finset.mem_image_of_mem f j
  have r (p) (j : p ∈ H.image f) : p ≤ f x := by
    obtain ⟨q,u,rfl⟩ := Finset.mem_image.mp j
    exact (lim _ u).lt_or_eq.elim (fun l => (k.1 _ u _ i l).le) (fun l => (congrArg f l).le)
  obtain ⟨g,j,u,_⟩ := t.test r
  have bx : b ≤ x := le_of_not_gt fun w => t.lt.ne (k.2.1 _ i w).symm
  exact ⟨g ∘ f,posCopy_comp le_rfl k sub (posCopy_mono_param bx j),u,fun _ j' l => j.2.1 _ (sub _ j') l⟩

namespace Resets
variable (s : Resets b x z)
include s

theorem closed (_bx : b ≤ x) (ne : xs ≠ []) (lo : ∀ a ∈ xs, b ≤ a ∧ a < x)
    (r : Refl (BelowR Fact z) xs z l) (lim : ∀ y ∈ F, y ≤ x) :
    ∃ g, PosCopy b F g ∧ g x = x ∧ (∀ y ∈ F, y < x → g y < x) ∧
      (∀ y ∈ F, (∀ a ∈ xs, y < a) → g y = y) ∧
      ∀ i p q, xs[i]? = some p → xs[i+l]? = some q → q ∈ F → g q = p := by
  obtain ⟨A,k,i,t⟩ := s
  have xz := k _ i
  let H := insert x F
  have hx : x ∈ H := Finset.mem_insert_self _ _
  have sf : F ⊆ H := Finset.subset_insert _ _
  have h (y) (j : y ∈ H) : y ≤ x :=
    (Finset.mem_insert.mp j).elim Eq.le (lim _)
  have sh : H ⊆ A ∪ H := Finset.subset_union_right
  have sa : A ⊆ A ∪ H := Finset.subset_union_left
  obtain ⟨f,u,m,e,p,w⟩ := bounded_refl
    (fun _ j => (lo _ j).2.trans xz) r (F:=A ∪ H) (fun _ j =>
      (Finset.mem_union.mp j).elim (k _) (fun a => (h _ a).trans_lt xz))
  have a : PosCopy b (A ∪ H) f := ⟨m,fun _ j l => e _ j
    (fun _ q => l.trans_le (lo _ q).1),fun _ _ v r => w _ _ r v⟩
  obtain ⟨g,v,j,c⟩ := reset_top (t f (posCopy_mono_subset a sa) (fun _ l => u _ (sa l)))
    hx (posCopy_mono_subset a sh) h
  refine ⟨g,posCopy_mono_subset v sf,j,fun _ i l => (v.1 _ (sf i) _ hx l).trans_eq j,?_,?_⟩
  · intro y i low
    have o := e _ (sh (sf i)) low
    have d := List.head_mem ne
    exact (c _ (sf i) (o.trans_lt ((low _ d).trans (lo _ d).2))).trans o
  intro i y a iy ia ja
  have b' := p _ _ _ iy ia (sh (sf ja))
  exact (c _ (sf ja) (b'.trans_lt (lo _ (List.mem_of_getElem? iy)).2)).trans b'

theorem refl (bx : b ≤ x) (ne : xs ≠ []) (lo : ∀ a ∈ xs, b ≤ a ∧ a < x)
    (r : Refl (BelowR Fact z) xs z l) :
    Refl (BelowR Fact x) xs x l := by
  intro F lim
  obtain ⟨g,k,_,u,v,p⟩ := s.closed bx ne lo r (F:=F) (fun _ i => (lim _ i).le)
  refine ⟨g,k.1,v,p,fun ys m h t => ⟨k.2.2 _ _ t h.1,?_⟩⟩
  intro z e
  obtain ⟨y,i,rfl⟩ := List.mem_map.mp (List.mem_of_getLast? e)
  exact u _ (t _ i) (lim _ (t _ i))

theorem basic (bx : b ≤ x) (v : ∀ y ∈ xs, b ≤ y ∧ y < x)
    (h : Basic (BelowR Fact z) z (xs ++ [z]) l) : Basic (BelowR Fact x) x (xs ++ [x]) l := by
  obtain ⟨k,u,r⟩ := h
  have ne : xs ≠ [] := by
    rintro e
    have := k.2.1
    have j := k.2.2
    simp [e] at j
    omega
  refine ⟨shape_smaller k (fun _ i => (v _ i).2),?_,?_⟩
  · rw [List.dropLast_concat] at u ⊢
    exact s.refl bx ne v u
  intro t m
  have g : xs.length = 5 := by simp at m;omega
  obtain ⟨a,w⟩ := r t (by simpa using m)
  rw [List.drop_append_of_le_length (by omega)] at a w ⊢
  have q (y) (j : y ∈ xs.drop 3) := v y (List.mem_of_mem_drop j)
  refine ⟨shape_smaller a (fun _ i => (q _ i).2),?_⟩
  rw [List.dropLast_concat] at w ⊢
  exact s.refl bx (by intro e;have := congrArg List.length e;simp [g] at this) q w

end Resets


end LogicUnity.CrossRepo.ImageCoreCofinalLift

#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.reset_top
#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.Resets.closed
#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.Resets.refl
#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.Resets.basic
