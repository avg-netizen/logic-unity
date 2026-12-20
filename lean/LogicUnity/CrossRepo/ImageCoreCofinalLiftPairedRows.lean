import LogicUnity.CrossRepo.ImageCoreCofinalLiftSingleEscape

/-!
# Restricting the paired part of a reflection row

A restriction preserves the head and keeps paired coordinates
together. The same reflection map then works for the shorter
list. The two sides can subsequently be extended in parallel.
-/
namespace LogicUnity.CrossRepo.ImageCoreCofinalLift

open SubtleOmega SubtleReflection ReflectionCompletion
open ImageCore ImageCoreStageOne ImageCoreNoCrossingCollapse
open ImageCorePosCollapseAndTruncation ImageCoreBlocks
open ImageCoreStoppedComponentsAndJumpRoot ImageCoreJumpThresholdAndReachCut

universe u
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω]
variable {a b c d e z p q r x y : Ω} {xs ys zs us : List Ω} {l n m : ℕ}
variable {A B U V : List Ω}


structure RowSub (U V A B : List Ω) : Prop where
  left : U.Sublist A
  right : V.Sublist B
  nonempty : U ≠ []
  head : ∀ x, (∀ y ∈ U, x < y) → ∀ y ∈ A, x < y
  pairs : ∀ (i : ℕ) (x y : Ω), U[i]? = some x → V[i]? = some y →
    ∃ j : ℕ, A[j]? = some x ∧ B[j]? = some y

omit [WellFoundedLT Ω] in
theorem RowSub.refl (v : RowSub U V A B) (n : V.length ≤ U.length)
    (w : (A ++ B).Pairwise (· < ·)) {T : List Ω → ℕ → Prop}
    (r : Refl T (A ++ B) d A.length) : Refl T (U ++ V) d U.length := by
  intro F t
  obtain ⟨f,k,i,j,s⟩ := r _ t
  refine ⟨f,k,?_,?_,s⟩
  · intro x m g
    apply i _ m
    intro y h
    rcases List.mem_append.mp h with a|a
    · exact v.head _ (fun _ j => g _ (List.mem_append_left _ j)) _ a
    have q := List.head_mem v.nonempty
    exact (g _ (List.mem_append_left _ q)).trans
      ((List.pairwise_append.mp w).2.2 _ (v.left.subset q) _ a)
  intro o x y h e m
  rw [List.getElem?_append_right (by omega),Nat.add_sub_cancel] at e
  have l := (List.getElem?_eq_some_iff.mp e).1
  rw [List.getElem?_append_left (by omega)] at h
  obtain ⟨z,p,q⟩ := v.pairs _ _ _ h e
  exact j z _ _ (by rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp p).1,p])
    (by rw [List.getElem?_append_right (by omega),Nat.add_sub_cancel,q]) m

omit [WellFoundedLT Ω] in
theorem RowSub.extend_left (v : RowSub U V A B) (n : V.length ≤ U.length) (a : Ω) :
    RowSub (U ++ [a]) V (A ++ [a]) B := by
  refine ⟨v.left.append_right _,v.right,by simp,?_,?_⟩
  · intro x i y j
    exact (List.mem_append.mp j).elim
      (v.head _ (fun _ e => i _ (List.mem_append_left _ e)) _)
      (fun e => i _ (List.mem_append_right _ e))
  intro i x y j k
  have l := (List.getElem?_eq_some_iff.mp k).1
  rw [List.getElem?_append_left (by omega)] at j
  obtain ⟨z,m,p⟩ := v.pairs _ _ _ j k
  exact ⟨z,by rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp m).1,m],p⟩

omit [WellFoundedLT Ω] in
theorem RowSub.extend (v : RowSub U V A B) (t : V.length = U.length)
    (s : B.length = A.length) (a b : Ω) :
    RowSub (U ++ [a]) (V ++ [b]) (A ++ [a]) (B ++ [b]) := by
  have h := v.extend_left t.le a
  refine ⟨h.left,v.right.append_right _,h.nonempty,h.head,?_⟩
  intro i x y j k
  have l := (List.getElem?_eq_some_iff.mp k).1
  rw [List.length_append,List.length_singleton] at l
  rcases lt_or_eq_of_le (show i ≤ V.length by omega) with u|rfl
  · rw [List.getElem?_append_left u] at k
    obtain ⟨z,m,p⟩ := h.pairs _ _ _ j k
    exact ⟨z,m,by rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp p).1,p]⟩
  rw [List.getElem?_append_right t.ge,t,Nat.sub_self,List.getElem?_cons_zero] at j
  rw [List.getElem?_append_right le_rfl,Nat.sub_self,List.getElem?_cons_zero] at k
  exact ⟨A.length,by simpa using j,by rw [List.getElem?_append_right s.le,← s,Nat.sub_self];exact k⟩

end LogicUnity.CrossRepo.ImageCoreCofinalLift

#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.RowSub.refl
#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.RowSub.extend_left
#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.RowSub.extend
