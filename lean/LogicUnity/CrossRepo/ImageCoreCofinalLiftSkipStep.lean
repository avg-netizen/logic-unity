import LogicUnity.CrossRepo.ImageCoreCofinalLiftPairedThinning

/-!
# Forgetting the first of two consecutive answers

Thinning the expanded rows preserves recurrence. A stable
answer for the later request thus survives the deletion of
an earlier request, apart from the one intermediate pointer
when the initial stride is two.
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


omit [WellFoundedLT Ω] in
theorem insert_pair (n : 2 ≤ A.length) (u : ∀ z ∈ A, z < a) (B : List Ω) (b : Ω) :
    RowSub A B (A ++ [a]) (B ++ [b]) := by
  have ne : A ≠ [] := by intro t; simp [t] at n
  refine ⟨List.sublist_append_left ..,List.sublist_append_left ..,ne,?_,?_⟩
  · intro x i y j
    rcases List.mem_append.mp j with k|k
    · exact i _ k
    exact ((i _ (List.head_mem ne)).trans (u _ (List.head_mem ne))).trans_eq
      (List.mem_singleton.mp k).symm
  intro i x y j k
  exact ⟨i,by rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp j).1,j],
    by rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp k).1,k]⟩

omit [WellFoundedLT Ω] in
theorem skip_pair (n : 2 ≤ A.length) (s : B.length = A.length)
    (u : ∀ z ∈ A, z < a) (w : ∀ z ∈ B, z < b) (e : a < x) (y : Ω) :
    Retains (A ++ [x]) (B ++ [y]) (A ++ [a] ++ [x]) (B ++ [b] ++ [y]) := by
  have sub := (insert_pair n u B b).extend s (by simp [s]) x y
  refine ⟨sub,by simp [s],by simp [s],by simp;omega,?_,?_⟩
  · intro t i z j
    rcases List.mem_append.mp j with k|k
    · rcases List.mem_append.mp k with m|m
      · exact i _ (List.mem_append_left _ m)
      exact ((List.mem_singleton.mp m).trans_lt e).trans (i x (by simp))
    exact i _ (List.mem_append_right _ k)
  intro t i z j
  rcases List.mem_append.mp j with k|k
  · rcases List.mem_append.mp k with m|m
    · exact i _ (List.mem_append_left _ m)
    have ne : B ≠ [] := by intro v; simp [v] at s; omega
    exact ((i _ (List.mem_append_left _ (List.head_mem ne))).trans
      (w _ (List.head_mem ne))).trans_eq (List.mem_singleton.mp m).symm
  exact i _ (List.mem_append_right _ k)

theorem skip_often (len : xs.length = 2*l) (n : 2 ≤ l)
    (r : ReqAt (xs ++ [d]) l [a]) (e : a < x)
    (u : StableOne d xs l a b) (w : StableOne d (extendPair xs l a b) (l+1) x y) :
    Recurs d (extendPair xs l x y) (l+1) := by
  let A := xs.take l
  let B := xs.drop l
  have ca : A.length = l := by simp [A,len];omega
  have cb : B.length = l := by simp [B,len];omega
  have left := (r.2.2 _ (List.mem_singleton_self _)).1
  rw [List.take_append_of_le_length (by omega)] at left
  have before := ((answer_one_iff len).mp u.1).1
  have t := skip_pair (show 2 ≤ A.length by omega) (show B.length = A.length by omega) left
    (fun _ j => before _ (List.mem_of_mem_drop j)) e y
  have k := w.2
  have split : extendPair xs l a b = A ++ [a] ++ (B ++ [b]) := List.append_assoc .. 
  rw [split,← show (A ++ [a]).length = l + 1 by simp [ca],extendPair_eq] at k
  have h := t.often (d:=d) (by simpa only [List.length_append,List.length_singleton,List.append_assoc] using k)
  rw [List.length_append,List.length_singleton,ca,← List.append_assoc _ B] at h
  exact h

end LogicUnity.CrossRepo.ImageCoreCofinalLift

#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.skip_pair
#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.skip_often
