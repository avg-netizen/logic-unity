import LogicUnity.CrossRepo.ImageCoreCofinalLiftPairedRows

/-!
# Basic and intermediate tests under paired restrictions

When at least three pairs remain, the intermediate step has
stride at least four, so it has no pointer. The new terminal
row uses the original reflection on every retained pair.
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


theorem RowSub.basic (v : RowSub U V A B) (n : V.length ≤ U.length)
    (m : U.length = 3 → V.length ≠ 2)
    (h : Fact (A ++ B ++ [d]) A.length) :
    Basic (BelowR Fact d) d (U ++ V ++ [d]) U.length := by
  have r := (fact_unfold (c:=d) (by simp) h).1.2.1
  rw [List.dropLast_concat] at r
  have pw := (fact_shape h).1
  have t := List.length_pos_iff.mpr v.nonempty
  refine ⟨⟨pw.sublist ((v.left.append v.right).append_right _),t,by simp⟩,?_,?_⟩
  · rw [List.dropLast_concat]
    exact v.refl n (List.pairwise_append.mp pw).1 r
  intro a b
  have := m a
  simp at b
  omega

theorem RowSub.even (v : RowSub U V A B) (n : V.length = U.length)
    (m : 3 ≤ U.length) (h : Fact (A ++ [a] ++ B ++ [b]) (A.length+1)) :
    Fact (U ++ [a] ++ V ++ [b]) (U.length+1) := by
  have t : (U ++ [a]).length = U.length+1 := by simp
  have k := (v.extend_left n.le a).basic (by omega) (by omega)
    (d:=b) (by simpa using h)
  rw [t] at k
  refine fact_of_basic (c:=b) List.getLast?_concat k ?_
  rintro ⟨j,_⟩
  simp only [List.length_append,List.length_singleton] at j
  omega

omit [LinearOrder Ω] [WellFoundedLT Ω] in
theorem extendPair_eq (A B : List Ω) (a b : Ω) :
    extendPair (A ++ B) A.length a b = A ++ [a] ++ B ++ [b] := by
  rw [extendPair,expand,List.take_left,List.drop_left]

theorem RowSub.answer (v : RowSub U V A B)
    (s : B.length = A.length) (n : V.length = U.length) (m : 3 ≤ U.length)
    (h : Answer (BelowR Fact d) (A ++ B ++ [d]) A.length [a] [b]) :
    Answer (BelowR Fact d) (U ++ V ++ [d]) U.length [a] [b] := by
  obtain ⟨t,k,w⟩ := (answer_one_iff (by rw [List.length_append];omega)).mp h
  rw [extendPair_eq] at w
  apply (answer_one_iff (by rw [List.length_append];omega)).mpr
  exact ⟨fun _ j => t _ ((v.left.append v.right).subset j),k,
    by rw [extendPair_eq]; exact v.even n m w⟩

end LogicUnity.CrossRepo.ImageCoreCofinalLift

#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.RowSub.basic
#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.RowSub.even
#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.RowSub.answer
