import LogicUnity.CrossRepo.ImageCoreCofinalLiftCrestHoles

/-!
# A completion request as consecutive single requests

The intermediate tests are precisely the successive one-point
tests. The expanded proper list and the stride agree at every
stage, including the first intermediate row with a pointer.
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


abbrev extendPair (xs : List Ω) (l : ℕ) (a b : Ω) := expand xs [a] [b] l

omit [LinearOrder Ω] [WellFoundedLT Ω] in
theorem extendPair_len (t : xs.length = 2*l) :
    (extendPair xs l a b).length = 2*(l+1) :=
  expand_len t rfl

omit [LinearOrder Ω] [WellFoundedLT Ω] in
theorem extendPair_split (t : xs.length = 2*l) :
    (extendPair xs l a b).take (l+1) = xs.take l ++ [a] ∧
      (extendPair xs l a b).drop (l+1) = xs.drop l ++ [b] := by
  have m : (xs.take l ++ [a]).length = l+1 := by simp [t];omega
  have e : extendPair xs l a b = (xs.take l ++ [a]) ++ (xs.drop l ++ [b]) :=
    List.append_assoc _ _ _
  rw [e,← m,List.take_left,List.drop_left]
  exact ⟨rfl,rfl⟩

omit [LinearOrder Ω] [WellFoundedLT Ω] in
theorem extendPair_expand (t : xs.length = 2*l) :
    expand (extendPair xs l a b) us ys (l+1) = expand xs (a :: us) (b :: ys) l := by
  unfold expand
  rw [(extendPair_split t).1,(extendPair_split t).2]
  simp [List.append_assoc]

omit [LinearOrder Ω] [WellFoundedLT Ω] in
theorem extendPair_intermediate (t : xs.length = 2*l) (i : ℕ) :
    kList (extendPair xs l a b ++ [d]) us ys (l+1) i =
      kList (xs ++ [d]) (a :: us) (b :: ys) l (i+1) := by
  rw [intermediate_eq (extendPair_len t),intermediate_eq t,
    (extendPair_split t).1,(extendPair_split t).2]
  simp [List.append_assoc]

omit [WellFoundedLT Ω] in
theorem req_one (t : ReqAt (xs ++ [d]) l (a :: us)) : ReqAt (xs ++ [d]) l [a] :=
  ⟨by simp,by simp,fun _ i => t.2.2 _ (List.mem_cons.mpr (.inl (List.mem_singleton.mp i)))⟩

omit [WellFoundedLT Ω] in
theorem req_rest (len : xs.length = 2*l) (pos : 0 < l)
    (t : ReqAt (xs ++ [d]) l (a :: us)) (ne : us ≠ [])
    (u : ∀ x ∈ xs, x < b) :
    ReqAt (extendPair xs l a b ++ [d]) (l+1) us := by
  obtain ⟨w,pw⟩ := List.pairwise_cons.mp t.2.1
  refine ⟨ne,pw,?_⟩
  intro y i
  obtain ⟨j,k⟩ := t.2.2 _ (List.mem_cons_of_mem _ i)
  have m := extendPair_len (a:=a) (b:=b) len
  rw [List.take_append_of_le_length (by omega)] at j
  rw [List.drop_append_of_le_length (by omega)] at k
  rw [List.take_append_of_le_length (by omega),List.drop_append_of_le_length (by omega),
    (extendPair_split len).1,(extendPair_split len).2]
  refine ⟨fun _ g => (List.mem_append.mp g).elim (j _)
    (fun h => (List.mem_singleton.mp h).trans_lt (w _ i)),?_⟩
  intro z h
  rcases List.mem_append.mp h with e|e
  · rcases List.mem_append.mp e with s|s
    · exact k _ (List.mem_append_left _ s)
    have q : xs[l]'(by omega) ∈ xs.drop l := by
      have r := List.getElem_mem (l:=xs.drop l) (n:=0) (by simp [len];omega)
      simpa using r
    exact ((k _ (List.mem_append_left _ q)).trans
      (u _ (List.getElem_mem _))).trans_eq (List.mem_singleton.mp s).symm
  exact k _ (List.mem_append_right _ e)

end LogicUnity.CrossRepo.ImageCoreCofinalLift

#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.extendPair_expand
#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.extendPair_intermediate
#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.req_rest
