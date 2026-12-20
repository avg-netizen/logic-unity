import LogicUnity.CrossRepo.ImageCoreCofinalLiftSingleStep

/-!
# Composing one-point answers

A single answer amounts to placing one new label above the
old proper list and checking one even-length row below the
roof. Such an answer followed by an answer to the remaining
request gives an answer in the original system.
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


theorem answer_one_iff (t : xs.length = 2*l) :
    Answer (BelowR Fact d) (xs ++ [d]) l [a] [b] ↔
      (∀ x ∈ xs, x < b) ∧ b < d ∧ Fact (extendPair xs l a b) (l+1) := by
  have e : kList (xs ++ [d]) [a] [b] l 0 = extendPair xs l a b := by
    rw [intermediate_eq t]
    rfl
  constructor
  · intro h
    obtain ⟨u,w⟩ := h.2.2.1 b (by simp)
    rw [List.dropLast_concat] at u
    rw [← t,List.drop_left] at w
    exact ⟨u,w _ (List.mem_singleton_self _),e ▸ (h.2.2.2 0 (by simp)).1⟩
  rintro ⟨u,v,k⟩
  refine ⟨rfl,by simp,?_,?_⟩
  · intro y i
    rw [List.mem_singleton.mp i,List.dropLast_concat,← t,List.drop_left]
    exact ⟨u,fun _ j => v.trans_eq (List.mem_singleton.mp j).symm⟩
  intro i j
  have : i = 0 := by simpa using j
  subst i
  rw [e]
  refine ⟨k,?_⟩
  intro y h
  rw [extendPair,expand,List.getLast?_concat] at h
  exact (Option.some.inj h).symm.trans_lt v

theorem answer_cons (len : xs.length = 2*l)
    (h : Answer (BelowR Fact d) (xs ++ [d]) l [a] [b])
    (k : Answer (BelowR Fact d) (extendPair xs l a b ++ [d]) (l+1) us ys) :
    Answer (BelowR Fact d) (xs ++ [d]) l (a :: us) (b :: ys) := by
  have t := extendPair_len (a:=a) (b:=b) len
  have m : b ∈ (extendPair xs l a b ++ [d]).dropLast := by
    rw [List.dropLast_concat]; exact List.mem_append_right _ (List.mem_singleton_self _)
  have pw (y) (i : y ∈ ys) : b < y := (k.2.2.1 _ i).1 _ m
  refine ⟨by simp [k.1],List.pairwise_cons.mpr ⟨pw,k.2.1⟩,?_,?_⟩
  · intro y i
    rcases List.mem_cons.mp i with rfl|j
    · exact h.2.2.1 _ (List.mem_singleton_self _)
    have g := (k.2.2.1 _ j).2
    rw [← t,List.drop_left] at g
    rw [← len,List.drop_left]
    exact ⟨fun _ s => ((h.2.2.1 _ (List.mem_singleton_self _)).1 _ s).trans (pw _ j),g⟩
  intro i j
  cases i with
  | zero =>
    have e : kList (xs ++ [d]) (a :: us) (b :: ys) l 0 = kList (xs ++ [d]) [a] [b] l 0 := by
      simp [kList]
    rw [e]
    exact h.2.2.2 _ (by simp)
  | succ i =>
    rw [← extendPair_intermediate len,show l+(i+1)+1 = l+1+i+1 by omega]
    exact k.2.2.2 _ (by simpa using j)

theorem answer_first (k : Answer (BelowR Fact d) (xs ++ [d]) l (a :: us) (b :: ys)) :
    Answer (BelowR Fact d) (xs ++ [d]) l [a] [b] := by
  refine ⟨rfl,by simp,fun _ i => k.2.2.1 _ (List.mem_cons.mpr (.inl (List.mem_singleton.mp i))),?_⟩
  intro i j
  have : i = 0 := by simpa using j
  subst i
  have e : kList (xs ++ [d]) (a :: us) (b :: ys) l 0 = kList (xs ++ [d]) [a] [b] l 0 := by
    simp [kList]
  rw [← e]
  exact k.2.2.2 0 (by simp)

end LogicUnity.CrossRepo.ImageCoreCofinalLift

#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.answer_one_iff
#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.answer_cons
#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.answer_first
