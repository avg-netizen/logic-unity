import LogicUnity.CrossRepo.ImageCoreCofinalLiftStripRoof

/-!
# Only the stride-two pointer is extra

For a recurring expanded list the one-point answer condition
is automatic except at initial stride two. There it is exactly
one triple, with the right half of the old row and the new
response point.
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


def PointerAt (xs : List Ω) (l : ℕ) (b : Ω) : Prop :=
  l = 2 → Fact (xs.drop l ++ [b]) 1

omit [LinearOrder Ω] [WellFoundedLT Ω] in
theorem extendPair_drop (len : xs.length = 2*l) :
    (extendPair xs l a b).drop (l+1) = xs.drop l ++ [b] :=
  (extendPair_split len).2

theorem pointer_of_answer (len : xs.length = 2*l)
    (t : Answer (BelowR Fact d) (xs ++ [d]) l [a] [b]) : PointerAt xs l b := by
  intro u
  have h := ((answer_one_iff len).mp t).2.2
  have m := extendPair_len (a:=a) (b:=b) len
  have top : (extendPair xs l a b).getLast? = some b := List.getLast?_concat
  obtain ⟨i,j⟩ := (fact_unfold top h).1.2.2 (by omega) (by omega)
  rw [← show l+1=3 by omega,extendPair_drop len] at i j
  exact fact_of_basic (c:=b) List.getLast?_concat ⟨i,j,by omega⟩ (by simp [Suitable])

theorem answer_of_extended (len : xs.length = 2*l)
    (h : Fact (extendPair xs l a b ++ [z]) (l+1)) (bd : b < d) (u : PointerAt xs l b) :
    Answer (BelowR Fact d) (xs ++ [d]) l [a] [b] := by
  have v : Fact (extendPair xs l a b) (l+1) := by
    apply strip_even h (extendPair_len len)
    intro k
    change Fact ((extendPair xs l a b).drop 3) 1
    rw [← k,extendPair_drop len]
    exact u (by omega)
  refine (answer_one_iff len).mpr ⟨?_,bd,v⟩
  intro x i
  have t := before_last (xs:=xs.take l ++ [a] ++ xs.drop l) (d:=b) (l:=l+1) v
  rw [← List.take_append_drop l xs] at i
  exact t _ ((List.mem_append.mp i).elim
    (fun j => List.mem_append_left _ (List.mem_append_left _ j)) (List.mem_append_right _))

theorem stable_one_iff (len : xs.length = 2*l) :
    StableOne d xs l a b ↔
      Recurs d (extendPair xs l a b) (l+1) ∧ PointerAt xs l b := by
  refine ⟨fun h => ⟨h.2,pointer_of_answer len h.1⟩,?_⟩
  rintro ⟨h,u⟩
  obtain ⟨z,_,t⟩ := h.first
  exact ⟨answer_of_extended len t (h.below _ (List.mem_append_right _
    (List.mem_singleton_self _))) u,h⟩

theorem stable_one_large (len : xs.length = 2*l) (v : 3 ≤ l) :
    StableOne d xs l a b ↔ Recurs d (extendPair xs l a b) (l+1) :=
  (stable_one_iff len).trans ⟨And.left,fun k => ⟨k,fun _ => by omega⟩⟩

end LogicUnity.CrossRepo.ImageCoreCofinalLift

#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.pointer_of_answer
#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.answer_of_extended
#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.stable_one_iff
#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.stable_one_large
