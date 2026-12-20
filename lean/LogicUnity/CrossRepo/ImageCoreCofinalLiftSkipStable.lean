import LogicUnity.CrossRepo.ImageCoreCofinalLiftSkipStep

/-!
# Stability transfers back past a previously answered request

At stride at least three, every stable answer at a later
requested point remains stable when an earlier pair is removed.
Hence a failure at a fixed point persists after any number of
stable advances to its left.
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


theorem StableOne.ask_later (v : StableOne d xs l a b)
    (len : xs.length = 2*l) (n : 0 < l) (t : ReqAt (xs ++ [d]) l [a])
    (u : ReqAt (xs ++ [d]) l [x]) (e : a < x) :
    ReqAt (extendPair xs l a b ++ [d]) (l+1) [x] := by
  apply req_rest len n _ (by simp) ((answer_one_iff len).mp v.1).1
  refine ⟨by simp,by simp [e],?_⟩
  intro y i
  rcases List.mem_cons.mp i with rfl|j
  · exact t.2.2 _ (List.mem_singleton_self _)
  exact u.2.2 _ j

theorem StableOne.skip (v : StableOne d xs l a b)
    (len : xs.length = 2*l) (n : 3 ≤ l) (t : ReqAt (xs ++ [d]) l [a]) (e : a < x)
    (w : StableOne d (extendPair xs l a b) (l+1) x y) :
    StableOne d xs l x y := by
  refine ⟨?_,skip_often len (by omega) t e v w⟩
  let A := xs.take l
  let B := xs.drop l
  have ca : A.length = l := by simp [A,len];omega
  have cb : B.length = l := by simp [B,len];omega
  have left := (t.2.2 _ (List.mem_singleton_self _)).1
  rw [List.take_append_of_le_length (by omega)] at left
  have sub := insert_pair (show 2 ≤ A.length by omega) left B b
  have k := w.1
  have split : extendPair xs l a b = A ++ [a] ++ (B ++ [b]) := List.append_assoc ..
  rw [split,← show (A ++ [a]).length = l+1 by simp [ca]] at k
  have m := sub.answer (by simp [ca,cb]) (by omega) (by omega) k
  rw [ca,show A ++ B = xs from List.take_append_drop ..] at m
  exact m

theorem SingleEscape.advance (s : SingleEscape d p xs l x)
    (n : 3 ≤ l) (t : ReqAt (xs ++ [d]) l [a]) (e : a < x)
    (v : StableOne d xs l a b) :
    SingleEscape d p (extendPair xs l a b) (l+1) x := by
  have len : xs.length = 2*l := by simpa using s.suitable.1
  exact ⟨expand_head (by omega) s.head,v.2,⟨by simp [extendPair_len len],by omega⟩,
    v.ask_later len (by omega) t s.asks e,fun _ w => s.no _ (v.skip len n t e w)⟩

end LogicUnity.CrossRepo.ImageCoreCofinalLift

#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.StableOne.ask_later
#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.StableOne.skip
#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.SingleEscape.advance

