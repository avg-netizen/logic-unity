import LogicUnity.CrossRepo.ImageCoreCofinalLiftSinglePointer

/-!
# Immediate next requests have a unique response

After any one-point answer that recurs, a legal request for
the very next point must have a recurring answer. Pairing
forces it to be the very next point after the old response.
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


omit [LinearOrder Ω] [WellFoundedLT Ω] in
theorem extendPair_last (len : xs.length = 2*l) :
    (extendPair xs l a b)[l+1+l]? = some b := by
  have e : (xs.take l ++ [a] ++ xs.drop l).length = l+1+l := by simp [len];omega
  rw [extendPair,expand,List.getElem?_append_right e.le,e,Nat.sub_self]
  rfl

theorem StableOne.adjacent (v : StableOne d (extendPair xs l a b) (l+1) x y)
    (reg : Reg Ω) (len : xs.length = 2*l) (pos : 0 < l) (e : a ⋖ x) : b ⋖ y := by
  have n := extendPair_len (a:=a) (b:=b) len
  obtain ⟨z,_,h⟩ := v.2.first
  have k : Reply z (extendPair xs l a b) (l+1) [x] [y] :=
    ⟨answer_smaller n v.1 (before_last h),h⟩
  have p : Paired a b x y := by
    have j := paired_reply n k (j:=l) (n:=0) (by omega) (by simp)
    obtain ⟨i,w⟩ := List.getElem?_eq_some_iff.mp
      (extendPair_index (a:=a) (b:=b) len pos)
    obtain ⟨t,q⟩ := List.getElem?_eq_some_iff.mp
      (extendPair_last (a:=a) (b:=b) len)
    rw [w,q] at j
    exact j
  have m := p.bound reg (n:=1) (le_of_not_gt fun g => e.2 (run_cov reg a 0).1 g)
  have t := ((answer_one_iff n).mp v.1).1 b
    (List.mem_append_right _ (List.mem_singleton_self _))
  exact ⟨t,fun _ h l => (cov_step reg b).2 h (l.trans_le m)⟩

theorem StableOne.next (v : StableOne d xs l a b)
    (reg : Reg Ω) (len : xs.length = 2*l) (n : 2 ≤ l)
    (i : xs.head? = some p) (t : ReqAt (xs ++ [d]) l [a])
    (u : ReqAt (xs ++ [d]) l [x]) (e : a ⋖ x) :
    ∃ y, b ⋖ y ∧ StableOne d (extendPair xs l a b) (l+1) x y := by
  have s : ∃ y, StableOne d (extendPair xs l a b) (l+1) x y := by
    by_contra! k
    have bad : SingleEscape d p (extendPair xs l a b) (l+1) x :=
      ⟨expand_head (by omega) i,v.2,⟨by simp [extendPair_len len],by omega⟩,
        v.ask_later len (by omega) t u e.1,k⟩
    have w := bad.far reg (Nat.lt_succ_self _) (extendPair_index len (by omega))
    exact e.2 (run_cov reg a 0).1 ((run_lt_crest reg a 1).trans_le w)
  obtain ⟨y,k⟩ := s
  exact ⟨_,k.adjacent reg len (by omega) e,k⟩

end LogicUnity.CrossRepo.ImageCoreCofinalLift

#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.StableOne.adjacent
#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.StableOne.next
