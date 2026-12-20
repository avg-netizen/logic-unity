import LogicUnity.CrossRepo.ImageCoreCofinalLiftInheritedRequest

/-!
# Every response to an escaping request is beyond the finite pivot string

If one response were at a finite offset above the pivot, all
proper labels of the expanded truth would be at most that high.
Finite alignment would put the escaping request itself at a
finite offset above the head.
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


theorem SingleEscape.response_floor (s : SingleEscape d a xs l x)
    (reg : Reg Ω) (i : xs[l]? = some b) (u : Reply z xs l [x] [y]) :
    crest reg b ≤ y := by
  by_contra! low
  obtain ⟨n,j⟩ := before_crest low
  have pos : 0 < l := by have := s.suitable.2;omega
  have h : Fact (extendPair xs l x y ++ [z]) (l+1) := u.2
  have len := extendPair_len (a:=x) (b:=y) s.len
  have lim : ∀ p ∈ extendPair xs l x y, p ≤ run reg b n := by
    have pw := (List.pairwise_append.mp (fact_shape h).1).1
    unfold extendPair expand at pw ⊢
    intro p k
    rcases List.mem_append.mp k with g|g
    · exact ((List.pairwise_append.mp pw).2.2 _ g y (by simp)).le.trans j
    exact (List.mem_singleton.mp g).le.trans j
  have hd : (extendPair xs l x y).head? = some a := expand_head pos s.head
  obtain ⟨i',t⟩ := List.getElem?_eq_some_iff.mp i
  have v : (extendPair xs l x y)[l+1]? = some b := (expand_first i').trans (congrArg some t)
  obtain ⟨k,q⟩ := List.getElem?_eq_some_iff.mp v
  rw [List.head?_eq_getElem?,List.getElem?_eq_getElem (by omega),Option.some.injEq] at hd
  have w := bounded_aligned (reg:=reg) (n:=n) h (c:=z) List.getLast?_concat (by simp;omega)
  rw [List.getElem_append_left k,List.getElem_append_left (by omega),hd,q,List.dropLast_concat] at w
  have al := w lim
  unfold Aligned at al
  rw [List.dropLast_concat] at al
  have end_index := extendPair_last (a:=x) (b:=y) s.len
  rw [show l+1+l=l+(l+1) by omega] at end_index
  obtain ⟨m,_,rfl,_⟩ := al l x y (extendPair_index s.len pos) end_index
  exact (run_lt_crest reg a m).not_ge
    (s.far reg pos (by rw [←List.head?_eq_getElem?];exact s.head))

end LogicUnity.CrossRepo.ImageCoreCofinalLift

#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.SingleEscape.response_floor

