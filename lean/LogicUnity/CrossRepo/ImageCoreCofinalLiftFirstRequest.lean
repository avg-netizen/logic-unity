import LogicUnity.CrossRepo.ImageCoreCofinalLiftSkipStable

/-!
# The least requested point with escaping answers

Fix the roof and head and minimize the requested point over
all recurring suitable rows. At stride at least three this
point is a limit. Every previous point of its request gap
admits a stable answer, after which minimality persists.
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


structure FirstEscape (d p : Ω) (xs : List Ω) (l : ℕ) (x : Ω) : Prop extends
    SingleEscape d p xs l x where
  prior : ∀ a, a < x → ∀ ys m, ¬SingleEscape d p ys m a

theorem first_escape (h : EscapeAt d p) : ∃ xs l x, FirstEscape d p xs l x := by
  let T := {x | ∃ xs l, SingleEscape d p xs l x}
  obtain ⟨xs,l,x,k⟩ := escape_iff_single.mp h
  have ne : T.Nonempty := ⟨x,xs,l,k⟩
  obtain ⟨ys,n,t⟩ := (show ∃ ys n, SingleEscape d p ys n (wellFounded_lt.min T ne)
    from wellFounded_lt.min_mem T ne)
  exact ⟨ys,n,_,t,fun y e _ _ v =>
    wellFounded_lt.not_lt_min T (show y ∈ T from ⟨_,_,v⟩) e⟩

theorem SingleEscape.len (s : SingleEscape d p xs l x) : xs.length = 2*l :=
  by simpa using s.suitable.1

theorem SingleEscape.after_left (s : SingleEscape d p xs l x) (reg : Reg Ω) :
    ∀ y ∈ (xs ++ [d]).take l, crest reg y ≤ x := by
  intro y i
  rw [List.take_append_of_le_length (by have := s.len;omega)] at i
  obtain ⟨j,l,rfl⟩ := List.mem_iff_getElem.mp i
  rw [List.length_take] at l
  rw [List.getElem_take]
  exact s.far reg (lt_min_iff.mp l).1 (List.getElem?_eq_getElem _)

theorem SingleEscape.at_prev (s : SingleEscape d p xs l x) (reg : Reg Ω) (e : a ⋖ x) :
    ReqAt (xs ++ [d]) l [a] := by
  refine ⟨by simp,by simp,?_⟩
  intro t j
  rw [List.mem_singleton.mp j]
  refine ⟨?_,fun y i => e.1.trans ((s.asks.2.2 _ (List.mem_singleton_self _)).2 _ i)⟩
  intro y i
  have k := (run_lt_crest reg y 1).trans_le (s.after_left reg _ i)
  exact (run_cov reg y 0).1.trans_le (le_of_not_gt fun l => e.2 l k)

theorem FirstEscape.stable (s : FirstEscape d p xs l x)
    (k : ReqAt (xs ++ [d]) l [a]) (e : a < x) :
    ∃ b, StableOne d xs l a b := by
  by_contra! t
  exact s.prior _ e _ _ ⟨s.head,s.often,s.suitable,k,t⟩

theorem FirstEscape.advance (s : FirstEscape d p xs l x) (n : 3 ≤ l)
    (k : ReqAt (xs ++ [d]) l [a]) (e : a < x) (v : StableOne d xs l a b) :
    FirstEscape d p (extendPair xs l a b) (l+1) x :=
  ⟨s.toSingleEscape.advance n k e v,s.prior⟩

omit [LinearOrder Ω] [WellFoundedLT Ω] in
theorem extendPair_index (t : xs.length = 2*l) (v : 0 < l) :
    (extendPair xs l a b)[l]? = some a := by
  have e := (expand_pair (us:=[a]) (ys:=[b]) t rfl (j:=0)
    (n:=0) (by have := t;omega) (by simp)).2.2.1
  simpa [extendPair] using e

theorem FirstEscape.full_gap (s : FirstEscape d p xs l x) (reg : Reg Ω) (n : 3 ≤ l)
    (k : ReqAt (xs ++ [d]) l [a]) (e : a < x) : crest reg a ≤ x := by
  obtain ⟨b,t⟩ := s.stable k e
  exact (s.advance n k e t).toSingleEscape.far reg (Nat.lt_succ_self _)
    (extendPair_index s.toSingleEscape.len (by omega))

theorem FirstEscape.limit (s : FirstEscape d p xs l x) (reg : Reg Ω)
    (n : 3 ≤ l) (a : Ω) : ¬ a ⋖ x := by
  intro e
  have v := s.full_gap reg n (s.toSingleEscape.at_prev reg e) e.1
  exact e.2 (run_cov reg a 0).1 ((run_lt_crest reg a 1).trans_le v)

end LogicUnity.CrossRepo.ImageCoreCofinalLift

#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.first_escape
#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.FirstEscape.advance
#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.FirstEscape.full_gap
#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.FirstEscape.limit
