import LogicUnity.CrossRepo.ImageCoreCofinalLiftVariationHeads

/-!
# A failed recurring completion inherits a one-point obstruction

One-point coinduction can keep the original prefix on each side
of the request interval. Thus every failed recurring completion has
an escaping request at the original pivot, after those prefixes.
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


structure ExtendsPairs (xs : List Ω) (l : ℕ) (ys : List Ω) (m : ℕ) : Prop where
  left : ∀ z ∈ xs.take l, z ∈ ys.take m
  right : ∀ z ∈ xs.drop l, z ∈ ys.drop m
  pivot : xs[l]? = ys[m]?

omit [LinearOrder Ω] [WellFoundedLT Ω] in
theorem ExtendsPairs.next (v : ExtendsPairs xs l ys m)
    (len : ys.length = 2*m) (pos : 0 < m) (a b : Ω) :
    ExtendsPairs xs l (extendPair ys m a b) (m+1) := by
  refine ⟨?_,?_,?_⟩
  · rw [(extendPair_split len).1]
    exact fun _ i => List.mem_append_left _ (v.left _ i)
  · rw [(extendPair_split len).2]
    exact fun _ i => List.mem_append_left _ (v.right _ i)
  have i : m < ys.length := by omega
  rw [v.pivot,List.getElem?_eq_getElem i]
  exact (expand_first (us:=[a]) (ys:=[b]) i).symm

theorem RecurringFailure.extends (s : RecurringFailure d xs l)
    (hd : xs.head? = some a) :
    ∃ ys m x, ExtendsPairs xs l ys m ∧ SingleEscape d a ys m x := by
  by_contra! no
  let P (ys : List Ω) (m : ℕ) :=
    ExtendsPairs xs l ys m ∧ ys.head? = some a ∧ Recurs d ys m
  have step : OneStep d P := by
    rintro ys m ⟨v,i,r⟩ h x k
    have u : ∃ y, StableOne d ys m x y := by
      by_contra! w
      exact no _ _ _ v ⟨i,r,h,k,w⟩
    obtain ⟨y,t,w⟩ := u
    have len : ys.length = 2*m := by simpa using h.1
    have p : 0 < m := by have := h.2;omega
    exact ⟨y,t,v.next len p x y,expand_head p i,w⟩
  exact s.2 (single_coinduct step (fun _ _ h => h.2.2.basic)
    ⟨⟨fun _ i => i,fun _ i => i,rfl⟩,hd,s.1⟩)

theorem SingleEscape.before_pivot (s : SingleEscape d a xs l x)
    (v : xs[l]? = some b) : x < b := by
  have i : b ∈ (xs ++ [d]).drop l := by
    rw [List.drop_append_of_le_length (by have := s.len;omega)]
    apply List.mem_append_left
    apply List.mem_of_getElem? (i:=0)
    rwa [List.getElem?_drop,Nat.add_zero]
  exact (s.asks.2.2 _ (List.mem_singleton_self _)).2 _ i

theorem RecurringFailure.left_gap (s : RecurringFailure d xs l)
    (reg : Reg Ω) (i : xs[l]? = some b) (j : x ∈ xs.take l) :
    crest reg x < b := by
  have ne : xs ≠ [] := by intro w; simp [w] at j
  obtain ⟨ys,m,t,v,k⟩ := s.extends (List.head?_eq_some_head ne)
  have q : x ∈ (ys ++ [d]).take m := by
    rw [List.take_append_of_le_length (by have := k.len;omega)]
    exact v.left _ j
  exact (k.after_left reg _ q).trans_lt (k.before_pivot (v.pivot.symm.trans i))

end LogicUnity.CrossRepo.ImageCoreCofinalLift

#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.ExtendsPairs.next
#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.RecurringFailure.extends
#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.SingleEscape.before_pivot
#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.RecurringFailure.left_gap

