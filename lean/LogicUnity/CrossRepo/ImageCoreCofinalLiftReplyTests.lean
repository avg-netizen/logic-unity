import LogicUnity.CrossRepo.ImageCoreCofinalLiftShiftWitness

/-!
# A missing singleton reply as a positive extension test

A row satisfying both reflection clauses but failing completion
already lacks an actual reply at a single requested point in
its own gap. The request and original parameters are held fixed
when the condition is tested in a positive image.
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


open CompletionLos (Keeps)

def RepliesAt (c : Ω) (xs : List Ω) (l : ℕ) (a : Ω) (f : Ω → Ω) :=
  ∃ b, Reply (f c) (xs.map f) l [f a] [b]

theorem fact_iff_one_reply : Fact (xs ++ [c]) l ↔
    Basic (BelowR Fact c) c (xs ++ [c]) l ∧ (Suitable (xs ++ [c]) l →
      ∀ a, ReqAt (xs ++ [c]) l [a] → ∃ b, Reply c xs l [a] [b]) := by
  let P (xs : List Ω) (l : ℕ) := Basic (BelowR Fact c) c (xs ++ [c]) l ∧
    (Suitable (xs ++ [c]) l → ∀ a, ReqAt (xs ++ [c]) l [a] → ∃ b, Reply c xs l [a] [b])
  have one (ys n) (v : Fact (ys ++ [c]) n) : P ys n :=
    ⟨(fact_unfold (c:=c) (by simp) v).1,fact_steps c _ _ v⟩
  refine ⟨one _ _,single_coinduct (P:=P) ?_ (fun _ _ h => h.1)⟩
  intro ys n p s x i
  obtain ⟨y,h,t⟩ := p.2 s _ i
  exact ⟨y,h,one _ _ t⟩

omit [WellFoundedLT Ω] in
theorem ask_inside (s : Suitable (xs ++ [c]) l) (v : ReqAt (xs ++ [c]) l [a])
    (lim : ∀ z ∈ xs, d < z ∧ z < c) : d < a ∧ a < c := by
  have n : xs.length = 2*l := by simpa using s.1
  have j := s.2
  obtain ⟨p,q⟩ := v.2.2 _ (List.mem_singleton_self _)
  rw [List.take_append_of_le_length (by omega)] at p
  rw [List.drop_append_of_le_length (by omega)] at q
  have u : xs[0]'(by omega) ∈ xs.take l := by
    have i := List.getElem_mem (l:=xs.take l) (n:=0) (by simp;omega)
    simpa using i
  exact ⟨(lim _ (List.mem_of_mem_take u)).1.trans (p _ u),
    q c (List.mem_append_right _ (List.mem_singleton_self _))⟩

theorem missing_reply (v : Basic (BelowR Fact c) c (xs ++ [c]) l)
    (lim : ∀ z ∈ xs, d < z ∧ z < c) (no : ¬Fact (xs ++ [c]) l) :
    Suitable (xs ++ [c]) l ∧ ∃ a, d < a ∧ a < c ∧ ReqAt (xs ++ [c]) l [a] ∧
      ¬RepliesAt c xs l a id := by
  have t : ¬ (Suitable (xs ++ [c]) l → ∀ a, ReqAt (xs ++ [c]) l [a] →
      ∃ b, Reply c xs l [a] [b]) := fun e => no (fact_iff_one_reply.mpr ⟨v,e⟩)
  push Not at t
  obtain ⟨s,a,j,u⟩ := t
  have h := ask_inside s j lim
  refine ⟨s,a,h.1,h.2,j,?_⟩
  rintro ⟨b,k⟩
  simp only [List.map_id,id] at k
  exact u _ k

theorem reply_in_image (s : Suitable (xs ++ [c]) l) (v : ReqAt (xs ++ [c]) l [a])
    (sub : ∀ x ∈ xs ++ [c], x ∈ H) (i : a ∈ H) (k : PosCopy d H f)
    (t : Fact ((xs ++ [c]).map f) l) : RepliesAt c xs l a f := by
  have m : ∀ x ∈ (xs ++ [c]) ++ [a], x ∈ H := by
    intro x j
    rcases List.mem_append.mp j with u|u
    exacts [sub _ u,(List.mem_singleton.mp u).symm ▸ i]
  have h : Keeps ((xs ++ [c]) ++ [a]) f := by
    intro x r y j
    refine ⟨k.1 _ (m _ r) _ (m _ j),fun l => lt_of_not_ge fun z => ?_⟩
    exact z.eq_or_lt.elim (fun e => l.ne (congrArg f e.symm))
      (fun e => l.not_gt (k.1 _ (m _ j) _ (m _ r) e))
  have q := (h.reqAt (xs:=xs ++ [c]) (us:=[a]) (fun _ i => List.mem_append_left _ i)
    (fun _ i => List.mem_append_right _ i) l).mpr v
  simp only [List.map_append,List.map_cons,List.map_nil] at t q
  have u : Suitable (xs.map f ++ [f c]) l :=
    ⟨by simpa using s.1,s.2⟩
  exact (fact_iff_one_reply.mp t).2 u _ q

end LogicUnity.CrossRepo.ImageCoreCofinalLift

#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.fact_iff_one_reply
#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.missing_reply
#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.reply_in_image
