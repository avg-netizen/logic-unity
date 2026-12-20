import LogicUnity.CrossRepo.ImageCoreCofinalLiftSingleCoinduction

/-!
# Escaping answers always occur for a single requested point

At any roof and head, an arbitrary escaping request exists
exactly when some recurring suitable proper list has a one-point
request with no stable one-point answer. No core assumption is
needed. This keeps the head and roof unchanged.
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


def StableOne (d : Ω) (xs : List Ω) (l : ℕ) (a b : Ω) : Prop :=
  Answer (BelowR Fact d) (xs ++ [d]) l [a] [b] ∧ Recurs d (extendPair xs l a b) (l+1)

structure SingleEscape (d p : Ω) (xs : List Ω) (l : ℕ) (a : Ω) : Prop where
  head : xs.head? = some p
  often : Recurs d xs l
  suitable : Suitable (xs ++ [d]) l
  asks : ReqAt (xs ++ [d]) l [a]
  no : ∀ b, ¬StableOne d xs l a b

theorem SingleEscape.escapes (s : SingleEscape d p xs l a) : Escapes d xs l [a] := by
  refine escaping (s.often.below _ (List.mem_of_head? s.head)) (by simpa using s.suitable.1) ?_
  rintro ⟨ys,t,k⟩
  obtain ⟨b,rfl⟩ := List.length_eq_one_iff.mp t.1
  exact s.no _ ⟨t,k⟩

theorem SingleEscape.escape (s : SingleEscape d p xs l a) : EscapeAt d p :=
  ⟨_,_,_,s.head,s.often,s.suitable,s.asks,s.escapes⟩

theorem stable_of_single (u : ∀ xs l a, ¬ SingleEscape d p xs l a) : StableAnswers d p := by
  let P (xs : List Ω) (l : ℕ) := xs.head? = some p ∧ Recurs d xs l
  have v : OneStep d P := by
    intro xs l h s a e
    have t : ∃ b, StableOne d xs l a b := by
      by_contra! z
      exact u _ _ _ ⟨h.1,h.2,s,e,z⟩
    obtain ⟨b,k,m⟩ := t
    exact ⟨b,k,expand_head (by have := s.2;omega) h.1,m⟩
  intro xs l i r s us e
  obtain ⟨ys,k,_,t⟩ := v.all (xs:=xs) (l:=l) ⟨i,r⟩ s e
  exact ⟨ys,k,t⟩

theorem escape_iff_single : EscapeAt d p ↔ ∃ xs l a, SingleEscape d p xs l a := by
  refine ⟨?_,fun ⟨_,_,_,v⟩ => v.escape⟩
  rintro ⟨xs,l,us,i,r,s,e,k⟩
  by_contra! t
  obtain ⟨ys,u,v⟩ := stable_of_single t _ _ i r s _ e
  exact k.unstable (by simpa using s.1) u v

theorem SingleEscape.fresh (s : SingleEscape d p xs l a)
    (z : q < d) (F : Finset Ω) :
    ∃ y < d, q < y ∧ Fact (xs ++ [y]) l ∧
      ∃ b, b ∉ F ∧ Reply y xs l [a] [b] := by
  obtain ⟨y,t,h,v,ys,k,x,j,e⟩ := s.escapes.fresh s.often s.suitable s.asks z F
  obtain ⟨b,rfl⟩ := List.length_eq_one_iff.mp k.1.1
  exact ⟨_,t,h,v,b,(List.mem_singleton.mp j) ▸ e,k⟩

theorem SingleEscape.far (s : SingleEscape d p xs l a) (reg : Reg Ω)
    (i : n < l) (j : xs[n]? = some x) : crest reg x ≤ a := by
  obtain ⟨y,t,k⟩ := escaping_long reg s.escapes s.often s.suitable s.asks i j
  exact k.trans_eq (List.mem_singleton.mp t)

end LogicUnity.CrossRepo.ImageCoreCofinalLift

#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.SingleEscape.escapes
#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.stable_of_single
#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.escape_iff_single
#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.SingleEscape.fresh
#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.SingleEscape.far

