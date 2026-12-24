
import LogicUnity.CrossRepo.DotIClosureSignedSpliceLossChain
import Mathlib.SetTheory.Ordinal.Arithmetic

namespace LogicUnity.CrossRepo.DotIClosureSignedSplice
open SubtleOmega SubtleReflection ReflectionCompletion
open ImageCore ImageCoreStageOne ImageCoreNoCrossingCollapse
open ImageCorePosCollapseAndTruncation ImageCoreBlocks ImageCoreCofinalLift
open DotIClosureLinked
open Filter Order
universe u
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω]
variable {q : Ω} {W : List Ω} {l : ℕ}

/-- Type-valued native negative derivation. BadOne is its
propositional shadow; the children are all actual native Answers. -/
inductive BadTree (q : Ω) : List Ω→ℕ→Type u
  | basic {W : List Ω} {l : ℕ}
      (N : ¬Basic (BelowR Fact q) q (W++[q]) l) : BadTree q W l
  | ask {W : List Ω} {l : ℕ} {x : Ω}
      (s : Suitable (W++[q]) l) (R : ReqAt (W++[q]) l [x])
      (children : ∀ y,Answer (BelowR Fact q) (W++[q]) l [x] [y]→
        BadTree q (extendPair W l x y) (l+1)) : BadTree q W l

theorem BadTree.sound (T : BadTree q W l) : BadOne q W l := by
  induction T with
  | basic N=>exact .basic N
  | ask s R _ ih=>exact .ask s R ih

theorem BadTree.exists_of_bad (P : BadOne q W l) : Nonempty (BadTree q W l) := by
  classical
  induction P with
  | basic N=>exact ⟨.basic N⟩
  | ask s R _ ih=>exact ⟨.ask s R (fun y A=>Classical.choice (ih y A))⟩

noncomputable def BadTree.height : {W : List Ω}→{l : ℕ}→BadTree q W l→Ordinal.{u}
  | _,_,.basic _=>0
  | W,l,.ask (x:=x) _ _ ch=>
      ⨆ y : {y : Ω // Answer (BelowR Fact q) (W++[q]) l [x] [y]},
        succ (ch y.1 y.2).height

open Classical in
noncomputable def badCost (q : Ω) (W : List Ω) (l : ℕ) : Ordinal.{u} :=
  if h : Nonempty (BadTree q W l) then
    wellFounded_lt.min (Set.range (@BadTree.height Ω _ _ q W l))
      (by obtain ⟨T⟩:=h;exact ⟨T.height,Set.mem_range_self T⟩)
  else 0

theorem badCost_le (T : BadTree q W l) : badCost q W l≤T.height := by
  rw [badCost,dif_pos ⟨T⟩]
  exact wellFounded_lt.min_le (Set.mem_range_self T)

theorem badCost_attained (N : ¬Fact (W++[q]) l) :
    ∃ T : BadTree q W l,T.height=badCost q W l := by
  have H := BadTree.exists_of_bad (BadOne.complete N)
  rw [badCost,dif_pos H]
  have ne : (Set.range (@BadTree.height Ω _ _ q W l)).Nonempty := by
    obtain ⟨T⟩:=H;exact ⟨T.height,Set.mem_range_self T⟩
  exact wellFounded_lt.min_mem (Set.range (@BadTree.height Ω _ _ q W l)) ne

/-- At a Basic-true negative row choose a request from a
least-ordinal-height derivation. Every actual successful
intermediate Answer has strictly smaller least negative rank. -/
theorem rank_blocked (N : ¬Fact (W++[q]) l)
    (B : Basic (BelowR Fact q) q (W++[q]) l) :
    ∃ x,Suitable (W++[q]) l ∧ ReqAt (W++[q]) l [x] ∧
      ∀ y,Answer (BelowR Fact q) (W++[q]) l [x] [y] →
        ¬Fact (extendPair W l x y++[q]) (l+1) ∧
        badCost q (extendPair W l x y) (l+1)<badCost q W l := by
  obtain ⟨T,h⟩:=badCost_attained N
  cases T with
  | basic no=>exact (no B).elim
  | @ask W l x s R ch=>
    refine ⟨x,s,R,?_⟩
    intro y A
    refine ⟨(ch y A).sound.sound,?_⟩
    rw [←h,BadTree.height]
    exact (badCost_le (ch y A)).trans_lt ((lt_succ _).trans_le
      (Ordinal.le_iSup (fun y : {y : Ω // Answer (BelowR Fact q) (W++[q]) l [x] [y]}=>
        succ (ch y.1 y.2).height) ⟨y,A⟩))

#print axioms BadTree.sound
#print axioms BadTree.exists_of_bad
#print axioms badCost_attained
#print axioms rank_blocked
end LogicUnity.CrossRepo.DotIClosureSignedSplice
