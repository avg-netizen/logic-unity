
import LogicUnity.CrossRepo.DotIClosureEdgeLifetimeMinCap
import LogicUnity.CrossRepo.DotIClosureFanMatrix

namespace LogicUnity.CrossRepo.DotIClosureEdgeLifetime
open SubtleOmega SubtleReflection ReflectionCompletion
open ImageCore ImageCoreStageOne ImageCoreNoCrossingCollapse
open ImageCorePosCollapseAndTruncation ImageCoreBlocks ImageCoreCofinalLift
open DotIClosureLinked
universe u
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω]
variable {a b c x : Ω} {xs : List Ω} {l : ℕ}
variable (reg : Reg Ω)
include reg

/-- At the minimal offending pinned head, every nontrivial native
row, of any stride, has at most two right proper labels. -/
theorem EarlierTransfer.row_cap (C : Cut a) (P : Pin a b)
    (E : EarlierTransfer a b) (hd : xs.head?=some b)
    (T : Fact (xs++[c]) l) (n : l<xs.length) :
    xs.length≤l+2 := by
  have n0 : 0<xs.length := by omega
  have head : xs[0]'n0=b := by
    rw [List.head?_eq_getElem?,List.getElem?_eq_getElem n0,Option.some.injEq] at hd
    exact hd
  have R := pivot_triple T (by simp;omega) List.getLast?_concat
  rw [List.getElem_append_left n0,List.getElem_append_left n,head] at R
  have cap := E.roof_cap reg C P R
  by_contra! len
  have pw := (List.pairwise_append.mp (fact_shape T).1).1
  have q : xs[l]'n < xs[l+1]'(by omega) := List.pairwise_iff_getElem.mp pw _ _ _ _ (by omega)
  have r : xs[l+1]'(by omega) < xs[l+2]'(by omega) :=
    List.pairwise_iff_getElem.mp pw _ _ _ _ (by omega)
  have t := before_last T _ (List.getElem_mem (l:=xs) (n:=l+2) (by omega))
  have s1 : run reg (xs[l]'n) 1 ≤ xs[l+1]'(by omega) :=
    le_of_not_gt (fun h=>(run_cov reg _ 0).2 q h)
  have s2 : run reg (xs[l]'n) 2 ≤ xs[l+2]'(by omega) :=
    le_of_not_gt (fun h=>(run_cov reg _ 1).2 (s1.trans_lt r) h)
  exact (s2.trans_lt t).not_ge cap

/-- Even when the shape is Suitable, at such a head there is no
actual singleton request. The two right proper labels exhaust
the interval before the capped roof. This rules out every
non-vacuous completion at the minimal linked offending head. -/
theorem EarlierTransfer.no_single_request (C : Cut a) (P : Pin a b)
    (E : EarlierTransfer a b) (hd : xs.head?=some b)
    (T : Fact (xs++[c]) l) (S : Suitable (xs++[c]) l) :
    ¬ReqAt (xs++[c]) l [x] := by
  intro req
  have size : xs.length=2*l := by have := S.1;simp at this;omega
  have wide := S.2
  have n : l<xs.length := by omega
  have cap := E.row_cap reg C P hd T n
  have len : l=2 := by omega
  have n0 : 0<xs.length := by omega
  have head : xs[0]'n0=b := by
    rw [List.head?_eq_getElem?,List.getElem?_eq_getElem n0,Option.some.injEq] at hd
    exact hd
  have R := pivot_triple T (by simp;omega) List.getLast?_concat
  rw [List.getElem_append_left n0,List.getElem_append_left n,head] at R
  have roof := E.roof_cap reg C P R
  have pw := (List.pairwise_append.mp (fact_shape T).1).1
  have q : xs[l]'n<xs[l+1]'(by omega) :=
    List.pairwise_iff_getElem.mp pw _ _ _ _ (by omega)
  obtain ⟨v,A,_⟩:=fact_steps c xs l T S x req
  have K := (answer_one_iff size).mp A
  have vv : xs[l+1]'(by omega)<v := K.1 _ (List.getElem_mem _)
  have s1 : run reg (xs[l]'n) 1≤xs[l+1]'(by omega) :=
    le_of_not_gt (fun h=>(run_cov reg _ 0).2 q h)
  have s2 : run reg (xs[l]'n) 2≤v :=
    le_of_not_gt (fun h=>(run_cov reg _ 1).2 (s1.trans_lt vv) h)
  exact (s2.trans_lt K.2.1).not_ge roof

#print axioms EarlierTransfer.row_cap
#print axioms EarlierTransfer.no_single_request
end LogicUnity.CrossRepo.DotIClosureEdgeLifetime
