import LogicUnity.CrossRepo.RoadCrossRootOpsCountForm

namespace LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen
open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw RawBLPWellFormed RawPointerWords
open LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA2
open RawStableFrontier RawCallOrder RawLiteralReach RawRankCutCertificates
open RawMacroLeaves (Ranked)
open BOPath BOPath.Above BOPath.Above.Words BOPath.Above.Product PointerCover.Stack
open BOPath.Successor
open Alexander313.Carlson (coreBound)
open Order (IsNormal)
open TransfiniteVeblenCodeSem (Diag FixAll sec_zero_coef sec_fix base_fix_of_sec diag_eq_self_iff)
open Mixed.Normal
open Trial
open scoped Ordinal
private abbrev O := Ordinal.{0}

open LogicUnity.CrossRepo.RoadCrossRoot.Walk
local notation "εF" => (fun a : O => ε_ a)
open Order (IsSuccLimit)
open Function (iterate_succ_apply iterate_succ_apply')

variable {P Q R U V X Y H : Pat} {a b x y : O} {i j k l m n N : ℕ} {xs ys zs : List ℕ}

/-! ## Calls on tapes with a last row written out -/

theorem last_call {t : Row} (h : P.length ≠ 1) (fit : l+2 ≤ t.length) (ea : fromEnd t (l+2) = i) (eb : fromEnd t (l+1) = j) (pos : 1 ≤ i) (jP : j ≤ P.length+1) :
    copied (P++[(t,l)]) = (optMap (fun r : Row × ℕ => (ap r.1 t l).map (fun s => (s,r.2))) ((P.drop (i-1)).take (j-i))).map (P ++ ·) := by
  unfold copied
  rw [if_neg (by rw [List.length_append,List.length_singleton]; omega),List.getLast?_concat]
  dsimp only
  unfold copiedWith
  rw [ea,eb,if_neg (by omega),List.dropLast_concat]
  have key : ((P++[(t,l)]).drop (i-1)).take (j-i) = (P.drop (i-1)).take (j-i) := by
    rw [List.drop_append,List.take_append]
    by_cases q : j-i-(P.drop (i-1)).length = 0
    · rw [q,List.take_zero,List.append_nil]
    · rw [List.length_drop] at q; exfalso; omega
  rw [key]

/-- The row of a successor at place `n`. -/
abbrev sR (n : ℕ) : Row × ℕ := ([0,1,2,n,n+1],2)
/-- The row that is a child of row `n`, at place `n+1`. -/
abbrev kR (n : ℕ) : Row × ℕ := ([n,n+1,n+2],1)

theorem case_sR (h : base <+: P) (e : P.length+1 = n) : Raw.case (P++[sR n]) = .successor := by
  obtain ⟨D,rfl⟩ := h
  have l2 : (base++D).length = D.length+2 := by simp [base]
  have c : copied ((base++D)++[sR n]) ≠ none := by
    rw [last_call (i:=1) (j:=2) (by omega) (by simp) (by simp [fromEnd]) (by simp [fromEnd]) le_rfl (by omega)]
    have : ((base++D).drop (1-1)).take (2-1) = [([0,1,2],1)] := rfl
    rw [this]
    have n2 : 2 < n := by omega
    simp [optMap,ap,fromEnd,apEntry]
  unfold Raw.case
  rw [if_neg (by rw [List.length_append,l2,List.length_singleton]; omega),if_neg c]
  unfold kind
  rw [if_neg (by rw [List.length_append,l2,List.length_singleton]; omega),List.getLast?_concat]
  simp
theorem case_kR (e : P.length+1 = n) (n3 : 3 ≤ n) : Raw.case (P++[sR n]++[kR n]) = .M ∧ copied (P++[sR n]++[kR n]) = some (P++[sR n]++[sR (n+1)]) := by
  have c : copied (P++[sR n]++[kR n]) = some (P++[sR n]++[sR (n+1)]) := by
    have len : (P++[sR n]).length = n := by rw [List.length_append,List.length_singleton,e]
    rw [last_call (i:=n) (j:=n+1) (by omega) (by simp) (by simp [fromEnd]) (by simp [fromEnd]) (by omega) (by omega)]
    have : ((P++[sR n]).drop (n-1)).take (n+1-n) = [sR n] := by
      rw [List.drop_left' (by omega),Nat.add_sub_cancel_left]; rfl
    rw [this]
    have a0 : 0 < n := by omega
    have a1 : 1 < n := by omega
    have a2 : 2 < n := by omega
    simp [optMap,ap,fromEnd,apEntry,a0,a1,a2]
    trace_state; sorry
  refine ⟨?_,c⟩
  have len : (P++[sR n]++[kR n]).length = n+1 := by simp only [List.length_append,List.length_singleton]; omega
  unfold Raw.case
  rw [if_neg (by omega),if_neg (by rw [c]; simp)]
  unfold kind
  rw [if_neg (by omega),List.getLast?_concat]
  simp

end LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen
