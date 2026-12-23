import LogicUnity.CrossRepo.RoadCrossRootLeafChain

/-!
# CROSS-ROOT: long chains from short tapes

Checked by the kernel, with `T3 = (0,1,2)(0,1,2,3)(2,3,4)` and
`T4 = (0,1,2)(0,1,2,3)(1,3,4)(1,2,4,5)`:

* `t3_chain`: the chain of `T3` (three rows) ends at the empty tape after exactly 19 calls.
* `t4_chain`: the chain of `T4` (four rows) ends there after exactly 376 calls.
* `t3_in`, `t4_in`: both tapes lie in `OrdZ`. `moves_three`, `moves_four`: a number that bounds the
  calls of all ranked tapes with at most three (four) rows is at least 20 (377).
* `n4_out`: `T3` followed by `(0,1,2,3,4,5)/3` is valid, the search ends on it with the answer no,
  and it lies outside `OrdL` and `OrdZ`.
-/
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
open LogicUnity.CrossRepo.DotCrossRootJunkWord (Clear)

def T3 : Pat := base ++ [([2,3,4],1)]
def T4 : Pat := base ++ [([1,3,4],1),([1,2,4,5],1)]

theorem t3_chain : uch 19 T3 = some base := by decide +kernel
theorem t4_chain : uch 376 T4 = some base := by decide +kernel
theorem t3_valid : Valid T3 := valid_iff_syntax.mpr (by decide +kernel)
theorem t4_valid : Valid T4 := valid_iff_syntax.mpr (by decide +kernel)

theorem base_valid : Valid base := valid_iff_syntax.mpr (by decide +kernel)

theorem base_clear : Clear base := by
  intro Q h
  rcases reaches_head h with rfl|⟨m,R,e,_⟩
  · decide
  · simp [rawStep,show Raw.case base = .zero by decide] at e

theorem base_in : OrdZ base := .clear base_valid base_clear
theorem t3_in : OrdZ T3 := .chain 19 t3_valid t3_chain base_in
theorem t4_in : OrdZ T4 := .chain 376 t4_valid t4_chain base_in

theorem moves_low {T : Pat} {n L B : ℕ} (h : uch n T = some base) (i : OrdZ T) (l : T.length ≤ L)
    (b : ∀ P, Valid P → Ranked P → P.length ≤ L → uch B P = none) : n < B := by
  by_contra c
  have := uch_none (not_lt.mp c) (b T i.valid i.toL.ranked l)
  rw [h] at this; cases this

theorem moves_three {B : ℕ} (b : ∀ P, Valid P → Ranked P → P.length ≤ 3 → uch B P = none) :
    20 ≤ B := moves_low t3_chain t3_in (by decide) b

theorem moves_four {B : ℕ} (b : ∀ P, Valid P → Ranked P → P.length ≤ 4 → uch B P = none) :
    377 ≤ B := moves_low t4_chain t4_in (by decide) b

/-- `(0,1,2)(0,1,2,3)(2,3,4)(0,1,2,3,4,5)/3`. -/
def N4 : Pat := T3 ++ [([0,1,2,3,4,5],3)]

theorem n4_valid : Valid N4 := valid_iff_syntax.mpr (by decide +kernel)

def isNo : Ans → Bool
  | some none => true
  | _ => false

theorem isNo_eq : ∀ {r : Ans}, isNo r = true → r = some none
  | none, h => by cases h
  | some none, _ => rfl
  | some (some _), h => by cases h

theorem n4_no : askF 2 N4 = some none := isNo_eq (by decide +kernel)
theorem n4_ends : Ends N4 := ⟨2,by rw [n4_no]; rfl⟩
theorem n4_notL : ¬ OrdL N4 := fun h => askF_ordL h 2 n4_no
theorem n4_out : ¬ OrdZ N4 := fun h => n4_notL h.toL

end LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.n4_out
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.t3_in
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.t4_in
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.moves_four
