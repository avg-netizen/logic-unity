-- Origin: logic-lineages, module Proofs.N61.MixedEncode; 9 of 154 lines, cut by cut.py.
-- Author: Claude and GPT Sol, by the README of that repository.
import Mathlib.Computability.Halting
import Mathlib.Computability.TuringDegree
import Mathlib.Data.Nat.Count
import Mathlib.ModelTheory.Order
import Mathlib.Order.WellQuasiOrder
import Mathlib.SetTheory.Ordinal.Principal
import Mathlib.SetTheory.Ordinal.Rank
import Mathlib.SetTheory.Ordinal.Veblen
import Mathlib.Tactic.DeriveCountable
import Mathlib.Tactic.FinCases

/-! # MixedEncode

2 of the 16 declarations of the library file are kept. Used by other files, or end theorems, in the namespace Proofs.N61:
`bitList`, `bitList_testBit`.
-/

namespace Proofs.N61

open Classical Ordinal

def bitList : List ℕ → ℕ
  | [] => 0
  | a::as => 2^a ||| bitList as

theorem bitList_testBit (is : List ℕ) (i : ℕ) : (bitList is).testBit i = true ↔ i∈is := by
  induction is with
  | nil => simp [bitList]
  | cons a as ih =>
    simp only [bitList,Nat.testBit_or,Nat.testBit_two_pow,Bool.or_eq_true,decide_eq_true_eq,ih,List.mem_cons]
    rw [eq_comm (a := a) (b := i)]

end Proofs.N61
