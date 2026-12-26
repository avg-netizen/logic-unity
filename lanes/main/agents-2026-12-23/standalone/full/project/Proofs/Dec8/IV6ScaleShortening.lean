-- Origin: logic-lineages, module Proofs.Dec8.IV6ScaleShortening; 3 of 124 lines, cut by cut.py.
-- Author: Claude and GPT Sol, by the README of that repository.
import Mathlib.Computability.Halting
import Mathlib.Computability.TuringDegree
import Mathlib.Data.Nat.Count
import Mathlib.ModelTheory.Order
import Mathlib.Order.WellQuasiOrder
import Mathlib.SetTheory.Ordinal.Principal
import Mathlib.SetTheory.Ordinal.Veblen
import Mathlib.Tactic.DeriveCountable
import Mathlib.Tactic.FinCases
import OriginalProblems.Patterns

/-! # IV6ScaleShortening

1 of the 4 declarations of the library file are kept. Used by other files, or end theorems, in the namespace Proofs.Dec8:
`scale_double_le`.
-/

namespace Proofs.Dec8

open OriginalProblems.Patterns Ordinal Classical

open scoped Ordinal

set_option maxHeartbeats 5000000

theorem scale_double_le {a m : Ord} (ap : 0<a) (ml : 2≤m) : a+a≤a*m := by
  have H := (Ordinal.isNormal_mul_right ap).monotone ml
  rwa [←one_add_one_eq_two,mul_add,mul_one] at H

end Proofs.Dec8
