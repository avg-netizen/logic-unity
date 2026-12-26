-- Origin: logic-unity, module LogicUnity.CrossRepo.O6Gain2Trace; 7 of 210 lines, cut by cut.py.
-- Author: no record of the author, added 2026-12-15.
import Mathlib.Tactic
import Proofs.Dec8.IV6PolynomialMultiplier
import Proofs.N61.EpsilonBoundary

/-! # O6Gain2Trace

6 of the 31 declarations of the library file are kept. Used by other files, or end theorems, in the namespace LogicUnity.CrossRepo.O6Gain2:
`O`, `E`, `ep`, `big`, `plus`, `pow`.
-/

namespace LogicUnity.CrossRepo.O6Gain2

open Ordinal Order OriginalProblems.Patterns Proofs.Dec8 Proofs.N61 Proofs.N27

open scoped Ordinal Classical

abbrev O := Ordinal.{0}

abbrev E (a : O) := ω ^ a = a

variable {a b p q c : O} {F G k : O → O}

theorem ep (e : E a) : 0 < a := Proofs.N61.epsilon_pos e

theorem big (e : E a) : 1 < a := one_lt_omega0.trans (omega_lt_of_epsilon e)

theorem plus (e : E a) : IsPrincipal (·+·) a := e ▸ isPrincipal_add_omega0_opow _

theorem pow (e : E a) (h : b < a) : ω ^ b < a :=
  ((isNormal_opow one_lt_omega0).strictMono h).trans_eq e

end LogicUnity.CrossRepo.O6Gain2
