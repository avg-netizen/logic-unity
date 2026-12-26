-- Origin: logic-unity, module LogicUnity.CrossRepo.RnSigmaExactUnconditional; 12 of 2192 lines, cut by cut.py.
-- Author: no record of the author, added 2026-12-16.
import Mathlib.SetTheory.Ordinal.Notation
import LogicUnity.CrossRepo.RnTopPoint

/-! # RnSigmaExactUnconditional

1 of the 75 declarations of the library file are kept. Used by other files, or end theorems, in the namespace LogicUnity.CrossRepo.RnSigmaExactUnconditional:
`omega_mul_lim`.
-/

namespace LogicUnity.CrossRepo.RnSigmaExactUnconditional

open Classical Ordinal OriginalProblems.Patterns

open scoped Ordinal

variable {rows : Rows}

local notation "eT" => LogicUnity.CrossRepo.RnTopPoint.e

local notation "wT" => LogicUnity.CrossRepo.RnTopPoint.w

theorem omega_mul_lim {q : Ord} (_hq : 0 < q) : ∀ x < ω * q, x + 1 < ω * q := by
  intro x hx
  have hq' : x / ω < q := by
    by_contra hge
    exact not_le.2 hx ((mul_le_mul' le_rfl (not_lt.1 hge)).trans (Ordinal.mul_div_le x ω))
  have hr : x % ω < ω := Ordinal.mod_lt x omega0_pos.ne'
  have hr1 : x % ω + 1 < ω := isSuccLimit_omega0.succ_lt hr
  calc x + 1 = ω * (x / ω) + (x % ω + 1) := by
        rw [← add_assoc, Ordinal.div_add_mod]
    _ < ω * (x / ω) + ω := (add_lt_add_iff_left _).2 hr1
    _ = ω * (x / ω + 1) := (mul_add_one ω _).symm
    _ ≤ ω * q := mul_le_mul' le_rfl (Order.add_one_le_of_lt hq')

end LogicUnity.CrossRepo.RnSigmaExactUnconditional
