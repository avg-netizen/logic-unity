-- Origin: logic-lineages, module Proofs.N61.InitialConservativity; 5 of 155 lines, cut by cut.py.
-- Author: Claude and GPT Sol, by the README of that repository.
import Mathlib.SetTheory.Ordinal.Principal
import OriginalProblems.Patterns

/-! # InitialConservativity

1 of the 9 declarations of the library file are kept. Used by other files, or end theorems, in the namespace Proofs.N61:
`positive_dvd_le`.
-/

namespace Proofs.N61

open Classical OriginalProblems.Patterns Ordinal

open scoped Ordinal

theorem positive_dvd_le {a d : Ord} (ha : 0<a) (h : d∣a) : d≤a := by
  obtain ⟨q,hq⟩ := h
  have h0 : 0<q := pos_of_ne_zero (fun he => ha.ne' (by simpa only [he,mul_zero] using hq))
  rw [hq]
  simpa only [mul_one] using mul_le_mul_right (Order.one_le_iff_pos.mpr h0) d

end Proofs.N61
