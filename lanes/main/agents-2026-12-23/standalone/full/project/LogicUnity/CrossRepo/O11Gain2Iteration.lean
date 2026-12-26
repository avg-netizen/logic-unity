-- Origin: logic-unity, module LogicUnity.CrossRepo.O11Gain2Iteration; 5 of 235 lines, cut by cut.py.
-- Author: no record of the author, added 2026-12-15.
import LogicUnity.CrossRepo.O11Gain2Rules

/-! # O11Gain2Iteration

1 of the 17 declarations of the library file are kept. Used by other files, or end theorems, in the namespace LogicUnity.CrossRepo.O11Gain2:
`dyCof`.
-/

namespace LogicUnity.CrossRepo.O11Gain2

open Ordinal Order O6Gain2

open scoped Ordinal

variable {α β : Type} {p i : O}

theorem dyCof {f : O → O} (n : Order.IsNormal f) {z : O} (h : z < f ω) :
    ∃ j : ℕ, z < f ((2^j : ℕ) : O) := by
  obtain ⟨y,b,l⟩ := pre n omega0_pos h
  obtain ⟨k,rfl⟩ := lt_omega0.mp b
  exact ⟨k,l _ (Nat.cast_lt.mpr Nat.lt_two_pow_self)⟩

end LogicUnity.CrossRepo.O11Gain2
