-- Origin: logic-unity, module LogicUnity.CrossRepo.O11Gain2Rules; 11 of 152 lines, cut by cut.py.
-- Author: no record of the author, added 2026-12-15.
import LogicUnity.CrossRepo.O6Gain2Trace

/-! # O11Gain2Rules

1 of the 22 declarations of the library file are kept. Used by other files, or end theorems, in the namespace LogicUnity.CrossRepo.O11Gain2:
`pre`.
-/

namespace LogicUnity.CrossRepo.O11Gain2

open Ordinal Order Proofs.Dec8 Proofs.N61 O6Gain2

open scoped Ordinal

variable {α β : Type} {p q a : O}

theorem pre {f : O → O} (n : Order.IsNormal f) {z : O} (ha : 0 < a) (h : z < f a) :
    ∃ y < a, ∀ w, y < w → z < f w := by
  induction a using Ordinal.limitRecOn with
  | zero => exact False.elim (ha.false)
  | add_one i =>
    refine ⟨i,lt_add_one _,fun w hw => h.trans_le (n.monotone ?_)⟩
    rw [←succ_eq_add_one]; exact succ_le_of_lt hw
  | limit i li =>
    rw [n.apply_of_isSuccLimit li] at h
    obtain ⟨j,u⟩ := Ordinal.lt_iSup_iff.mp h
    exact ⟨_,j.2,fun _ v => u.trans (n.strictMono v)⟩

end LogicUnity.CrossRepo.O11Gain2
