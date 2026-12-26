-- Origin: logic-unity, module LogicUnity.CrossRepo.ConeDownLaneSTower; 28 of 438 lines, cut by cut.py.
-- Author: Claude Opus 5.5 (co-author line of the commit).
import LogicUnity.CrossRepo.ConeBuchholzNCardinal
import LogicUnity.CrossRepo.O13Gain2Caps

/-! # ConeDownLaneSTower

3 of the 37 declarations of the library file are kept. Used by other files, or end theorems, in the namespace LogicUnity.CrossRepo.ConeDownLaneSTower:
`dyadic_bill_cofinal`.
-/

namespace LogicUnity.CrossRepo.ConeDownLaneSTower

open Ordinal

open Cardinal

open O6Gain2 (E ep plus pow big)

open O13Gain2 (bill)

open LogicUnity.CrossRepo.ConeBuchholzNCardinal

private abbrev O := Ordinal.{0}

section Tower

private theorem one_le_of_pos' {x : O} (h : 0 < x) : (1 : O) ≤ x := by
  simpa using Order.add_one_le_of_lt h

/-- Dyadic self-billing is cofinal in `nfp (ω ^ ·) (t + 1)` (copy of the private lemma of
`ConeDownCrossLevelBridge`). -/
theorem dyadic_bill_cofinal (t : O) {z : O}
    (hz : z < Ordinal.nfp (fun x : O => ω ^ x) (t + 1)) :
    ∃ n : ℕ, z < (fun s => bill s s)^[2 ^ (n + 1)] t := by
  let f : O → O := fun s => bill s s
  have hinc : StrictMono (fun n : ℕ => f^[n] t) := by
    apply strictMono_nat_of_lt_succ
    intro n
    rw [Function.iterate_succ_apply']
    exact lt_add_of_pos_right _ (opow_pos _ omega0_pos)
  by_contra! hb
  apply hz.not_ge
  apply Ordinal.nfp_le
  intro n
  have hm : (fun x : O => ω ^ x)^[n] (t + 1) ≤ f^[n + 1] t := by
    induction n with
    | zero =>
      simp only [Function.iterate_zero, id_eq, f, bill]
      exact add_le_add le_rfl (one_le_of_pos' (opow_pos _ omega0_pos))
    | succ n ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply' f]
      exact (opow_le_opow_right omega0_pos ih).trans le_add_self
  have hlt : n + 1 < 2 ^ (n + 1) := Nat.lt_two_pow_self
  exact hm.trans ((hinc.monotone hlt.le).trans (hb n))

end Tower

end LogicUnity.CrossRepo.ConeDownLaneSTower
