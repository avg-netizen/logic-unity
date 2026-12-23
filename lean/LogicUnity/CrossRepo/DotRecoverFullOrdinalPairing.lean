import Mathlib.SetTheory.Ordinal.Arithmetic
namespace LogicUnity.CrossRepo.DotRecoverFullOrdinalPairing
open Ordinal Order
universe u

/-- This elementary arithmetic pairing is strictly increasing
SEPARATELY in both ordinal arguments. The successor in the right
factor is essential for strictness in the left argument. It
avoids a non-fixed radix base and uses only +, multiplication
and 1, all preserved by actual elementary ordinal embeddings. -/
noncomputable def pair (a b : Ordinal.{u}) : Ordinal.{u} := (a+1)*(b+1)

theorem pair_left (b : Ordinal.{u}) : StrictMono (fun a=>pair a b) := by
  intro a c H
  change (a+1)*(b+1)<(c+1)*(b+1)
  rw [mul_add,mul_add,mul_one,mul_one]
  have E : a+1<c+1 := by simpa only [Order.succ_eq_add_one] using Order.succ_strictMono H
  exact lt_of_le_of_lt
    (add_le_add_left (mul_le_mul_left E.le b) _)
    ((Ordinal.isNormal_add_right _).strictMono E)

theorem pair_right (a : Ordinal.{u}) : StrictMono (pair a) := by
  intro b d H
  unfold pair
  apply (Ordinal.isNormal_mul_right (show 0<a+1 from (show (0:Ordinal.{u})≤a from zero_le).trans_lt (by simpa only [Order.succ_eq_add_one] using lt_succ a))).strictMono
  simpa only [Order.succ_eq_add_one] using Order.succ_strictMono H

#print axioms pair_left
#print axioms pair_right
end LogicUnity.CrossRepo.DotRecoverFullOrdinalPairing
