-- Origin: logic-lineages, module Proofs.N61.StarDecoder; 10 of 175 lines, cut by cut.py.
-- Author: Claude and GPT Sol, by the README of that repository.
import Mathlib.Computability.Halting
import Mathlib.Computability.TuringDegree
import Mathlib.Data.Nat.Count
import Mathlib.ModelTheory.Order
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.SetTheory.Ordinal.Principal
import Mathlib.SetTheory.Ordinal.Rank
import Mathlib.Tactic.DeriveCountable

/-! # StarDecoder

1 of the 21 declarations of the library file are kept. Used by other files, or end theorems, in the namespace Proofs.N61:
`primrec_twoPow`.
-/

namespace Proofs.N61

open Classical

theorem primrec_twoPow : Primrec (fun n : ℕ => 2^n) := by
  have H : Primrec (fun n : ℕ => Nat.rec (motive := fun _ => ℕ) 1 (fun _ t => t*2) n) :=
    Primrec.nat_rec₁ 1 ((Primrec.nat_mul.comp Primrec.snd (Primrec.const 2)).to₂)
  apply H.of_eq
  intro n
  induction n with
  | zero => rfl
  | succ n ih =>
    change (Nat.rec 1 (fun _ t => t*2) n)*2=2^(n+1)
    rw [ih,Nat.pow_succ]

end Proofs.N61
