-- Origin: logic-lineages, module Proofs.N61.MixedAdmission; 10 of 238 lines, cut by cut.py.
-- Author: Claude and GPT Sol, by the README of that repository.
import Mathlib.Order.WellQuasiOrder
import Mathlib.SetTheory.Ordinal.Veblen
import Mathlib.Tactic.FinCases
import Proofs.N61.StarDecoder

/-! # MixedAdmission

2 of the 26 declarations of the library file are kept. Used by other files, or end theorems, in the namespace Proofs.N61:
`rawRowBit`, `primrec_rawRowBit`.
-/

namespace Proofs.N61

open Classical

def rawRowBit (c k i j : ℕ) : Bool := c.unpair.2.testBit (Nat.pair k (Nat.pair i j))

theorem primrec_rawRowBit :
    Primrec (fun q : ℕ × ℕ × ℕ × ℕ => rawRowBit q.1 q.2.1 q.2.2.1 q.2.2.2) := by
  let T := ℕ × ℕ × ℕ × ℕ
  have hc := Primrec.snd.comp (Primrec.unpair.comp (Primrec.fst : Primrec (Prod.fst : T → ℕ)))
  have hp := Primrec₂.natPair.comp (Primrec.fst.comp (Primrec.snd.comp (Primrec.snd : Primrec (Prod.snd : T → _))))
    (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))
  have h := primrec_twoPow.comp (Primrec₂.natPair.comp (Primrec.fst.comp Primrec.snd) hp)
  exact ((Primrec.eq.comp (Primrec.nat_mod.comp (Primrec.nat_div.comp hc h) (Primrec.const 2))
    (Primrec.const 1)).decide).of_eq (fun q => (Nat.testBit_eq_decide_div_mod_eq (x := q.1.unpair.2)).symm)

end Proofs.N61
