-- Origin: logic-unity, module LogicUnity.CrossRepo.RoadPatOrdTrans; 6 of 154 lines, cut by cut.py.
-- Author: Claude Opus 5.6 (co-author line of the commit).
import Mathlib.Computability.Halting
import Mathlib.Computability.TuringDegree
import Mathlib.ModelTheory.Order
import Mathlib.SetTheory.Ordinal.Notation
import Mathlib.SetTheory.Ordinal.Veblen
import Mathlib.Tactic
import OriginalProblems.Patterns

/-! # RoadPatOrdTrans

1 of the 2 declarations of the library file are kept. Used by other files, or end theorems, in the namespace LogicUnity.CrossRepo.PatMat:
`row_trans'`.
-/

namespace LogicUnity.CrossRepo.PatMat

open Classical OriginalProblems.Patterns Ordinal

variable {R : Rows} {A : ℕ → Prop} {b : Bool}

theorem row_trans' (hR : presents A b R) {k : ℕ} (hk : 1 ≤ k) (hA : A k) {x y z : Ord} (h : R k x y) (h' : R k y z) :
    R k x z := by
  have H := (hR.2 k hk hA x y).1 h
  have H' := (hR.2 k hk hA y z).1 h'
  exact (hR.2 k hk hA x z).2 ⟨H.1.trans H'.1, fun bs hbs n p hp v hv =>
    (H.2 bs hbs n p hp v hv).trans (H'.2 bs hbs n p hp v fun i hi => (hv i hi).trans_le H.1)⟩

end LogicUnity.CrossRepo.PatMat
