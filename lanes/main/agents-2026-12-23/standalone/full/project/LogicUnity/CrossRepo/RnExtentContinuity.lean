-- Origin: logic-unity, module LogicUnity.CrossRepo.RnExtentContinuity; 21 of 135 lines, cut by cut.py.
-- Author: no record of the author, added 2026-12-14.
import Mathlib.Computability.Halting
import Mathlib.Computability.TuringDegree
import Mathlib.ModelTheory.Order
import Mathlib.SetTheory.Ordinal.Rank
import LogicUnity.TrackA.ForestRank
import LogicUnity.TrackA.LevelTwo
import R1Calculator.ForestWeights

/-! # RnExtentContinuity

4 of the 14 declarations of the library file are kept. Used by other files, or end theorems, in the namespace LogicUnity.CrossRepo.RnExtentContinuity:
`toUp`, `toUp_weight`.
-/

namespace LogicUnity.CrossRepo.RnExtentContinuity

open Ordinal R1Calculator

open R1Calculator.OrderedForest

open LogicUnity.TrackA

/-- Ordered concatenation of the existing R1Calculator forest syntax. -/
def appendForest : Forest → Forest → Forest
  | .nil, H => H
  | .cons c r, H => .cons c (appendForest r H)

theorem appendForest_weight (G H : Forest) :
    (appendForest G H).weight.repr = G.weight.repr + H.weight.repr := by
  induction G with
  | nil => simp [appendForest, Forest.weight, ONote.repr]
  | cons c r _ ihr =>
      simp only [appendForest, Forest.weight_cons_repr, ihr, add_assoc]

/-- Change only the list convention: Qi's forest syntax uses snoc; the
existing R1Calculator syntax uses cons. -/
def toUp : F → Forest
  | .nil => .nil
  | .snoc i k => appendForest (toUp i) (.cons (toUp k) .nil)

theorem toUp_weight : ∀ t : F, (toUp t).weight.repr = t.o
  | .nil => rfl
  | .snoc i k => by
      rw [toUp, appendForest_weight, Forest.weight_cons_repr,
        toUp_weight i, toUp_weight k]
      simp [F.o, Forest.weight, ONote.repr]

end LogicUnity.CrossRepo.RnExtentContinuity
