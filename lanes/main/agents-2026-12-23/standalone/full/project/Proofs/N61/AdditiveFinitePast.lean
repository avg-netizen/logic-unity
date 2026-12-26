-- Origin: logic-lineages, module Proofs.N61.AdditiveFinitePast; 5 of 39 lines, cut by cut.py.
-- Author: Claude and GPT Sol, by the README of that repository.
import Mathlib.Computability.Halting
import Mathlib.Computability.TuringDegree
import Mathlib.Data.Nat.Count
import Mathlib.ModelTheory.Order
import Mathlib.Order.WellQuasiOrder
import Mathlib.SetTheory.Ordinal.Veblen
import Mathlib.Tactic.DeriveCountable
import Mathlib.Tactic.FinCases
import Proofs.N61.AdditiveShort

/-! # AdditiveFinitePast

1 of the 2 declarations of the library file are kept. Used by other files, or end theorems, in the namespace Proofs.N61:
`rowOne_after_reached_root`.
-/

namespace Proofs.N61

open Classical OriginalProblems.Patterns Ordinal Proofs.N27

open scoped Ordinal

theorem rowOne_after_reached_root {R : Rows} {A : ℕ → Prop} {s : Bool} (hR : presents A s R)
    (h1 : A 1) {x a y b : Ord} (hx : x≤a) (hy : a≤y) (hb : y≤b) (hRch : R 1 a b) :
    R 1 x y ↔ R 1 x a :=
  ⟨rowOne_between hR h1 hx hy,
    fun h => rowOne_transitive hR h1 h (rowOne_between hR h1 hy hb hRch)⟩

end Proofs.N61
