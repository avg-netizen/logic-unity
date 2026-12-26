-- Origin: logic-unity, module LogicUnity.CrossRepo.HeightWilkenTraceGapWord; 10 of 34 lines, cut by cut.py.
-- Author: no record of the author, added 2026-12-19.
import Mathlib.Computability.Halting
import Mathlib.Computability.TuringDegree
import Mathlib.ModelTheory.Order
import Mathlib.SetTheory.Ordinal.CantorNormalForm
import Mathlib.SetTheory.Ordinal.Notation
import Mathlib.SetTheory.Ordinal.Rank
import Mathlib.SetTheory.Ordinal.Veblen
import Mathlib.Tactic

/-! # HeightWilkenTraceGapWord

2 of the 3 declarations of the library file are kept. Used by other files, or end theorems, in the namespace LogicUnity.CrossRepo.HeightWilkenTrace:
`Gap`, `Alphabet`.
-/

namespace LogicUnity.CrossRepo.HeightWilkenTrace

universe u

variable {α : Type u}

/-- Bounded labels are imposed separately, to allow taking suffixes or
comparing blocks at a higher minimum rank. -/
inductive Gap (E : α → α → Prop) : List (ℕ × α) → List (ℕ × α) → Prop
  | nil {ys : List (ℕ × α)} : Gap E [] ys
  | skip {k l : ℕ} {a b : α} {xs ys : List (ℕ × α)} :
      k ≤ l → Gap E ((k,a)::xs) ys → Gap E ((k,a)::xs) ((l,b)::ys)
  | take {k : ℕ} {a b : α} {xs ys : List (ℕ × α)} :
      E a b → Gap E xs ys → Gap E ((k,a)::xs) ((k,b)::ys)

def Alphabet (N : ℕ) (S : Set α) : Set (List (ℕ × α)) :=
  {xs | ∀ p ∈ xs, p.1 < N ∧ p.2 ∈ S}

end LogicUnity.CrossRepo.HeightWilkenTrace
