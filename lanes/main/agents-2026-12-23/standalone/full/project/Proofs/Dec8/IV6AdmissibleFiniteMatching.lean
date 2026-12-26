-- Origin: logic-lineages, module Proofs.Dec8.IV6AdmissibleFiniteMatching; 21 of 118 lines, cut by cut.py.
-- Author: Claude and GPT Sol, by the README of that repository.
import Proofs.Dec8.IV6FiniteEpsilonMoves

/-! # IV6AdmissibleFiniteMatching

2 of the 7 declarations of the library file are kept. Used by other files, or end theorems, in the namespace Proofs.Dec8:
`moveByEpsilon_lt_iff_of_support`, `moveByEpsilon_le_iff_of_support`.
-/

namespace Proofs.Dec8

open OriginalProblems.Patterns Ordinal Proofs.N61 Proofs.N27 Classical

open scoped Ordinal

set_option maxHeartbeats 4000000

universe u

theorem moveByEpsilon_lt_iff_of_support {E : Finset EpsilonAtom}
    (f : {i : EpsilonAtom // i∈E}→Ord) (fm : StrictMono f) (fe : ∀ i,(ω : Ord)^f i = f i)
    {x y : Ord} (xs : (EpsTerm.code x).support⊆E) (ys : (EpsTerm.code y).support⊆E) :
    x < y ↔ moveByEpsilon E f x < moveByEpsilon E f y := by
  let g : {i : EpsilonAtom // i∈E}→Ord := fun i=>i.val.val
  have gm : StrictMono g := fun _ _ h=>h
  have ge (i : {i : EpsilonAtom // i∈E}) : (ω : Ord)^g i = g i := i.val.property
  let X := (EpsTerm.code x).restrict E xs
  let Y := (EpsTerm.code y).restrict E ys
  have xg : X.Valid g := (EpsTerm.valid_restrict Subtype.val _ _ _).mpr (EpsTerm.code_valid x)
  have yg : Y.Valid g := (EpsTerm.valid_restrict Subtype.val _ _ _).mpr (EpsTerm.code_valid y)
  have xv : X.val g = x := (EpsTerm.val_restrict _ _ _ _).trans (EpsTerm.val_code x)
  have yv : Y.val g = y := (EpsTerm.val_restrict _ _ _ _).trans (EpsTerm.val_code y)
  rw [moveByEpsilon_apply xs,moveByEpsilon_apply ys]
  simpa only [xv,yv] using EpsTerm.lt_transport gm fm ge fe xg yg (EpsTerm.transfer_valid gm fm ge fe _ xg)
    (EpsTerm.transfer_valid gm fm ge fe _ yg)

theorem moveByEpsilon_le_iff_of_support {E : Finset EpsilonAtom}
    (f : {i : EpsilonAtom // i∈E}→Ord) (fm : StrictMono f) (fe : ∀ i,(ω : Ord)^f i = f i)
    {x y : Ord} (xs : (EpsTerm.code x).support⊆E) (ys : (EpsTerm.code y).support⊆E) :
    x ≤ y ↔ moveByEpsilon E f x ≤ moveByEpsilon E f y := by
  simpa only [not_lt] using (moveByEpsilon_lt_iff_of_support f fm fe ys xs).not

end Proofs.Dec8
