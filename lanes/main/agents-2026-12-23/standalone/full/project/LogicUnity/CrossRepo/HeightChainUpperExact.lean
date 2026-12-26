-- Origin: logic-unity, module LogicUnity.CrossRepo.HeightChainUpperExact; 8 of 69 lines, cut by cut.py.
-- Author: Codex (note A-R1816, which presents the file).
import LogicUnity.CrossRepo.ConeWilkenUpperExact
import LogicUnity.CrossRepo.HeightChainUpperEnded
import LogicUnity.CrossRepo.HeightWilkenTraceSharp

/-! # HeightChainUpperExact

3 of the 8 declarations of the library file are kept. Used by other files, or end theorems, in the namespace LogicUnity.CrossRepo.HeightChainUpper:
`answer`, `answer_cut`.
-/

namespace LogicUnity.CrossRepo.HeightChainUpper

open Ordinal OriginalProblems.Patterns Wilken2021

open scoped Ordinal

open Alexander313.Carlson (coreBound)

open DotWilkenHeight (towerID nativeChainIndex towerID_eq_thetaSup)

open RnChainVeblenCube (chainValue)

open HeightWilkenPattern

variable {R : Rows} {a b x y : O} {n m k : ℕ}

open DotWilkenHeight (iSup_nativeChainIndex iSup_towerID)

open DotAnswerCoreWall (A)

open RnKappaRecursion (kappaVal)

open ConeWilkenCompare (Frame)

theorem index (n : ℕ) : nativeChainIndex n = towerID n :=
  HeightWilkenTrace.index_eq_towerID RnWilken313.presents_rows
    (small RnWilken313.presents_rows n)

theorem answer : A = oneInf stdΩ := by
  rw [←iSup_nativeChainIndex,←iSup_towerID]
  exact congrArg iSup (funext index)

theorem answer_cut : A = DotBuchholzReference.O :=
  answer.trans ConeWilkenUpper.W_eq_O

end LogicUnity.CrossRepo.HeightChainUpper
