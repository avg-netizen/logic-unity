-- Origin: logic-unity, module LogicUnity.CrossRepo.Walls3IsoCoreDownwardCofinal; 13 of 1479 lines, cut by cut.py.
-- Author: Claude Fable 5.2 (co-author line of the commit).
import LogicUnity.CrossRepo.Walls3IsominimalCore
import LogicUnity.CrossRepo.Walls3MulOmegaPowOmega
import LogicUnity.CrossRepo.Walls3PureBlockReduction

/-! # Walls3IsoCoreDownwardCofinal

4 of the 50 declarations of the library file are kept. Used by other files, or end theorems, in the namespace LogicUnity.CrossRepo.Walls3IsoCoreDownwardCofinal:
`O`, `IsIsoOnN`, `IsIsoOnN.toCoveringN`, `EveryFinsetHasPointwiseLeastCovN`.
-/

namespace LogicUnity.CrossRepo.Walls3IsoCoreDownwardCofinal

open Classical Ordinal OriginalProblems.Patterns Proofs.N27 Proofs.N61

open RnSignedWallLemma RnGeneralCoreHierarchy RnGeneralKappaRecursion

open RnGeneralWallShiftKappa DotWallsPositiveCode

open Alexander313.Carlson (coreBound)

open LogicUnity.CrossRepo.RnKappaIndex (Wall Min1 IsLh root root_mem root_le root_min)

open LogicUnity.CrossRepo.RnSerialCalibration (HardWall)

open LogicUnity.CrossRepo.RnHardWall (IsLimitOfHardWalls)

open LogicUnity.CrossRepo.Walls3GlobalBoundBarrier

open LogicUnity.CrossRepo.Walls3IsominimalCore

open LogicUnity.CrossRepo.Walls3PureBlockReduction

open LogicUnity.CrossRepo.Walls3MulOmegaPowOmega

open scoped Ordinal

abbrev O := Ordinal.{0}

section ReflectsInfN

variable {rows : Rows} {n : ℕ}

/-- A pure-`R_n` isomorphism on a finite set `U : Finset O`: strictly order-preserving,
preserving and reflecting `rows k` for all `1 ≤ k ≤ n`. -/
def IsIsoOnN (rows : Rows) (n : ℕ) (U : Finset O) (f : O → O) : Prop :=
  StrictMonoOn f U ∧
  ∀ x ∈ U, ∀ y ∈ U, ∀ k : ℕ, 1 ≤ k → k ≤ n → (rows k (f x) (f y) ↔ rows k x y)

lemma IsIsoOnN.toCoveringN {U : Finset O} {f : O → O} (hf : IsIsoOnN rows n U f) :
    IsCoveringN rows n U f :=
  ⟨hf.1, fun x hx y hy k hk1 hkn hr => (hf.2 x hx y hy k hk1 hkn).mpr hr⟩

end ReflectsInfN

section IsoCopyBridge

variable {rows : Rows} {n : ℕ}

/-- Every finite subset `U` of `Ordinal` has a pointwise-least `R_n`-covering. -/
def EveryFinsetHasPointwiseLeastCovN (rows : Rows) (n : ℕ) : Prop :=
  ∀ U : Finset O, ∃ f : O → O, IsCoveringN rows n U f ∧
    ∀ g : O → O, IsCoveringN rows n U g → ∀ x ∈ U, f x ≤ g x

end IsoCopyBridge

end LogicUnity.CrossRepo.Walls3IsoCoreDownwardCofinal
