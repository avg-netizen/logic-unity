-- Origin: logic-unity, module LogicUnity.CrossRepo.RnWilkenLandmarks; 17 of 98 lines, cut by cut.py.
-- Author: no record of the author, added 2026-12-15.
import LogicUnity.CrossRepo.RnIndexCalibrationEpsilon
import LogicUnity.CrossRepo.RnKappaIndexValue

/-! # RnWilkenLandmarks

5 of the 11 declarations of the library file are kept. Used by other files, or end theorems, in the namespace LogicUnity.CrossRepo.RnWilkenLandmarks:
`root_P`.
-/

namespace LogicUnity.CrossRepo.RnWilkenLandmarks

open OriginalProblems.Patterns Ordinal Proofs.N27 Proofs.N61

open LogicUnity.CrossRepo.RnCanonicalValueLimit

open LogicUnity.CrossRepo.RnSerialCalibration

open LogicUnity.CrossRepo.RnKappaIndex

open LogicUnity.CrossRepo.RnIndexCalibration

open scoped Ordinal

variable {rows : Rows}

/-- `ε₀ ≤₁ ε₀·ω + ε₀`: row one agrees with pure R₁ at targets `≤ P`, and `ε₀` reaches
everything in pure R₁. -/
theorem rows1_eps_P (hR : presents (· ≤ 2) false rows) : rows 1 ε₀ P :=
  (agree_P hR le_rfl).2 (RnFirstPairWitness.epsilon_reaches eps_lt_P.le)

/-- `ε₀` is `≤₁`-minimal. -/
theorem eps_min1 (hR : presents (· ≤ 2) false rows) : Min1 (rows 1) (ε₀ : Ord) :=
  fun _ hu h =>
    RnEpsilonLowerBound.no_pureR1_predecessor_epsilon hu ((agree_P hR eps_lt_P.le).1 h)

/-- `P = ε₀·ω + ε₀` is a hard wall of every presentation. -/
theorem hardWall_P (hR : presents (· ≤ 2) false rows) : HardWall rows P :=
  canonical_hardWall hR Pv

/-- `lh(ε₀) = P`. -/
theorem eps_isLh_P (hR : presents (· ≤ 2) false rows) : IsLh (rows 1) (ε₀ : Ord) P :=
  ⟨rows1_eps_P hR, fun y hy => not_lt.1 fun hlt => hardWall_P hR ε₀ eps_lt_P.le y hlt hy⟩

/-- The `≤₁`-root of `ε₀·(ω+1)` is `ε₀`. -/
theorem root_P (hR : presents (· ≤ 2) false rows) : root (rows 1) P = ε₀ :=
  root_eq_of_isLh (laws hR) (eps_min1 hR) (eps_isLh_P hR)

end LogicUnity.CrossRepo.RnWilkenLandmarks
