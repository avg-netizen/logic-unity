import LogicUnity.CrossRepo.RoadCrossRootLimit
import LogicUnity.CrossRepo.RoadCrossRootCutCriterion

/-!
# CROSS-ROOT: a valid limit tape below the height that `transFirst` misses

`missed epsStep` is outside `CompositeInput`. Each clause of the definition is excluded by
one lemma about the concrete tape.
-/

namespace LogicUnity.CrossRepo.RoadCrossRoot.Calc
open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw RawBLPWellFormed
open RawCallOrder RawLiteralReach RawFrozenSuffixCopy RawIsolatedProduct
open BOPath BOPath.Above BOPath.Above.Product PointerCover.Stack
open Alexander313.Carlson (coreBound)
open scoped Ordinal
private abbrev O := Ordinal.{0}

/-- The Mixed tape `move seed seed` at the epsilon base, followed by its own inscribed step
and the closing row over that step. -/
abbrev M0 : Pat := missed epsStep

/-! ## Facts about the concrete tape, by kernel evaluation -/

set_option maxRecDepth 100000 in
theorem m0_not_recognized : recognized epsStep M0 = false := by decide

set_option maxRecDepth 100000 in
theorem m0_len : M0.length = 41 := by decide

set_option maxRecDepth 100000 in
theorem m0_case : Raw.case M0 = .limit := by decide

set_option maxRecDepth 100000 in
theorem m0_not_pure : ¬ RawNodeProjection.Pure M0 := by
  unfold RawNodeProjection.Pure
  decide

set_option maxRecDepth 100000 in
theorem m0_pointer : (M0.getLast?.map fun r => r.1.getD 3 0) = some 25 := by decide

set_option maxRecDepth 100000 in
/-- Every row after the third points back to an earlier row at or after row 3. -/
theorem m0_back : ∀ n < 41, 3 ≤ n → ∃ y ∈ (M0.getD n ([],0)).1, 3 ≤ y ∧ y ≤ n := by decide

end LogicUnity.CrossRepo.RoadCrossRoot.Calc
