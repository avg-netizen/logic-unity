import LogicUnity.CrossRepo.RoadPatMatAddOne
import LogicUnity.CrossRepo.RoadWalls3Values
import LogicUnity.CrossRepo.DotWalls3TransfiniteFirstRoof

/-!
# Order two with addition is longer than the first part of pure order three

`T` is the target of the first proper pair of `≤₃` in pure order three, `C = canonicalAnswer 2`, and `E = boostLimit` is the
least epsilon number above `C`. The wall number `E` is `H`, the first one that is not of the form `T·ω^a + T + w(a)`.

* `boostLimit_lt_core`: `E < firstIncomingLimit < canonicalCoreType 2 true`; it uses `C ≤ μ` (`RoadPatMatAddOne.lower_one`).
* **`below_H`**: the patterns of order three with value at most `H` have value numbers at most `E`, so they are not longer
  than the core of order two with addition.
-/

namespace LogicUnity.CrossRepo.RoadPatMatAddTwo

open Ordinal OriginalProblems.Patterns Proofs.N27 Proofs.N61
open RnGeneralCoreHierarchy RnGeneralKappaRecursion RnGeneralCarlsonRecurrence DotWallsPositiveCode
open LogicUnity.CrossRepo.DotWalls3Transfinite 
open LogicUnity.CrossRepo.R3FirstReduct (RowTargetsAbove)

theorem boostLimit_lt_incoming : boostLimit < firstIncomingLimit := by
  obtain ⟨x, hx, h1, h2⟩ := intersection_cofinal_below_firstIncomingLimit _ intersection_lt_firstIncomingLimit
  have C : canonicalAnswer 2 < x := (RoadPatMatAddOne.lower_one.trans_eq one_row_core_type).trans_lt h1
  exact (boostLimit_le_every_larger_epsilon C (h2 0)).trans_lt hx

theorem boostLimit_lt_core : boostLimit < canonicalCoreType 2 true :=
  boostLimit_lt_incoming.trans (firstIncomingLimit_lt_coreType le_rfl)

/-- **The patterns of order three with value at most `H`** have value numbers at most `E`, less than the length of the
core of order two with addition. -/
theorem below_H {R : Rows} (hR : presents (· ≤ 3) false R) {T z : Ord} (first : RowTargetsAbove R 3 T) (zt : z < T)
    (edge : R 3 z T) (v : canonicalRange 3) (hv : (v : Ord) ≤ lhB R (coreBoundN 3) boostLimit) :
    (canonicalAnswer_iso 3 v : Ord) ≤ boostLimit ∧ (canonicalAnswer_iso 3 v : Ord) < canonicalCoreType 2 true := by
  have E := RoadWalls3Values.exact_three hR
  have h := boost_frontier_in_domain hR first zt edge
  have h' : boostLimit < canonicalAnswer 3 := RoadWalls3Values.thetaB_eq E hR (by decide) ▸ h
  rw [RoadWalls3Values.lhB_eq E hR (by decide) h] at hv
  simp only [lhValN, h', dite_true] at hv
  have : canonicalAnswer_iso 3 v ≤ ⟨boostLimit, h'⟩ := (OrderIso.le_symm_apply _).1 hv
  exact ⟨this, lt_of_le_of_lt (b := boostLimit) this boostLimit_lt_core⟩

#print axioms boostLimit_lt_core
#print axioms below_H

end LogicUnity.CrossRepo.RoadPatMatAddTwo
