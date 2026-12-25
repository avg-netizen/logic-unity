import LogicUnity.CrossRepo.DotWalls3EpsilonRoofPostMissing
import LogicUnity.CrossRepo.RoadWalls3FirstRoofValue

/-! The wall converse after the exact laws for the first limit of the Veblen functions and the finite steps after it (Dot).
* `converse_iff_phi`: for `n ≥ 2`, every hard wall below the core is a value if and only if this holds for the walls whose index
  is a value of `φ_(ω·2)`.
* `converse_three_iff_phi`: for `n = 3` the same, only for indices above `boostLimit`. -/
namespace LogicUnity.CrossRepo.RoadWalls3SecondLimit
open Ordinal OriginalProblems.Patterns Proofs.N27 Proofs.N61
open RnGeneralKappaRecursion RnGeneralCoreHierarchy RnGeneralCarlsonRecurrence DotWallsPositiveCode
open Walls3GlobalBoundBarrier Walls3CaseBElimination RoadWalls3EpsLaw RoadWalls3FirstRoofValue DotWalls3EpsilonRoof
open DotWalls3Transfinite

theorem converse_iff_phi {n : ℕ} (hn : 2 ≤ n) :
    HardWallConverseN n ↔ ∀ i < thetaB (canon (· ≤ n) false) (coreBoundN n), i ∈ Set.range (veblen (ω * 2)) →
      lhB (canon (· ≤ n) false) (coreBoundN n) i ∈ canonicalRange n := by
  constructor
  · intro h i hi _
    exact h _ (lhB_mem hi).1 (lhB_wall hi)
  · intro h
    by_contra hno
    obtain ⟨H₀, hB, hmin⟩ := exists_leastNonPosWall_of_not_hardWallConverseN (by omega) hno
    obtain ⟨i, hi, e, r⟩ := least_missing_index_phiOmegaDouble_range hn hB hmin
    apply hmin.2.1
    rw [posMinSet_eq_canonicalRange (by omega) (presents_canon (· ≤ n) false), ← e]
    exact h i hi r

theorem converse_three_iff_phi :
    HardWallConverseN 3 ↔ ∀ i < thetaB (canon (· ≤ 3) false) (coreBoundN 3), boostLimit < i → i ∈ Set.range (veblen (ω * 2)) →
      lhB (canon (· ≤ 3) false) (coreBoundN 3) i ∈ canonicalRange 3 := by
  constructor
  · intro h i hi _ _
    exact h _ (lhB_mem hi).1 (lhB_wall hi)
  · intro h
    refine (converse_iff_phi (by decide)).2 fun i hi r => ?_
    by_contra bad
    have hno : ¬ HardWallConverseN 3 := fun c => bad (c _ (lhB_mem hi).1 (lhB_wall hi))
    obtain ⟨H₀, hB, hmin⟩ := exists_leastNonPosWall_of_not_hardWallConverseN (by decide) hno
    obtain ⟨j, hj, e, r⟩ := least_missing_index_phiOmegaDouble_range (by decide) hB hmin
    obtain ⟨j', hj', e', Ej, _⟩ := next_missing_three hB hmin
    have : j' = j := by
      rcases lt_trichotomy j' j with c | c | c
      · exact absurd (lhB_strictMono c hj) (by rw [e, ← e']; exact lt_irrefl _)
      · exact c
      · exact absurd (lhB_strictMono c hj') (by rw [e, ← e']; exact lt_irrefl _)
    apply hmin.2.1
    rw [posMinSet_eq_canonicalRange (by decide) (presents_canon (· ≤ 3) false), ← e]
    exact h j hj (this ▸ Ej) r

#print axioms converse_iff_phi
#print axioms converse_three_iff_phi
end LogicUnity.CrossRepo.RoadWalls3SecondLimit
