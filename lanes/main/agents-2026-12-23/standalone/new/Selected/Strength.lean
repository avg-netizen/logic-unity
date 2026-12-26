-- New file, not in the library. Author: Claude Opus 5.6.
import LogicUnity.CrossRepo.RoadStrengthPlainProof

/-! `Results` of `RoadStrengthPlain` without its last part `TwoRows` (the standard matrices with at most two rows have order type 1^∞).
`TwoRows` is stated there but not proved in this project; its proof is in the library. -/
namespace LogicUnity.Strength

theorem strength_without_twoRows :
    ExpansionUnique ∧ FromStairs ∧ Types ∧ Bound ∧ BoundCov ∧ BoundLeast ∧ BoundChains ∧ ChainsInCores ∧ CoreBelowChains :=
  ⟨expansionUnique, fromStairs, types, bound, boundCov, boundLeast, boundChains, chainsInCores, coreBelowChains⟩

/-- With `TwoRows` this is all of `Results`. -/
theorem results_iff_twoRows : Results ↔ TwoRows := by
  have := strength_without_twoRows
  unfold Results; tauto

end LogicUnity.Strength
