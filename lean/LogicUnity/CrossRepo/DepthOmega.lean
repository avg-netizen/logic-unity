import LogicUnity.CrossRepo.DepthHierarchy
import LogicUnity.CrossRepo.OriginalOmegaPowerBoundary

/-! Consistency of the depth hierarchy with the finite depths: over the scale
`ω^·`, depth ω starts at the small Veblen ordinal, the least epsilon number
fixed by every finite depth, and by `original_omega_power_iff` its range is
the set of epsilon numbers that reach their own ω-th power in row one. -/
namespace LogicUnity.CrossRepo.DepthHierarchy

open Ordinal Order LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA
open LogicUnity.Lanes.AstraA2.Operators LogicUnity.Lanes.AstraA3 LogicUnity.Lanes.AstraA5
open LogicUnity.Lanes.AstraA6 LogicUnity.Lanes.OpusA4 LogicUnity.CrossRepo
open OriginalProblems.Patterns Proofs.N27 Proofs.N61 Proofs.Dec8

private abbrev Q := canon (· ≤ 1) true
private theorem hQ : presents (· ≤ 1) true Q := presents_canon _ _

theorem depth_omega_zero : D ω (scale 0) 0=smallVeblenOrdinal := by
  have L := depth_omega_least (calibrates 0)
  have eps : (ω:O)^(D ω (scale 0) 0)=D ω (scale 0) 0 :=
    ((good_all 0).cal (calibrates 0)).epsilon _ (L.1 0)
  rw [←candidate_eq_smallVeblenOrdinal]
  exact le_antisymm (L.2 (candidate_fixed_all_depths hQ))
    (candidate_le_of_fixed_all_depths eps L.1)

/-- The range of depth ω over the scale is the set of sources of the first
infinite power in row one. -/
theorem depth_omega_range {R : Rows} (hR : presents (· ≤ 1) true R) {a : O}
    (ea : (ω:O)^a=a) : a∈Set.range (D ω (scale 0)) ↔ R 1 a (a^ω) := by
  rw [range_limit isSuccLimit_omega0 (calibrates 0),original_omega_power_iff hR ea]
  constructor
  · intro h d
    rw [←D_nat]
    exact h d (natCast_lt_omega0 d)
  · intro h j hj
    obtain ⟨d,rfl⟩ := lt_omega0.1 hj
    rw [D_nat]
    exact h d

#print axioms depth_omega_zero
#print axioms depth_omega_range
end LogicUnity.CrossRepo.DepthHierarchy
