import LogicUnity.CrossRepo.DotRecoverFullActualSupportProfiles
namespace LogicUnity.CrossRepo.DotRecoverFullNamedBandObstruction
open LogicUnity.TrackA Ordinal Order
open LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages
open LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy
open LaverFBridge RealizeAbstractTables
open DotRecoverFullActualOrbitIff DotRecoverFullActualSupportProfiles
open scoped Classical
universe u
variable {o : Ordinal.{u}} {ho : IsSuccPrelimit o}
variable (z : Self ho)

/-- Even the complete profile against named cuts after every
forward code cannot recover one-point order. Two distinct
types already occur at the same named-band profile; the
uniform exponential_band theorem gives arbitrarily many. -/
theorem named_thresholds_not_enough :
    ∃ u v : Set.Iio o,
      (∀ c n,((actualCore z).act c u<gamma (universeAlgebra ho) z n↔
        (actualCore z).act c v<gamma (universeAlgebra ho) z n)∧
        ((actualCore z).act c u=gamma (universeAlgebra ho) z n↔
        (actualCore z).act c v=gamma (universeAlgebra ho) z n)) ∧
      ¬((actualCore z).act (vi 0) u<(actualCore z).act (ui 0) u) ∧
      (actualCore z).act (vi 0) v<(actualCore z).act (ui 0) v := by
  let s : Fin 1 → Bool := fun _=>false
  let r : Fin 1 → Bool := fun _=>true
  refine ⟨witness z 1 s,witness z 1 r,(exponential_band z 1).1 s r,?_ ,?_⟩
  · exact fun H=>Bool.noConfusion ((support_test z 1 s ⟨0,by decide⟩).mp H)
  · exact (support_test z 1 r ⟨0,by decide⟩).mpr rfl

#print axioms named_thresholds_not_enough
end LogicUnity.CrossRepo.DotRecoverFullNamedBandObstruction
