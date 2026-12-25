import LogicUnity.CrossRepo.DotWitnessRaisedBandFork
/-! The settled case is not empty: q = 32, d = 4, n = 16 lies in the family, and it has a layout with a request (L = [2]). -/
open LogicUnity.CrossRepo LogicUnity.CrossRepo.RealizeCompletion LogicUnity.CrossRepo.RealizeCompletion.Raised LogicUnity.CrossRepo.DotWitnessRaisedBand
theorem r32 : Range 32 4 16 := ⟨⟨by decide,by decide,⟨5,rfl⟩,⟨2,rfl⟩⟩,by decide,by decide⟩
example : ¬ Fork 32 4 16 := no_fork_four r32
example (H : LogicUnity.CrossRepo.AppDyadicCritical.Leveled) : Pass H 32 4 16 [2] :=
  every_four_sixteen r32 H [2] (singleton (by decide) (by decide)) (by decide)
#print Pass
