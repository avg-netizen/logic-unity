import LogicUnity.CrossRepo.BOCalibrationEndpoint
import LogicUnity.CrossRepo.AppReverseF

namespace LogicUnity.CrossRepo.RoadmapOffset
open LogicUnity.CrossRepo LogicUnity.TrackA LogicUnity.TrackA.Raw
open LogicUnity.Lanes.AstraA2 LogicUnity.Lanes.AstraA RawBLPWellFormed
open AppReverseF BOGainSeriesValue RawStableCopy RawStableFrontier

def flat : Pat := Named.bo ++ [([0,8,9],1)]

theorem same : Valid flat ∧ Stable flat ∧ HasRankRaw flat ν := by
  exact ⟨valid_iff_syntax.mpr (by decide),stable_of_local (by decide),
    .del (by decide) BOGainMultiplication.bo_has_compact_rank⟩

theorem next : Valid (succExt Named.bo) ∧ Stable (succExt Named.bo) ∧
    HasRankRaw (succExt Named.bo) (ν + 1) := by
  have v : Valid Named.bo := valid_iff_syntax.mpr (by decide)
  refine ⟨succExt_valid v,stable_of_local (by decide),.succ (succExt_case v) ?_⟩
  rw [succExt_dropLast]
  exact BOGainMultiplication.bo_has_compact_rank
end LogicUnity.CrossRepo.RoadmapOffset
#print axioms LogicUnity.CrossRepo.RoadmapOffset.same
#print axioms LogicUnity.CrossRepo.RoadmapOffset.next
