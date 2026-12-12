import LogicUnity.CrossRepo.RawCrossedPrefix
import LogicUnity.CrossRepo.RawCutCoordinateObstruction

open LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA2 LogicUnity.Lanes.AstraA
open LogicUnity.CrossRepo
open RawSingleAnchorRanks RawCrossedFamilies RawCrossedPrefix RawCutCoordinateObstruction
open Ordinal

example : crossed=LogicUnity.CrossRepo.RawPointerWords.encode (capWord [] [true,false]) := by decide
example : HasRankRaw crossed (ω^ω) := crossed_rank
example : HasRankRaw (LogicUnity.CrossRepo.RawPointerWords.encode (capWord [] [false])) (1+ω) :=
  root_band_rank_family (by decide) rfl

example : coordinate upStart=coordinate downEnd := by decide
example : coordinate upEnd=coordinate downStart := by decide
example : upStart≠downEnd := by decide

#print axioms flat_adds
#print axioms crossed_rank_family
#print axioms root_band_rank_family
#print axioms finite_crossed_blocks
#print axioms no_coordinate_descent
