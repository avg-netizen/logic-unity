import LogicUnity.CrossRepo.RoadCrossRootMainTrackTwrProgram
open Alexander313.Carlson LogicUnity.CrossRepo.MainTrack LogicUnity.CrossRepo
#print PointedPattern
#print PointedPattern.iota
#check @isominimal_core_iff_lt
#check @IsominimalOrdinalSet.union
#check @IsominimalOrdinalSet.le_covering
#check @exists_minimal_copy_in_core
#check @named
#check @post_one
#check @Twr.low_value
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  for (n,_) in env.constants.map₁.toList do
    if ((`Alexander313).isPrefixOf n && !n.isInternal && ((n.toString.splitOn "ominimalOrdinalSet").length > 1 || (n.toString.splitOn "PointedPattern").length > 1)) then logInfo m!"{n}"
