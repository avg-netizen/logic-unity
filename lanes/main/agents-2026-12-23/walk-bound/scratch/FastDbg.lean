import FastLeafs
open Lean in
run_cmd do
  let e ← getEnv
  logInfo m!"{e.header.moduleNames.filter fun n => (toString n).startsWith "Fast" || ((toString n).splitOn "RoadCrossRoot").length > 1}"
  logInfo m!"{e.contains `LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.liftF} {e.contains `LogicUnity.CrossRepo.RoadCrossRoot.Walk.lcp_cut} {e.contains `LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.ceilF_eq}"
