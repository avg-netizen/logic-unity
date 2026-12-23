import LogicUnity.CrossRepo.RoadCrossRootMainCompWideType
open Lean Elab Command
run_cmd do
  let env ← getEnv
  for (n,_) in env.constants.toList do
    if n.isInternal then continue
    if [`pathQ,`unlift,`stableOK,`isolatedOK,`expo,`unLift,`childOf].any fun s => s.toString == n.getString! then IO.println n
