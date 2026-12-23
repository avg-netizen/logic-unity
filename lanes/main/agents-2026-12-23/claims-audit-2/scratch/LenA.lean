import LogicUnity.CrossRepo.RoadCrossRootLeafRest
import LogicUnity.CrossRepo.RoadCrossRootUniqOut
import LogicUnity.CrossRepo.RoadCrossRootBasesPowerRun
open LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen LogicUnity.CrossRepo.RoadCrossRoot LogicUnity.CrossRepo
open Lean Elab Command
#print T4
#print axioms t4_in
#check @t4_in
#check @t4_chain
#print axioms canonG_outside
run_cmd do
  let env ← getEnv
  for s in ["selfT","epsT","innT","redundant","zetaStep","zetaRows","outerE","gapT","Tr.lit"] do
    for (n,_) in env.constants.map₁.toList do
      if n.toString.endsWith ("."++s) && (n.toString.splitOn "RoadCrossRoot").length > 1 then logInfo m!"{n}"
