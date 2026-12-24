import LogicUnity.CrossRepo.RoadCrossRootMainStage0
open Alexander313.Carlson
#print Level
#print step
#print Str.Exact
open Lean in
#eval show CoreM Unit from do
  let env ← getEnv
  for n in [``family, ``R1, ``IsominimalOrdinalSet, ``coreBound] do
    IO.println s!"{n} {(env.getModuleIdxFor? n).map fun i => env.header.moduleNames[i.toNat]!}"
