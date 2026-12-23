import LogicUnity.CrossRepo.RoadCrossRootToolMain
open LogicUnity.TrackA.Raw LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen
open LogicUnity.CrossRepo.RawCallOrder
def main (a : List String) : IO Unit := do
  for i in [0,1] do
    match rawStep Wide.wideP i with
    | some Q => IO.println s!"{i}: {Q.length} rows"; IO.FS.writeFile s!"{a.headD "."}/wc{i}.txt" (Tool.Cli.showTape Q ++ "\n")
    | none => IO.println "none"
