import LogicUnity.CrossRepo.RoadCrossRootToolMain
/-! Writes the tapes of the new test cases into the folder given as argument. -/
open LogicUnity.TrackA.Raw LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen
open LogicUnity.CrossRepo.RoadCrossRoot LogicUnity.CrossRepo.BOPath LogicUnity.CrossRepo.BOPath.Above.Product
open LogicUnity.CrossRepo LogicUnity.CrossRepo.BOPath.Above LogicUnity.CrossRepo.PointerCover.Stack
def all4 : List (String × Pat) := [("stubP",Wide.stubP),("wideP",Wide.wideP),("lowW",stem ++ (Wide.wT Wide.lowT).rows),("newB",stem ++ (Wide.newB 0).rows),
  ("newA",Wide.newA),("newT",newT),("selfT",selfT 0),("shiftT",shiftT),("preW",preW),("omega_two",tapWW),("omega_sq",tapW2),("two",tTwo)]
def main (a : List String) : IO Unit := do
  for (n,P) in all4 do
    IO.println s!"{n}: {P.length} rows"
    IO.FS.writeFile s!"{a.headD "."}/{n}.txt" (Tool.Cli.showTape P ++ "\n")
