import LogicUnity.CrossRepo.RoadCrossRootTool
import LogicUnity.CrossRepo.RoadCrossRootAnyEx
import LogicUnity.CrossRepo.RoadCrossRootOverEx
import LogicUnity.CrossRepo.RoadCrossRootLeafLong
import LogicUnity.CrossRepo.RoadCrossRootWqoTapeEx
import LogicUnity.CrossRepo.RoadCrossRootComposeRCompare
import LogicUnity.CrossRepo.RoadCrossRootComposeRRun
import LogicUnity.CrossRepo.RoadCrossRootLeafOut
import LogicUnity.CrossRepo.RoadCrossRootUniqForm
import LogicUnity.CrossRepo.RoadCrossRootOpsPlace
import LogicUnity.CrossRepo.RoadCrossRootOpsEx
/-! Writes the tapes of the checked examples as text files into `../tests/`. Run once. -/
open LogicUnity.TrackA.Raw LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen
open LogicUnity.CrossRepo.RoadCrossRoot LogicUnity.CrossRepo.BOPath LogicUnity.CrossRepo.BOPath.Above.Product
open LogicUnity.CrossRepo LogicUnity.CrossRepo.BOPath.Above
def showTape (P : Pat) : String := String.join (P.map fun r =>
  "(" ++ ",".intercalate (r.1.map toString) ++ ")" ++
    if r.1.length % 2 = 1 ∨ r.1.length = 4 then "" else s!"/{r.2}")
def st : Pat := base ++ [nodeRow 0 3]
def all : List (String × Pat) := [("base",base),("T3",T3),("T4",T4),("N4",N4),
  ("one",st),("omega",st++[nodeRow 3 4]),("omega_omega",st++[nodeRow 3 4,nodeRow 4 5]),
  ("three",base++[nodeRow 0 3,nodeRow 0 4,nodeRow 0 5]),
  ("eps0",st++Product.advance [nodeRow 3 4]),("C",st++sd.rows),("C_cut",st++sd.rows.dropLast),
  ("sum",Compose.sumTape),("ptr",Compose.ptrTape),("abs",Compose.absTape),("lit",Compose.litTape),
  ("mix",st++mixT.rows),("let",st++letT.rows),("nest",st++nestT.rows),("up",st++upT.rows),("big",st++bigT.rows),
  ("rowOne",st++rowOne.rows),("rowTwo",st++rowTwo.rows),("rowThree",st++rowThree.rows),("rowPos",st++rowPos.rows),
  ("rowLet",st++rowLet.rows),("low",st++lowT.rows),("bet",st++betT.rows),("out",st++outT.rows),("over",st++overT.rows),
  ("epsT",epsT),("innT",innT),("small",st++blkW smallE),("mixP",mixP),("four",fourP)]
def main (a : List String) : IO Unit := do
  for (n,P) in all do
    IO.println s!"{n}: {P.length} rows"
    IO.FS.writeFile s!"{a.headD "."}/{n}.txt" (showTape P ++ "\n")
