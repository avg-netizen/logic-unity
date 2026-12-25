import LogicUnity.CrossRepo.GeminiCrossRootRowOrderMonotone
import LogicUnity.CrossRepo.PointerCoverExactCompare
open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw RawBLPWellFormed RawPointerWords
open LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA2
open LogicUnity.CrossRepo LogicUnity.CrossRepo.BOPath BOPath.Above BOPath.Above.Words BOPath.Above.Product PointerCover.Stack BOPath.Successor
open LogicUnity.CrossRepo.RoadCrossRoot LogicUnity.CrossRepo.RoadCrossRoot.Walk LogicUnity.CrossRepo.PointerCover.Stack LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen
open LogicUnity.CrossRepo.GeminiCrossRootRowOrderMonotone
open Mixed LogicUnity.CrossRepo.RoadCrossRoot.Calc
def L : List (String × Mixed) := [("seed",.seed),("raise",.raise .seed),("raise2",.raise (.raise .seed)),("g1a",g1a),("g1b",g1b),("g1eq1",g1eq1),("g1eq2",g1eq2),("g2raise",g2raise),("g2eq",g2eq),("g2gt",g2gt),("m1",.move .seed (.raise .seed) 0 Fin.elim0 []),("m2",.move (.raise .seed) .seed 0 Fin.elim0 [])]
def T (p : Mixed) := p.tape epsStep
def sh : ATree → String
  | .leaf (.wide _) => "W" | .leaf (.gap _) => "G" | .leaf (.cone P) => s!"C{P.length}"
  | .mul a b => s!"mul({sh a},{sh b})" | .pow a b => s!"pow({sh a},{sh b})" | .add a b => s!"add({sh a},{sh b})"
  | .self a => s!"self({sh a})" | .times a => s!"times({sh a})" | .back0 a => s!"b0({sh a})" | .back1 a => s!"b1({sh a})"
def out (m : String) : IO Unit := do
  let h ← IO.FS.Handle.mk "/home/other/storage/projects/palace2/projects/logic-unity/lanes/main/agents-2026-12-23/cover-orda/scratch/E.out" .append
  h.putStrLn m; h.flush
#eval show IO Unit from do
  out "start"
  for (n,p) in [("seed",Mixed.seed),("g1a",g1a),("raise g1a",g2raise),("g1eq1",g1eq1),("g1eq2",g1eq2)] do
    out s!"{n} {(T p).length}"
    out s!"1: {(parseA 1 (T p)).map sh}"
    out s!"2: {(parseA 2 (T p)).map sh}"
  out s!"seed g1a {Mixed.test .seed g1a}"
  out s!"eq {Mixed.test g1eq1 g1eq2} {Mixed.test g1eq2 g1eq1}"
