import LogicUnity.CrossRepo.RoadCrossRootWalkCompile
import LogicUnity.CrossRepo.RoadCrossRootWalkRun
namespace LogicUnity.CrossRepo.RoadCrossRoot.Walk
open LogicUnity.TrackA LogicUnity.TrackA.Raw
open BOPath BOPath.Above BOPath.Above.Words BOPath.Above.Product PointerCover.Stack
open LogicUnity.CrossRepo.RoadCrossRoot.Calc
def tLetter : Mixed := letterSrc
def tRaise : Mixed := .raise first
def tLevel2 : Mixed := .move first .seed 0 Fin.elim0 []
def show1 (p : Mixed) (fuel : ℕ) : String :=
  let P := p.tape epsStep
  let r := transMixedR epsStep fuel P
  s!"ok={p.ok} rows={P.length} describe={(Mixed.Normal.describe (epsStep 5) P).isSome} fuel={fuel} result={repr r} steps={(r.map (fun i => i.2.length)).getD 0}"
#eval show1 first 27
#eval show1 tLetter 40
#eval show1 tLetter 80
#eval show1 tRaise 40
#eval show1 tRaise 80
#eval show1 tLevel2 60
#eval show1 tLevel2 100
end LogicUnity.CrossRepo.RoadCrossRoot.Walk
