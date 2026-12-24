import LogicUnity.CrossRepo.RoadCrossRootMainComp
import LogicUnity.CrossRepo.RoadCrossRootOpsNew
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.CrossRepo LogicUnity.CrossRepo.RoadCrossRoot LogicUnity.CrossRepo.RoadCrossRoot.Walk LogicUnity.CrossRepo.RoadCrossRoot.Calc LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen BOPath.Above BOPath.Above.Product
/-- First answer below the budget b, the budget, and the tape it leads to. -/
def look (b : ℕ) (P : Pat) : Option (ℕ × ℕ × List Step × Option Pat) :=
  firstSome (fun m => (nameCl tabS m P).map fun i => (m,i.1,i.2,cwalk (family epsStep i.1) i.2)) b
def stm : Pat := [([0,1,2],1),([0,1,2,3],1),([0,1,2,3,4],2)]
def syn (P : Pat) : Bool := OmegaLinedSeeds.patternSyntax P
#eval (syn [([0,1,2],1),([0,1,2,3],1),([2,3,4],1)], look 4 [([0,1,2],1),([0,1,2,3],1),([2,3,4],1)])
#eval (syn (stm++[([0,1,2,4,5],2)]), look 4 (stm++[([0,1,2,4,5],2)]))
#eval (syn (stm++[([0,1,2,3,4,5],3)]), look 4 (stm++[([0,1,2,3,4,5],3)]))
#eval (syn [([0,1,2],1),([0,1,2,3],1),([0,1,2,3,5],2)], look 4 [([0,1,2],1),([0,1,2,3],1),([0,1,2,3,5],2)])
#eval (syn [([0,1,2],1),([0,1,2,3],1),([2,3,4],1),([0,1,2,3,4,5],3)], look 4 [([0,1,2],1),([0,1,2,3],1),([2,3,4],1),([0,1,2,3,4,5],3)])
