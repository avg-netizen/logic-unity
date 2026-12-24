import LogicUnity.CrossRepo.RoadCrossRootMainComp
import LogicUnity.CrossRepo.RoadCrossRootOpsNew
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.CrossRepo LogicUnity.CrossRepo.RoadCrossRoot LogicUnity.CrossRepo.RoadCrossRoot.Walk LogicUnity.CrossRepo.RoadCrossRoot.Calc LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen BOPath.Above BOPath.Above.Product
/-- First answer below the budget b, the budget, and the tape it leads to. -/
def look (b : ℕ) (P : Pat) : Option (ℕ × ℕ × List Step × Option Pat) :=
  firstSome (fun m => (nameCl tabS m P).map fun i => (m,i.1,i.2,cwalk (family epsStep i.1) i.2)) b
def stm : Pat := [([0,1,2],1),([0,1,2,3],1),([0,1,2,3,4],2)]
def syn (P : Pat) : Bool := OmegaLinedSeeds.patternSyntax P
-- rank 4 by the table of the exposition
#eval look 6 (stm++[([0,1,2,4,5],2),([3,5,6],1)])
-- rank ω + 1
#eval look 6 (stm++[([0,1,2,3,4,5],3),([0,1,2,5,6],2)])
-- rank ω^ω, last row under rule 5
#eval look 6 (stm++[([2,3,4,5],1)])
-- rank ε₀, 5 rows and 6 rows
#eval look 6 (stm++[([0,1,2,4,5],2),([2,3,4,5,6],2)])
#eval look 6 (stm++[([0,1,2,3,4,5],3),([3,4,5,6],1),([0,1,2,5,6,7],3)])
-- rank 0, three rows
#eval look 30 [([0,1,2],1),([0,1,2,3],1),([2,3,4],1)]
