import LogicUnity.CrossRepo.RoadCrossRootOpsReachEx
import LogicUnity.CrossRepo.RoadCrossRootMainComp
namespace LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.Count
open LogicUnity.TrackA LogicUnity.TrackA.Raw RawPointerWords RawCallOrder
open LogicUnity.CrossRepo.RoadCrossRoot.Walk
def cs (P : Pat) : String := match Raw.case P with | .Z => "Z" | .S => "S" | .M => "M" | .L => "L" | _ => "?"
#print LogicUnity.TrackA.Raw.Case
#check @Raw.case
#print Unary
#print cstep
#print Step
#check @askB
#check @nameCl
#check @tabS
#eval stem
#eval base
#eval (M (sevenT))
#eval askB leafAT 8 sevenT
#eval askB leafAT 8 (stem++cubeU)
#eval leafAT (stem++cubeU)
#eval askB leafAT 8 (stem++cubeU.take 2)
end LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.Count
