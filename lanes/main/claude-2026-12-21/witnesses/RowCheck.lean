import LogicUnity.CrossRepo.RealizeTapePointwiseCounter
namespace WitnessRowCheck
open LogicUnity.CrossRepo LogicUnity.TrackA AppDyadicCritical AppFiniteCriticalAction

-- cross-check of the table program against the project's own executable definitions
#eval RealizeTapeRecognition.check [([0,1,2],1),([0,1,2,3],1)] [0,1,2,4]
#eval RealizeTapeRecognition.check [([0,1,2],1),([0,1,2,3],1)] [0,1,2,3]
#eval RealizeTapeRecognition.check [([0,1,2],1),([0,1,2,3],1)] [4,5,6,8]
-- the row [0,2,4,8] with stride 2: two witnesses, two different images of level 1
#eval (RealizeRowSolver.check 9 (shiftWord 46) [0,2,4,8] 2, RealizeRowSolver.check 9 (shiftWord 206) [0,2,4,8] 2)
#eval (actN 9 (shiftWord 46) 1, actN 9 (shiftWord 206) 1)
#eval (RealizeRowSolver.witness [0,2,4,8] 2) == some (shiftWord 46)
end WitnessRowCheck
