import LogicUnity.CrossRepo.GeminiCrossRootRowOrder
open LogicUnity.CrossRepo.GeminiCrossRootRowOrder LogicUnity.CrossRepo.RoadCrossRoot LogicUnity.TrackA.Raw
open LogicUnity.CrossRepo.RoadCrossRoot.Plain.PlainMore
def nice (P : Pat) := (P.length, (List.range (P.length+1)).drop 2 |>.map fun i => (goal P i, goalDep P i, stackDep P i, kind P i, level P i))
#eval nice P_cap
#eval nice Q_cls
#eval nice P2
#eval nice P3
#eval nice E4
#eval nice F4
#eval nice (LogicUnity.CrossRepo.RoadCrossRoot.base ++ [([0,1,2,3,4],2)])
#eval nice (LogicUnity.CrossRepo.RoadCrossRoot.base ++ [([0,1,2,3,4],1)])
#eval nice (LogicUnity.CrossRepo.RoadCrossRoot.base ++ [([0,1,2,3,4],0)])
#eval nice (LogicUnity.CrossRepo.RoadCrossRoot.base ++ [([2,3,4],1)])
#check @embeds_iff
#check @LogicUnity.CrossRepo.RoadCrossRoot.Main.classes_map
#check @rowLe
#print rowLe
#check @valid_iff_syntax
#check @kind
#print kind
#print level
