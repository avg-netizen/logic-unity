import BasesTimes
import BasesZeta
open LogicUnity.CrossRepo.RoadCrossRoot.Compose LogicUnity.CrossRepo.RoadCrossRoot.Calc LogicUnity.CrossRepo.RoadCrossRoot.Walk LogicUnity.CrossRepo.RoadCrossRoot LogicUnity.CrossRepo.BOPath.Above.Product LogicUnity.CrossRepo.BOPath.Above LogicUnity.CrossRepo.BOPath
open LogicUnity.CrossRepo LogicUnity.TrackA LogicUnity.TrackA.Raw
def Z : Raw.Pat := [([0, 1, 2, 3, 4, 5], 3), ([3, 4, 5, 6], 1), ([3, 4, 5, 6, 7], 2), ([3, 4, 5, 7, 8], 2)]
def A := atomTab [Z,rootZero] dBase dBase
#eval dList.length
def sh (i : Option CutAddr) := i.map fun i => (i.1,i.2.map fun | .call i => i | .cut k => 100+k)








#eval (List.range 22).filter fun f => (nameP dBase dList [zetaRule] A f (stem++product zetaStep rootZero)).isSome
#eval (List.range 22).filter fun f => (nameP dBase dList [zetaRule] A f (stem++layer 1 zetaStep zetaStep)).isSome
