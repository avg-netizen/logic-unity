import LogicUnity.CrossRepo.RoadCrossRootCutCriterion

open LogicUnity.CrossRepo.RoadCrossRoot
open LogicUnity.CrossRepo.RoadCrossRoot.Calc
open LogicUnity.CrossRepo.BOPath.Above.Product
open LogicUnity.TrackA.Raw

def mRows' : Pat := img epsStep factorRows factorRows factorRows
def missed' : Pat :=
  stem ++ closeAt mRows' (inscribe (atBlock factorRows) factorRows epsStep (slot mRows'))

#guard transFirst 4 missed' == none
#guard transFirst 6 missed' == none
