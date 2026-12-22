import LogicUnity.CrossRepo.RoadCrossRootCutCriterion

open LogicUnity.CrossRepo.RoadCrossRoot
open LogicUnity.CrossRepo.RoadCrossRoot.Calc
open LogicUnity.CrossRepo.BOPath.Above.Product
open LogicUnity.TrackA.Raw

def mRows' : Pat := img epsStep factorRows factorRows factorRows
def missed' : Pat :=
  stem ++ closeAt mRows' (inscribe (atBlock factorRows) factorRows epsStep (slot mRows'))

#guard missed'.length == 41
#guard !(recognized epsStep missed')
#guard !(pureOK missed')
#guard transFirst 0 missed' == none
#guard transFirst 1 missed' == none
#guard transFirst 2 missed' == none
