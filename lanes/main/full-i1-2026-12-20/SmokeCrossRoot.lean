import LogicUnity.CrossRepo.RoadCrossRootCutCriterion

open LogicUnity.CrossRepo.RoadCrossRoot
open LogicUnity.CrossRepo.RoadCrossRoot.Calc
open LogicUnity.CrossRepo.BOPath.Above.Product
open LogicUnity.TrackA.Raw

#guard qiName [] == none
#guard pureOK base
#guard transFirst 0 [] == none
#guard transFirst 0 base == none
#guard !(accepts epsStep (0,0))
#guard qiNormalize (0,0) == none
#guard qiMul (0,0) (0,0) == none
#guard qiEpsilon (0,0) == none
#guard qiEpsilonIndex (0,0) == none
#guard recognized epsStep (stem ++ factorRows)
#guard !(recognized epsStep base)
#guard !(recognized epsStep (stem ++ atomRows))
#guard pureOK (stem ++ atomRows)
#guard recognized epsStep (first.tape epsStep)
#guard recognized epsStep (letterSrc.tape epsStep)
