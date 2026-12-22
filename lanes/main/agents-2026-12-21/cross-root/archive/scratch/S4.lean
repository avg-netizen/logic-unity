import LogicUnity.CrossRepo.RoadCrossRootMixed
open LogicUnity.CrossRepo LogicUnity.CrossRepo.RoadCrossRoot
open LogicUnity.CrossRepo.BOPath.Above.Product
#print axioms literal
#print axioms mixedName
#print axioms byOracle
#print axioms nameChild
#eval (family epsStep 0).length
#eval literal epsStep 4 []
#eval mixedName epsStep 1 []
