import LogicUnity.CrossRepo.RoadCrossRootJointWide
import LogicUnity.CrossRepo.RoadCrossRootIncEps
namespace LogicUnity.CrossRepo.RoadCrossRoot.Calc
open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw RawBLPWellFormed RawPointerWords
open LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA2
open RawStableFrontier RawCallOrder RawLiteralReach RawRankCutCertificates RawMacroLeaves
open BOPath BOPath.Above BOPath.Above.Words BOPath.Above.Product PointerCover.Stack
open BOPath.Successor
open LogicUnity.CrossRepo.RoadCrossRoot.Walk
#check @powerLimitName
#check @powerLimit
#print powerLimit
#eval (pickQ omegaNote 100000).map fun X => X
#eval (pickQ omegaNote 100000).map fun X => (endpointE epsStep 60 (stem ++ rootZero ++ Product.placed epsStep X 7))
#eval (pickQ omegaNote 100000).map fun X => (endpointE epsStep 60 (stem ++ initial X))
#eval endpointE epsStep 60 (stem ++ rootZero ++ Product.placed epsStep (finitePowerBlocks 3) 7)
#eval endpointE epsStep 60 (stem ++ rootZero ++ Product.placed epsStep rootZero 7)
#eval endpointE epsStep 60 (stem ++ rootZero ++ Product.placed epsStep atomRows 7)
end LogicUnity.CrossRepo.RoadCrossRoot.Calc
