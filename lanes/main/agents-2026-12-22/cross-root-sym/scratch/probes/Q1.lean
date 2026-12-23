import LogicUnity.CrossRepo.RoadCrossRootJointWide
namespace LogicUnity.CrossRepo.RoadCrossRoot.Calc
open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw RawBLPWellFormed RawPointerWords
open LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA2
open RawStableFrontier RawCallOrder RawLiteralReach RawRankCutCertificates RawMacroLeaves
open BOPath BOPath.Above BOPath.Above.Words BOPath.Above.Product PointerCover.Stack
open BOPath.Successor
open LogicUnity.CrossRepo.RoadCrossRoot.Walk
#eval endpointE epsStep 40 (stem ++ rootZero)
#eval endpointE epsStep 60 (stem ++ initial rootZero)
#eval endpointE epsStep 60 (stem ++ rootZero ++ feed epsStep 7)
#eval endpointE epsStep 60 (stem ++ rootZero ++ upgrade epsStep 7)
#eval endpointE epsStep 60 (stem ++ rootZero ++ epsStep 7)
#eval (fixedPair, feed epsStep 7, (family epsStep 0), (rootZero ++ epsStep 7), initial rootZero)
#check @Fits.spare
#check @Amount.fits
#check @initial_below
#check @fed_inplace
#check @clips_reach
#check @inplace_complete
#print Fits
#print InPlace
#check @pathLeaf_sound
#check @Compose.Tm.pathLeaf_sound
#check @block_omega
#check @closeAt
#check @RoadCrossRoot.Calc.collectDigits
#check @collect_pos
#print Digits
#print cnfAdd
end LogicUnity.CrossRepo.RoadCrossRoot.Calc
