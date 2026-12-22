import LogicUnity.CrossRepo.RoadCrossRootIncAll
namespace LogicUnity.CrossRepo.RoadCrossRoot.Calc
open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw RawBLPWellFormed RawPointerWords
open LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA2
open RawStableFrontier RawCallOrder RawLiteralReach RawRankCutCertificates
open RawMacroLeaves (Ranked)
open BOPath BOPath.Above BOPath.Above.Words BOPath.Above.Product PointerCover.Stack
open BOPath.Successor
open RawTransientClosure RawReplicaSweep RawFrozenSuffixCopy RawIsolatedProduct
#check @E_suffix
#check @RawIsolatedProduct.omega_pointer_rank
#check @RawIsolatedProduct.omegaPointer
#print RawFrozenSuffixCopy.Lift
#check @inflate_valid
#check @deflate_valid
#print RawNodeProjection.Pure
#print Ranked
#check @root_walk
#print CompositeInput
#check @Covered
#print Recipe.replay
def jstar : Pat := base ++ [([0,3,4],1),([0,4,5],1),nodeRow 4 5]
example : Raw.case jstar = .limit := by decide
example : ¬ stem <+: jstar := by decide
example : E jstar 1 = some (base ++ [([0,3,4],1),([0,4,5],1),([0,5,6],1)]) := by decide
example : E jstar 2 = some (base ++ [([0,3,4],1),([0,4,5],1),([0,5,6],1),([0,6,7],1),([0,7,8],1)]) := by decide
example : Raw.case (base ++ [([0,3,4],1),([0,4,5],1),([0,5,6],1)]) = .del := by decide
end LogicUnity.CrossRepo.RoadCrossRoot.Calc
