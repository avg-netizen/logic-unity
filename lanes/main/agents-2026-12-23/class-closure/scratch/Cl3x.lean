import LogicUnity.CrossRepo.RoadCrossRootOpsCountMap
import LogicUnity.CrossRepo.RoadCrossRootOpsNormLaw
namespace LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen
open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw RawBLPWellFormed RawPointerWords
open LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA2
open RawStableFrontier RawCallOrder RawLiteralReach RawRankCutCertificates
open RawMacroLeaves (Ranked)
open BOPath BOPath.Above BOPath.Above.Words BOPath.Above.Product PointerCover.Stack
open BOPath.Successor
open Alexander313.Carlson (coreBound)
open Order (IsNormal)
open TransfiniteVeblenCodeSem (Diag FixAll sec_zero_coef sec_fix base_fix_of_sec diag_eq_self_iff)
open Mixed.Normal
open Trial
open scoped Ordinal
private abbrev O := Ordinal.{0}
open LogicUnity.CrossRepo.RoadCrossRoot.Walk
local notation "εF" => (fun a : O => ε_ a)
open LogicUnity.CrossRepo.RoadCrossRoot.Compose.Tm (unlayer)
open LogicUnity.CrossRepo RawFrozenSuffixCopy RawIsolatedProduct
open LogicUnity.CrossRepo.RoadCrossRoot.Compose (childOf childOf_iff unLift unLift_lift)
open LogicUnity.CrossRepo.DotCrossRootJunkWord (Clear)
open Joint (JointInput)
open RawBLPWellFormed RawCompletionPrefix
open LogicUnity.CrossRepo.DotCrossRootJunkWord (noteFor noteFor_domain)
namespace Count
open Wide (OrdA)
def cs : List Pat := [base ++ [([1,2,3,4],1),([0,1,3,4,5],2),([0,1,3,4,5,6],2)], base ++ [([1,2,3,4],1),([0,1,2,3,4,5],2),([0,1,4,5,6],2)], base ++ [([0,2,3,4],1),([0,1,2,3,4,5],2),([0,1,4,5,6],2)]]
#eval cs.map fun P => ([10,20,30,40].map fun k => (Tool.wide k P).map (·.isSome), (askB leafAT 12 (completed P)))
#eval cs.map fun P => OmegaLinedSeeds.patternSyntax P
#eval cs.map fun P => (noteFor P).isSome
end Count
end LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen
