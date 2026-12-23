import WqoRead
import LeafTree
import TreeEx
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
#eval innRows [nodeRow 3 4]
#eval opRows .opn [nodeRow 3 4] ((Wd.cap .eps (.one .eps)).den 5)
#eval opRows .inn [nodeRow 3 4] ((Wd.one .eps).den 5)
#check @readT_complete
#print Tr.fits
#print readT
#check @treeD_iff
#check @leafG
#print leafG
end LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen
