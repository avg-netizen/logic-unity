import WqoTapeEx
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
def bs : List Tr := [sd,.leaf (Product.advance atomRows) 0,.leaf [nodeRow 3 4] 1,.leaf [nodeRow 3 4,nodeRow 4 5] 2,.leaf atomRows 0,.leaf [BOGainMultiplication.stub 4,nodeRow 4 5] 1]
#eval bs.map fun b => (b.desc.isSome,b.rows.length,(Tr.stub b).desc.isSome,(List.range 9).map fun n => (leafG n (Tr.stub b).rows).isSome)
#eval bs.map fun b => b.rows
#eval (Tr.row .cls sd ins1 (.cap ins1 aW)).desc.isSome
#eval (Tr.row .cls sd ins1 (.cap .eps aW)).desc.isSome
#eval [Tr.row .cls sd .eps (.cap ins1 (.one .eps)),Tr.row .cls sd ins1 (.cap .eps (.one .eps)),Tr.row .cls sd ins1 (.cap ins1 (.cat aW (.one .eps))),Tr.row .cls sd ins1 (.cat aW (.cap .eps (.one .eps))),Tr.row .cls sd ins1 (.cat aW (.cap ins1 (.one .eps)))].map fun s => s.desc.isSome
end LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen
