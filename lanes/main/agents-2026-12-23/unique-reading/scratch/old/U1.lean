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
#eval lifted epsStep 0 9
#eval lifted epsStep 1 9
#eval lifted epsStep 2 9
#eval (Sp.ins 0 sd sd).step 9
#eval (Sp.ins 2 sd sd).step 9
#eval sd.rows
#eval (Wd.put .eps sd).den 9
#eval (Wd.sm .eps [nodeRow 3 4,nodeRow 4 5] 3).den 9
end LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen
