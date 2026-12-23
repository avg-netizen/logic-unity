import GenRead
namespace LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen
open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw RawBLPWellFormed RawPointerWords
open LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA2
open RawStableFrontier RawCallOrder RawLiteralReach RawRankCutCertificates
open RawMacroLeaves (Ranked)
open BOPath BOPath.Above BOPath.Above.Words BOPath.Above.Product PointerCover.Stack
open BOPath.Successor
open Alexander313.Carlson (coreBound)
open Order (IsNormal)
open TransfiniteVeblenCodeSem (Diag FixAll sec_zero_coef sec_fix base_fix_of_sec)
open Mixed.Normal
open Trial
open scoped Ordinal
private abbrev O := Ordinal.{0}

open LogicUnity.CrossRepo.RoadCrossRoot.Walk
local notation "εF" => (fun a : O => ε_ a)
#eval epsStep 7
#eval lifted epsStep 1 7
#eval lifted epsStep 2 7
#eval inscribe (atBlock rootZero) rootZero epsStep 7
#eval inscribe (atBlock rootZero) rootZero (lifted epsStep 1) 7
#eval rootZero
#eval (inscribe (atBlock rootZero) (rootZero++rootZero) (lifted epsStep 1) 7).length
#eval (inscribe (atBlock (rootZero++rootZero)) (rootZero) (lifted epsStep 1) 7).length
end LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen
