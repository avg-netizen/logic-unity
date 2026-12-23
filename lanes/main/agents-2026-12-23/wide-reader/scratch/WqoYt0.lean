import LogicUnity.CrossRepo.RoadCrossRootWqoXfast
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
namespace Wide
#synth DecidableEq At
#synth DecidableEq Tm
#synth DecidableEq (Option Tm)
#synth DecidableEq (List (Option Tm))
#synth DecidableEq (ℕ×At)
#synth DecidableEq (ℕ×At×At)
#synth DecidableEq SK
#synth DecidableEq (Option SK)
#synth DecidableEq (Option SK × ℕ)

end Wide
end LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen
