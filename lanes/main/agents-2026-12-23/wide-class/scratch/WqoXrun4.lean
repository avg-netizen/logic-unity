import WqoXfast
import LogicUnity.CrossRepo.RoadCrossRootWqoWex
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
open LogicUnity.CrossRepo.RoadCrossRoot.Compose (Te)
namespace Wide
def stubM : Pat := stem ++ (Bl.stub (.mul (.leaf atomRows) seedB)).rows
set_option profiler true
theorem k1 : (endF (tapeFuel stubM.length) stubM).isSome = false := by decide +kernel
theorem k2 : (Tool.fastD (stubM.drop 3)).isSome = false := by decide +kernel
theorem k3 : (Tool.gapR Tool.reader (stubM.drop 3)).isSome = false := by decide +kernel
theorem k4 : (Tool.asmIR (stubM.drop 3)).isSome = false := by decide +kernel

end Wide
end LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen
