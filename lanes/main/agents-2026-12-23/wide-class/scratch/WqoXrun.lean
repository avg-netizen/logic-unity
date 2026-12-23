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
def tm (n : String) (f : Unit → String) : IO Unit := do
  let t0 ← IO.monoMsNow
  let s := f ()
  IO.print s!"{n}: {s}"
  let t1 ← IO.monoMsNow
  IO.println s!"  ms {t1-t0}"
def comps (n : String) (U : Pat) : IO Unit := do
  IO.println s!"== {n}: {U.length} rows"
  tm "  fastD" fun _ => toString (Tool.fastD U).isSome
  tm "  gapR" fun _ => toString (Tool.gapR Tool.reader U).isSome
  tm "  asmIR" fun _ => toString (Tool.asmIR U).isSome
  tm "  cone" fun _ => toString (endF (tapeFuel (U.length+3)) (stem++U)).isSome
  tm "  leafCF" fun _ => toString (leafCF (stem++U))
def lowR : Pat := [([0, 1, 2, 3, 4, 5], 3), ([3, 4, 5, 6], 1), ([0, 1, 2, 5, 6, 7], 3), ([3, 4, 7, 8], 1), ([0, 1, 2, 7, 8, 9], 3),
  ([0, 1, 2, 7, 9, 10], 3), ([0, 1, 2, 9, 10, 11], 3), ([3, 4, 11, 12], 1), ([0, 1, 2, 11, 12, 13], 3)]
def aB : Bl := .leaf atomRows
#eval comps "low" lowR
#eval comps "seed; seed" (timesB seedB seedB).rows
#eval comps "seed; atom^2" (timesB seedB (.mul aB aB)).rows
#eval comps "seed; atom*seed" (timesB seedB (.mul aB seedB)).rows
#eval comps "seed; seed*atom" (timesB seedB (.mul seedB aB)).rows
#eval comps "seed; seed*seed" (timesB seedB (.mul seedB seedB)).rows
#eval comps "seed; pow seed atom" (timesB seedB (.pow seedB aB)).rows
#eval comps "seed; pow atom seed" (timesB seedB (.pow aB seedB)).rows
#eval comps "seed; pow seed seed" (timesB seedB (.pow seedB seedB)).rows

end Wide
end LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen
