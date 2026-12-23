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
def aB : Bl := .leaf atomRows
def quick (n : String) (B : Bl) : IO Unit := do
  let U := B.rows
  tm n fun _ => s!"rows {U.length} ex {B.ex.isSome} fastD {(Tool.fastD U).isSome} gap {(Tool.gapR Tool.reader U).isSome} asm {(Tool.asmIR U).isSome} cone {(endF (tapeFuel (U.length+3)) (stem++U)).isSome}"
def mx : Bl := .mul aB seedB
def px : Bl := .pow aB seedB
#eval quick "row mx cp" (.row mx (.cp (.st .eps)))
#eval quick "row px cp" (.row px (.cp (.st .eps)))
#eval quick "row mx ov atom" (.row mx (.ov (.st .eps) aB))
#eval quick "row seed ov mx" (.row seedB (.ov (.st .eps) mx))
#eval quick "row seed ov px" (.row seedB (.ov (.st .eps) px))
#eval quick "row e0 ov mx" (.row e0B (.ov (.st .eps) mx))
#eval quick "stub mx" (.stub mx)
#eval quick "stub px" (.stub px)
#eval quick "stub mx eps" (.row (.stub mx) (.cp (.st .eps)))
#eval quick "seed;mx" (timesB seedB mx)

end Wide
end LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen
