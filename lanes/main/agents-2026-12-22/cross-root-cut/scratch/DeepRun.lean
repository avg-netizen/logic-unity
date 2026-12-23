import DeepEx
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
def tm (s : String) (f : Unit → String) : IO Unit := do
  let a ← IO.monoMsNow
  let r := f ()
  IO.println s!"{s} {r}"
  let b ← IO.monoMsNow
  IO.eprintln s!"{s} {b-a} ms"
#eval IO.eprintln s!"rows {ptrE.length} {deepL.rows.length} {deepT.rows.length}"
#eval tm "treeF 0 ptrE" fun _ => toString (treeF 0 ptrE).isSome
#eval tm "treeF 0 deepL" fun _ => toString (treeF 0 deepL.rows).isSome
#eval tm "treeC 60 mixT" fun _ => toString (treeC 60 (stem ++ mixT.rows)).isSome
#eval tm "treeF 0 deepT" fun _ => toString (treeF 0 deepT.rows).isSome
end LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen
