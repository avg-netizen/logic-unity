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
def tm (s : String) (f : Unit → String) : IO Unit := do
  let t ← IO.monoMsNow; let b := f (); IO.eprint s!"{s} {b}"; let u ← IO.monoMsNow; IO.eprintln s!" {u-t} ms"
#eval IO.eprintln s!"rows {mixT.rows.length} {letT.rows.length} {nestT.rows.length}"
#eval tm "treeF 0 mixT" fun _ => toString (treeF 0 mixT.rows).isSome
#eval tm "treeF 0 letT" fun _ => toString (treeF 0 letT.rows).isSome
#eval tm "treeC 60 mixT" fun _ => toString (treeC 60 (stem ++ mixT.rows)).isSome
#eval tm "treeC 60 letT" fun _ => toString (treeC 60 (stem ++ letT.rows)).isSome
#eval tm "treeF 0 nestT" fun _ => toString (treeF 0 nestT.rows).isSome
end LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen
