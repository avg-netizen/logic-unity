import SameEx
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

#eval IO.println s!"rows {sameT.rows.length} {sameC.rows.length} {sameL.rows.length}"
#eval tm "treeF 3 sameT" fun _ => toString (treeF 3 sameT.rows).isSome
#eval tm "treeF 3 sameC" fun _ => toString (treeF 3 sameC.rows).isSome
#eval tm "treeF 3 sameL" fun _ => toString (treeF 3 sameL.rows).isSome
#eval tm "treeF 3 repT 1" fun _ => toString (treeF 3 (repT 1).rows).isSome
#eval tm "treeF 0 ptrE" fun _ => toString (treeF 0 ptrE).isSome
#eval tm "treeF 60 mixT" fun _ => toString (treeF 60 mixT.rows).isSome
end LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen
