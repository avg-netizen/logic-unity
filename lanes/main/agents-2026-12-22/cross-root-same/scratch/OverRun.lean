import OverEx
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
instance : Inhabited NONote := ⟨0⟩
#eval IO.println s!"small letters {(smallG 3 towX).map (fun f => reprStr f.1)} {(smallG 3 sqX).map (fun f => reprStr f.1)}"
#eval IO.println s!"rows {overT.rows.length} {overL.rows.length}; last rows {(overT.rows.drop (overT.rows.length-4))}"
#eval tm "treeF 3 overT" fun _ => toString (treeF 3 overT.rows).isSome
#eval tm "treeF 3 overL" fun _ => toString (treeF 3 overL.rows).isSome
#eval tm "treeF 0 ptrE" fun _ => toString (treeF 0 ptrE).isSome
#eval tm "treeF 0 deepL" fun _ => toString (treeF 0 deepL.rows).isSome
#eval tm "treeF 0 deepT" fun _ => toString (treeF 0 deepT.rows).isSome
#eval tm "treeF 60 mixT" fun _ => toString (treeF 60 mixT.rows).isSome
#eval tm "treeF 60 letT" fun _ => toString (treeF 60 letT.rows).isSome
end LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen
