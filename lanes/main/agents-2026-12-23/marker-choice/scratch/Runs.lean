import WqoClass
import LogicUnity.CrossRepo.RoadCrossRootWqoNormalEx
/-! t -/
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
def tm (s : String) (f : Unit → Option Desc) : IO Unit := do
  let a ← IO.monoMsNow
  let r := f ()
  IO.println s!"{s} {r.isSome}"
  let c ← IO.monoMsNow
  IO.println s!"  {c-a} ms"
def go (s : String) (U : Pat) : IO Unit := do
  IO.println s!"{s} rows {U.length}"
  tm "clQ" fun _ => clQ 60 U
  tm "treeF" fun _ => treeF 60 U
#eval go "one" rowOne.rows
#eval go "cap" capT.rows
#eval go "mix" mixT.rows
#eval go "bad3" (rowThree.rows.take 40)
#eval go "three" rowThree.rows
#eval go "let" rowLet.rows

end LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen
