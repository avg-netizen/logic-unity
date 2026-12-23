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
  let b := r.isSome
  IO.println s!"{s} {b}"
  let c ← IO.monoMsNow
  IO.println s!"  {c-a} ms"
def go (s : String) (U : Pat) : IO Unit := do
  IO.println s!"{s} rows {U.length}"
  tm "clT" fun _ => clT U
def capT : Tr := .row .cls sd ins1 (.cap ins1 (.cat aW aW))
#eval go "one" rowOne.rows
#eval go "cap" capT.rows
#eval go "low" lowT.rows
#eval go "let" rowLet.rows
#eval go "three" rowThree.rows
#eval go "mix" mixT.rows
#eval go "bad" (rowThree.rows ++ [nodeRow 5 6])
#eval go "bad2" (rowThree.rows.dropLast)
#eval go "bad3" (rowThree.rows.take 40)
#eval go "stub" (innRows rowThree.rows)
#eval go "three+" (Tr.row .cls rowThree ins1 (.cap ins1 (.cat aW aW))).rows

end LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen
