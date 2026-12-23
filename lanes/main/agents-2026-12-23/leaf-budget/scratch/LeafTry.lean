import LeafRun
import TreeEx
import RepEx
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
  let t ← IO.monoMsNow; let b := f (); IO.eprint s!"{s} {b}"; let u ← IO.monoMsNow; IO.eprintln s!" {u-t} ms"
def omR : Pat := [nodeRow 3 4]
def tow : Pat := [nodeRow 3 4,nodeRow 4 5,nodeRow 5 6]
#eval IO.eprintln s!"rows {factorRows.length} {mixT.rows.length} {letT.rows.length} {nestT.rows.length} {betT.rows.length} {overT.rows.length}"
#eval tm "descT mixT" fun _ => toString (descT mixT.rows).isSome
#eval tm "descT letT" fun _ => toString (descT letT.rows).isSome
#eval tm "descT betT" fun _ => toString (descT betT.rows).isSome
#eval tm "descT overT" fun _ => toString (descT overT.rows).isSome
#eval tm "cmpT mixT letT" fun _ => reprStr (cmpT mixT.rows letT.rows)
#eval tm "treeT one ins0" fun _ => toString (treeT (Tr.row .cls sd ins0 (.one ins0)).rows).isSome
#eval tm "treeT one ins0 less one" fun _ => toString (treeT (Tr.row .cls sd ins0 (.one ins0)).rows.dropLast.dropLast).isSome
#eval tm "treeT mixT" fun _ => toString (treeT mixT.rows).isSome
#eval tm "treeT mixT less one" fun _ => toString (treeT mixT.rows.dropLast).isSome
end LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen
