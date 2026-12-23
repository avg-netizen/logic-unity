import LeafRun
import FastRead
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
/-! Timing of the reader with a memory, in the interpreter. -/
def tm (s : String) (f : Unit → String) : IO Unit := do
  let t ← IO.monoMsNow; let b := f (); IO.eprint s!"{s}: {b}"; let u ← IO.monoMsNow; IO.eprintln s!", {u-t} ms"
/-- The closing over one step of stage 0; its first 12 rows are the tape of the note `leaf-budget`. -/
def cT : Pat := (Tr.row .cls sd ins0 (.one ins0)).rows
def out (U : Pat) : String := let r := runT U; s!"{U.length} rows, in the class {r.1.isSome}, {r.2.tk} calls"
def twelve : List (String × Pat) :=
  ([12,13,14,15,16,18].map fun n => ("cT",cT.take n)) ++ ([12,14,16].map fun n => ("mixT",mixT.rows.take n)) ++ ([13,14,16].map fun n => ("letT",letT.rows.take n))
def one : IO Unit := do
  let i := ((← IO.getEnv "TAPE").bind String.toNat?).getD 0
  let x := twelve.getD i ("",[])
  tm s!"old {i} {x.1} {x.2.length} rows, in the class" fun _ => toString (descT x.2).isSome
#eval one
end LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen
