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
def leaf (n : String) (U : Pat) : IO Unit := do
  tm s!"leaf {n} {U.length}" fun _ => toString (leafQ (budget U) U).isSome
  tm s!"small {n} {U.length}" fun _ => toString (smallQ (budget U) U).isSome
def mix3 : Pat := mixT.rows ++ mixT.rows ++ mixT.rows
def bud (U : Pat) : IO Unit := tm s!"budget, binary digits, {U.length} rows" fun _ => toString (Nat.log2 (budget U)+1)
def cases : List (IO Unit) := [
  leaf "letT" letT.rows,
  leaf "mixT twice" (mixT.rows ++ mixT.rows),
  tm "letT" fun _ => out (letT.rows.take 20),
  tm "letT" fun _ => out (letT.rows.take 28),
  tm "mixT" fun _ => out (mixT.rows.take 24),
  tm "mixT" fun _ => out (mixT.rows.take 32),
  bud mixT.rows, bud (mix3.take 92), bud (mix3.take 104), bud (mix3.take 116),
  tm "leaf at budget 60, 104 rows" (fun _ => toString (leafQ 60 (mix3.take 104)).isSome),
  tm "leaf at budget 60, 138 rows" (fun _ => toString (leafQ 60 mix3).isSome),
  leaf "mixT, three times" (mix3.take 104),
  leaf "mixT, three times" (mix3.take 116),
  (do for n in [92,95,98,101,104,107,110] do
        tm s!"describe {n}" fun _ => toString (describe (epsStep 5) (stem ++ mix3.take n)).isSome
        tm s!"small {n}" fun _ => toString (smallQ 60 (mix3.take n)).isSome),
  (do for n in [92,104,116,128] do tm s!"describe {n}" fun _ => toString (describe (epsStep 5) (stem ++ mix3.take n)).isSome),
  (do for n in [111,113] do tm s!"small {n}" fun _ => toString (smallQ 60 (mix3.take n)).isSome)]
def one : IO Unit := do
  let i := ((← IO.getEnv "TAPE").bind String.toNat?).getD 0
  cases.getD i (pure ())
#eval one
end LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen
