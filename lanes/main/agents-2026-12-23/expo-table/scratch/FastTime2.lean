import FastAll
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
open LogicUnity.CrossRepo.RoadCrossRoot.Compose
open LogicUnity.CrossRepo.RoadCrossRoot.Compose.Tm (expo cutAt selfAlt nextAlt pureAlt unlayer indexTm nextTm mulPow)
def tm (s : String) (f : Unit → String) : IO Unit := do
  let t ← IO.monoMsNow; let b := f (); IO.eprint s!"{s}: {b}"; let u ← IO.monoMsNow; IO.eprintln s!", {u-t} ms"
def mix3 : Pat := mixT.rows ++ mixT.rows ++ mixT.rows
def cT : Pat := (Tr.row .cls sd ins0 (.one ins0)).rows
def twelve : List (String × Pat) :=
  ([12,13,14,15,16,18].map fun n => ("cT",cT.take n)) ++ ([12,14,16].map fun n => ("mixT",mixT.rows.take n)) ++ ([13,14,16].map fun n => ("letT",letT.rows.take n))
def out (U : Pat) : String :=
  let r := runE U; let s := r.2
  s!"{U.length} rows, in the class {r.1.isSome}, {s.tk} calls, all calls {s.tk + s.rd.cost (leafCost (budget U)) + s.sm.cost (leafCost (budget U))}, {s.rd.all.length} tapes, {s.sm.all.length} blocks"
def one : IO Unit := do
  let i := ((← IO.getEnv "TAPE").bind String.toNat?).getD 0
  if i = 0 then for x in twelve do tm x.1 fun _ => out x.2
  else if i = 1 then for n in [46,92,95,101,107,110,113,138] do
    tm s!"small {n}" fun _ => toString (blockE (budget mix3) (mix3.take n)).isSome
    tm s!"leaf {n}" fun _ => toString (leafE (budget mix3) (mix3.take n)).isSome
  else tm "mixT copies" fun _ => out (mix3.take i)
#eval one
end LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen
