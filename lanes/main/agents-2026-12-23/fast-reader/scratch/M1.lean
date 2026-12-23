import LeafRun
import TreeEx
import RepEx
import OverEx
import UniqRead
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
def tp (i n : ℕ) : Pat := (if i = 0 then mixT.rows else letT.rows).take n
def lenW (U : Pat) : String := match endpointQ (budget U) (stem++U) with | some r => toString r.2.length | none => "-"
#eval do
  for i in [0,1] do
    for n in [8,12,16,20,30,40] do
      let U : Pat := tp i n
      tm s!"{n} walk" fun _ => lenW U
      tm s!"{n} leafQ" fun _ => toString (leafQ (budget U) U).isSome
      tm s!"{n} expo none" fun _ => toString (Compose.Tm.expo (fun _ => none) (U.length+1) U).isSome
      tm s!"{n} endpointQ" fun _ => toString (endpointQ (budget U) (stem++U)).isSome
      tm s!"{n} descF" fun _ => toString (descF U).isSome
end LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen
