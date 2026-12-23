import Probe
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
def cT : Pat := (Tr.row .cls sd ins0 (.one ins0)).rows
def out (U : Pat) : String := let r := runT U; s!"{r.1.isSome} calls {r.2.tk} rd {r.2.rd.size} sm {r.2.sm.size} word {r.2.nw} A {r.2.na} T {r.2.nt}"
#eval tm "12" fun _ => out (cT.take 12)
#eval tm "18" fun _ => out (cT.take 18)
#eval tm "mix 16" fun _ => out (mixT.rows.take 16)
#eval tm "mix 24" fun _ => out (mixT.rows.take 24)
#eval tm "mix 32" fun _ => out (mixT.rows.take 32)
#eval tm "mix 45" fun _ => out (mixT.rows.take 45)
#eval tm "mix 46" fun _ => out (mixT.rows.take 46)
end LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen
