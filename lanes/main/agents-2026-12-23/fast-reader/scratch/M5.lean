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
def Tri.all {β : Type} : Tri β → List β | .lf l => l | .nd a b => a.all ++ b.all
def rdk (U : Pat) : List Pat := (runT U).2.rd.all.map Prod.fst
def nolf (U : Pat) : Option Desc × Mem := readM (fun X => if X = factorRows then leafQ 60 X else none) (smallQ (budget U)) (U.length+1) U .start
#eval let U := cT.take 18; tm "18 leaves" fun _ => toString ((rdk U).map fun X => (leafQ (budget U) X).isSome)
#eval let U := cT.take 18; tm "18 leaves long" fun _ => toString ((rdk U).map fun X => (leafQ (budget X) X).isSome)
#eval let U := cT.take 18; tm "18 leaves long 60" fun _ => toString ((rdk U).map fun X => (leafQ 60 X).isSome)
#eval let U := cT.take 18; tm "18 no leaf" fun _ => toString (nolf U).2.tk
#eval let U := mixT.rows.take 24; tm "mix24 no leaf" fun _ => toString (nolf U).2.tk
end LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen
