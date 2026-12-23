import PtrRead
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
def tm (s : String) (f : Unit → String) : IO Unit := do
  let a ← IO.monoMsNow
  let r := f ()
  IO.println s!"{s} {r}"
  let b ← IO.monoMsNow
  IO.eprintln s!"{s} {b-a} ms"
def pA : Wd := .one ins0
def pB : Wd := .cat (.one .eps) (.one ins1)
def pE : Pat := ptrRows sd.rows pA.den pB.den
#eval IO.eprintln s!"rows {pE.length}"
#eval tm "ptrF 0" fun _ => toString (ptrF 0 pE).isSome
#eval tm "treeF 0" fun _ => toString (treeF 0 pE).isSome
#eval tm "ptrC 60" fun _ => toString (ptrC 60 (stem ++ pE)).isSome
end LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen
