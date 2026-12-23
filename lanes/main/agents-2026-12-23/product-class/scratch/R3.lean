import OpsPlace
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
def tm (s : String) (P : Pat) (k : ℕ) : IO Unit := do
  let a ← IO.monoMsNow
  let r := (valP k P).map fun t => ((tapeZ t).length, allB t, inzB t)
  let q := s!"{r}"
  let b ← IO.monoMsNow
  IO.println s!"{s}: rows {P.length}, (canonical rows, allB, inzB) = {q}, {b-a} ms"
def S := tapeW (pureD .seed)
#eval tm "mixP" mixP 2
#eval tm "seed^2 short" (stem ++ product factorRows factorRows) 2
#eval tm "seed^omega" (stem ++ layer 1 factorRows atomRows) 2
#eval tm "seed^seed" (stem ++ layer 1 factorRows factorRows) 2
#eval tm "seed^2 canonical" (stem ++ product S S) 2
