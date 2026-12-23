import WriteTape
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
def sz (t : Tr) : String := match t.desc with
  | none => "no description"
  | some D => s!"{t.rows.length} -> {(tapeD D).length}"
#eval IO.eprintln s!"rows of mixT, letT, ptrS, deepL, nestT and of their canonical tapes: {sz mixT}, {sz letT}, {sz ptrS}, {sz deepL}, {sz nestT}"
#eval tm "canonG 0 mixT" fun _ => toString ((canonG 0 (stem ++ mixT.rows)).map List.length)
#eval tm "canonG 0 ptrE" fun _ => toString (canonG 0 (stem ++ ptrE) == canonG 0 (stem ++ ptrS.rows))
end LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen
