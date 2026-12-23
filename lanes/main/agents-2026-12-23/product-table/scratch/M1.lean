import LogicUnity.CrossRepo.RoadCrossRootOpsPlace
import LogicUnity.CrossRepo.RoadCrossRootWqoMkt
import LogicUnity.CrossRepo.RoadCrossRootFastAll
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
open LogicUnity.CrossRepo.RoadCrossRoot.Compose (Te)
def tm (s : String) (f : Unit → String) : IO Unit := do
  let a ← IO.monoMsNow
  let q ← IO.lazyPure f
  let b ← IO.monoMsNow
  IO.println s!"  {s}: {q}, {b-a} ms"
def two : Pat := product factorRows factorRows
def pw : Pat := layer 1 factorRows factorRows
def go (n : String) (U : Pat) : IO Unit := do
  IO.println s!"{n}, {U.length} rows"
  tm "rowsFuel digits" fun _ => toString (toString (rowsFuel U.length)).length
  tm "asmI old" fun _ => toString (asmI U).isSome
  tm "expoP new" fun _ => toString (expoP (rowsFuel U.length) U).1.isSome
  tm "descT" fun _ => toString (descT U).isSome
  tm "readD" fun _ => toString (readD U).isSome
  tm "treeOf" fun _ => toString (treeOf U).isSome
  tm "expQ" fun _ => toString (expQ U).isSome
#eval go "mix" (product atomRows factorRows)
#eval go "seed" factorRows
#eval go "two" two
#eval go "pw" pw
