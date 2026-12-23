import OpsTab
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
  let q ← IO.lazyPure f
  let b ← IO.monoMsNow
  IO.println s!"{s}: {q}, {b-a} ms"
def g (s : String) (U : Pat) : IO Unit := tm s!"{s}, {U.length} rows" fun _ => let r := blkY U .start; s!"{r.1.isSome}, calls {r.2.tk}"
#eval g "product atom seed" (product atomRows factorRows)
#eval g "seed^2" (product factorRows factorRows)
#eval g "seed^seed" (layer 1 factorRows factorRows)
#eval g "seed^4" (product (product factorRows factorRows) (product factorRows factorRows))
#eval g "(seed^2)^(seed^2)" (layer 1 (product factorRows factorRows) (layer 1 factorRows factorRows))
