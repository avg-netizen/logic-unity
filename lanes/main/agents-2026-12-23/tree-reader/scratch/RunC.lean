import WqoMkt
import LogicUnity.CrossRepo.RoadCrossRootWqoNormalEx
/-! times -/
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
def tmA {α : Type} (s : String) (f : Unit → α) (p : α → String) : IO Unit := do
  let a ← IO.monoMsNow
  let o ← IO.lazyPure fun _ => p (f ())
  let c ← IO.monoMsNow
  IO.println s!"{s} {o} {c-a} ms"
def goA (s : String) (U : Pat) : IO Unit := do
  IO.println s!"{s} rows {U.length}"
  pure ()
  tmA " cl" (fun _ => cl smM0 lfM0 U) fun r => s!"{r.isSome}"
def tapes : List (String × Pat) := [("one",rowOne.rows),("cap",capT.rows),("mix",mixT.rows),("three40",rowThree.rows.take 40),("mix30",mixT.rows.take 30),
  ("three",rowThree.rows),("let",rowLet.rows)]

end LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen
open LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen in
def main (a : List String) : IO Unit := do
  for x in tapes do
    if a.contains x.1 then goA x.1 x.2
    (← IO.getStdout).flush
