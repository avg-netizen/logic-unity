import LogicUnity.CrossRepo.RoadCrossRootOpsPlace
import LogicUnity.CrossRepo.RoadCrossRootWqoTrb
import LogicUnity.CrossRepo.RoadCrossRootWqoNormalEx
import LogicUnity.CrossRepo.RoadCrossRootWqoEx
/-! times: `lean --run RunB.lean <names>`; with `old` also `treeOf` -/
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
def tmA (s : String) (f : Unit → String) : IO Unit := do
  let a ← IO.monoMsNow
  let o ← IO.lazyPure f
  let c ← IO.monoMsNow
  IO.println s!"{s} {o} {c-a} ms"
  (← IO.getStdout).flush
def showT (U : Pat) : Option Tr → String
  | none => "none"
  | some s => s!"rows right {decide (s.rows = U)}, nodes {s.cnt}"
def goA (s : String) (U : Pat) (r : Bool) : IO Unit := do
  IO.println s!"{s} rows {U.length}"
  tmA " treeB" fun _ => showT U (treeB U)
  tmA " rdB" fun _ => s!"{(rdB U).isSome}"
  tmA " litAll" fun _ => s!"tests {(tbsOf U).tk}, all calls {litAll U}"
  if r then tmA " treeOf" fun _ => showT U (treeOf U)
def tapes : List (String × Pat) := [("one",rowOne.rows),("mix",mixT.rows),("cap",capT.rows),("three",rowThree.rows),("let",rowLet.rows),
  ("three40",rowThree.rows.take 40),("mix30",mixT.rows.take 30),("nest",nestT.rows),("nest100",nestT.rows.take 100)]

#eval (factorRows.length, mixP.length, (product factorRows factorRows).length)
#eval [product factorRows factorRows, layer 1 factorRows atomRows, layer 1 factorRows factorRows].map fun U =>
  ((endpointQ (tapeFuel (stem++U).length) (stem++U)).isSome, (gapT U).isSome, (leafF (stem++U)).isSome)
#eval (tapes.forM fun x => goA x.1 x.2 false : IO Unit)
end LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen
