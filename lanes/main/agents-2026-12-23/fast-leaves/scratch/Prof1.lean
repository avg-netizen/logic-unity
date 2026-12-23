import LogicUnity.CrossRepo.RoadCrossRootWqoTrb
import LogicUnity.CrossRepo.RoadCrossRootWqoNormalEx
import LogicUnity.CrossRepo.RoadCrossRootWqoEx
import LogicUnity.CrossRepo.RoadCrossRootUniqRead
/-! where one leaf test spends its time: `lean --run Prof1.lean <names>` -/
namespace LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen
open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw RawBLPWellFormed RawPointerWords
open LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA2
open RawStableFrontier RawCallOrder RawLiteralReach RawRankCutCertificates
open BOPath BOPath.Above BOPath.Above.Words BOPath.Above.Product PointerCover.Stack
open Mixed.Normal
open LogicUnity.CrossRepo.RoadCrossRoot.Walk
def tmA (s : String) (f : Unit → String) : IO Unit := do
  let a ← IO.monoMsNow
  let o ← IO.lazyPure f
  let c ← IO.monoMsNow
  IO.println s!"{s} {o} {c-a} ms"
  (← IO.getStdout).flush
def prof (s : String) (U : Pat) : IO Unit := do
  IO.println s!"{s} rows {U.length}"
  let n := rowsFuel U.length
  tmA " nfT" fun _ => s!"{match nfT U with | .lit _ => "lit" | .stub _ => "stub" | .row .. => "row"}"
  tmA " describe" fun _ => s!"{(describe (epsStep 5) (stem++U)).isSome}"
  tmA " descF" fun _ => s!"{(descF U).isSome}"
  let T0 := PointerCover.Stack.Mixed.Parse.extendBase base5
  tmA " occ T0" fun _ => s!"{occ T0 U}"
  tmA " move0" fun _ => s!"{(rdMove T0 (fun _ => none) U).isSome}"
  let T1 := PointerCover.Stack.Mixed.Parse.nextBase T0
  tmA " T1 5" fun _ => s!"{(T1 5).length}"
  tmA " occ T1" fun _ => s!"{occ T1 U}"
  let T2 := PointerCover.Stack.Mixed.Parse.nextBase T1
  tmA " T2 5" fun _ => s!"{(T2 5).length}"
  tmA " occ T2" fun _ => s!"{occ T2 U}"
  tmA " expoP" fun _ => let r := expoP n U; s!"{r.1.isSome} {r.2.tk}"
  tmA " pathF" fun _ => let r := pathF n U; s!"{r.1.isSome} {r.2}"
  tmA " formOK" fun _ => s!"{U.all formOK}"
  tmA " endF" fun _ => s!"{(endF n (stem++U)).isSome}"
  tmA " leafE" fun _ => s!"{(leafE n U).isSome}"
  tmA " tbsOf" fun _ => s!"{(tbsOf U).tk}"
def tapes : List (String × Pat) := [("three",rowThree.rows),("let",rowLet.rows),("nest",nestT.rows),("big",bigT.rows)]
end LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen
open LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen in
def main (a : List String) : IO Unit := do
  for x in tapes do
    if a.contains x.1 then prof x.1 x.2
