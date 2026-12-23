import LogicUnity.CrossRepo.RoadCrossRootWqoTrb
import LogicUnity.CrossRepo.RoadCrossRootWqoNormalEx
import LogicUnity.CrossRepo.RoadCrossRootWqoEx
/-! the exponent part of one leaf test, in pieces -/
namespace LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen
open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw RawBLPWellFormed RawPointerWords
open LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA2
open RawStableFrontier RawCallOrder RawLiteralReach RawRankCutCertificates
open BOPath BOPath.Above BOPath.Above.Words BOPath.Above.Product PointerCover.Stack
open Mixed.Normal
open LogicUnity.CrossRepo.RoadCrossRoot.Walk
open LogicUnity.CrossRepo.RoadCrossRoot.Compose
open LogicUnity.CrossRepo.RoadCrossRoot.Compose.Tm (expo cutAt selfAlt nextAlt pureAlt unlayer indexTm nextTm mulPow)
def tmA (s : String) (f : Unit → String) : IO Unit := do
  let a ← IO.monoMsNow
  let o ← IO.lazyPure f
  let c ← IO.monoMsNow
  IO.println s!"{s} {o} {c-a} ms"
  (← IO.getStdout).flush
def lst {β : Type} : Tri β → List β
  | .lf l => l
  | .nd a b => lst a ++ lst b
def prof (s : String) (U : Pat) : IO Unit := do
  IO.println s!"{s} rows {U.length}"
  tmA " pureAlt" fun _ => s!"{(pureAlt U).isSome}"
  tmA " self,next" fun _ => s!"{(selfAlt (fun _ => none) U).isSome} {(nextAlt (fun _ => none) U).isSome}"
  tmA " cuts" fun _ => s!"{((List.range U.length).filter fun i => (cutAt (fun _ => some .z) U i).isSome).length}"
  let t := tbsOf U
  let sk := lst t.sm; let lk := lst t.lf
  tmA " tests" fun _ => s!"small {sk.map fun p => p.1.length} leaves {lk.map fun p => (p.1.length,p.2.isSome)}"
  tmA " small again" fun _ => s!"{(sk.filter fun p => (smE p.1).isSome).length}"
  tmA " leaves again" fun _ => s!"{(lk.filter fun p => (lfE p.1).isSome).length}"
  tmA " leaves describe" fun _ => s!"{(lk.filter fun p => (describe (epsStep 5) (stem++p.1)).isSome).length}"
  tmA " leaves descF" fun _ => s!"{(lk.filter fun p => (descF p.1).isSome).length}"
  tmA " leaves expoP" fun _ => s!"{(lk.filter fun p => (expoP (rowsFuel p.1.length) p.1).1.isSome).length}"
  tmA " leaves pureAlt" fun _ => s!"{(lk.filter fun p => (pureAlt p.1).isSome).length}"
  tmA " leaves pathF" fun _ => s!"{(lk.filter fun p => (pathF (rowsFuel p.1.length) p.1).1.isSome).length}"
  tmA " leaves cuts" fun _ => s!"{(lk.filter fun p => ((List.range p.1.length).any fun i => (cutAt (fun _ => none) p.1 i).isSome)).length}"
def tapes : List (String × Pat) := [("three",rowThree.rows),("let",rowLet.rows),("nest",nestT.rows),("big",bigT.rows)]
end LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen
open LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen in
def main (a : List String) : IO Unit := do
  for x in tapes do
    if a.contains x.1 then prof x.1 x.2
