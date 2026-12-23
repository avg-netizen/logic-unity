import LogicUnity.CrossRepo.RoadCrossRootWqoMkt
import LogicUnity.CrossRepo.RoadCrossRootWqoNormalEx
import LogicUnity.CrossRepo.RoadCrossRootWqoEx
import LogicUnity.CrossRepo.RoadCrossRootFastAll
/-! prof -/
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
  (← IO.getStdout).flush
def sE (X : Pat) := blockE (rowsFuel X.length) X
def lE (X : Pat) := leafE (rowsFuel X.length) X
def blks : Co → List Pat
  | .st _ => []
  | .cat a b => blks a ++ blks b
  | .ov a X => blks a ++ [X]
  | .mk a _ _ => blks a
def stps : Co → ℕ → List (ℕ × Pat)
  | .st T, j => [(j,T)]
  | .cat a b, j => stps a j ++ stps b (j+(a.den j).length)
  | .ov a _, j => stps a j
  | .mk a _ _, j => stps a j
def prof (U : Pat) : IO Unit := do
  IO.println s!"rows {U.length}"
  tmA "nf" (fun _ => nfT U) fun F => match F with
    | .lit _ => "lit"
    | .stub _ => "stub"
    | .row W C _ _ => s!"row base {W.rows.length} sfx {(C.sfx (slot W.rows)).length} blocks {(blks C).map List.length} steps {(stps C (slot W.rows)).map fun p => (p.1,p.2.length)} asks {(asks sE U).map List.length}"
  tmA "leaf" (fun _ => lE U) fun r => s!"{r.isSome}"
  match nfT U with
  | .row W C _ _ =>
    for X in blks C do
      tmA s!" block {X.length} caps {decide (X = capsP X.length)} cuts {((List.range X.length).filter fun i => decide (BCut X i)).length}" (fun _ => sx sE X) fun r => s!"{r.isSome}"
    for p in stps C (slot W.rows) do
      tmA s!" step {p.2.length}" (fun _ => stepOf p.1 p.2) fun r => s!"{r.isSome}"
  | _ => pure ()

end LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen
open LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen in
def main (a : List String) : IO Unit := do
  if a.contains "nest" then prof nestT.rows
  if a.contains "let" then prof rowLet.rows
