import LogicUnity.CrossRepo.RoadCrossRootFastRead
import LogicUnity.CrossRepo.RoadCrossRootUniqSrc
import LogicUnity.CrossRepo.RoadCrossRootLeafJoin
import LogicUnity.CrossRepo.RoadCrossRootWqoClass
/-! Times of the single programs on the tapes of `tape-tool/tests`. Arguments: limit in ms, program, files. -/
open LogicUnity.TrackA.Raw LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen
open LogicUnity.CrossRepo.RoadCrossRoot LogicUnity.CrossRepo.BOPath LogicUnity.CrossRepo.BOPath.Above.Product
def forced (r : List Nat) : Option Nat :=
  if r.length % 2 = 1 then some ((r.length-1)/2) else if r.length = 4 then some 1 else none
def parse (s : String) : Pat := (s.trimAscii.toString.splitOn "(").drop 1 |>.map fun t =>
  let p := t.splitOn ")"
  let r := ((p.headD "").splitOn ",").map String.toNat!
  (r,match forced r with | some k => k | none => (((p.getD 1 "").drop 1).toString).toNat!)
def fastD (U : Pat) : Option Desc := (clQ 60 U).orElse fun _ => readD U
def lowR (U : Pat) : Option Compose.Tm := match fastD U with | some (.low f) => some (.ep f .z) | _ => none
def gapTR (U : Pat) := LogicUnity.CrossRepo.DotCrossRootGapTermParse.expoG lowR (U.length+1) U
def leafT (P : Pat) : Bool := (LogicUnity.CrossRepo.DotCrossRootJunkWord.noteFor P).isSome || (P = stem ++ P.drop 3 && ((fastD (P.drop 3)).isSome || (Compose.Tm.expo (pathQ (rowsFuel (P.drop 3).length)) ((P.drop 3).length+1) (P.drop 3)).isSome))
def leafKR (P : Pat) : Bool := (endpointQ (Walk.tapeFuel P.length) P).isSome || leafT P || (P = stem ++ P.drop 3 && (gapTR (P.drop 3)).isSome)
def gapNR (f : Nat) (P : Pat) := if P = stem ++ P.drop 3 then (gapTR (P.drop 3)).bind fun A => LogicUnity.CrossRepo.DotCrossRootGapTerm.termNameG epsStep f (Compose.Tm.pow A) else none
def clauseQ : Joint.Clause := fun f P => (((if P = stem ++ P.drop 3 then (fastD (P.drop 3)).bind (nameC f) else none).orElse fun _ => LogicUnity.CrossRepo.DotCrossRootJunkWord.clearName f P).orElse fun _ => gapNR f P)
def progs : List (String × (Pat → Bool)) := [
  ("readD",fun P => (readD (P.drop 3)).isSome),
  ("treeF",fun P => (treeF 60 (P.drop 3)).isSome),
  ("clQ",fun P => (clQ 60 (P.drop 3)).isSome),
  ("path",fun P => (endpointQ (Walk.tapeFuel P.length) P).isSome),
  ("path60",fun P => (endpointQ 60 P).isSome),
  ("expo",fun P => (Compose.Tm.expo (pathQ (rowsFuel (P.drop 3).length)) ((P.drop 3).length+1) (P.drop 3)).isSome),
  ("gap",fun P => (LogicUnity.CrossRepo.DotCrossRootGapTermParse.expoG lowR ((P.drop 3).length+1) (P.drop 3)).isSome),
  ("name8",fun P => (Joint.nameJ clauseQ 8 P).isSome),
  ("name24",fun P => (Joint.nameJ clauseQ 24 P).isSome),
  ("ordL",fun P => match askB leafT 64 P with | some b => b | none => false),
  ("ordK",fun P => match askB leafKR 64 P with | some b => b | none => false),
  ("cname",fun P => (clauseQ 24 P).isSome),
  ("fastD",fun P => (fastD (P.drop 3)).isSome),
  ("tapeS",fun P => match readD (P.drop 3) with | some D => (tapeS D).length < 10000 | none => false)]
def main (a : List String) : IO Unit := do
  let lim := (a.headD "1000").toNat!
  let which := (a.getD 1 "").splitOn ","
  for f in a.drop 2 do
    let P := parse (← IO.FS.readFile (if f.startsWith "cut" then s!"{f}.txt" else s!"../../tape-tool/tests/{f}.txt"))
    let mut out := s!"{f} ({P.length})"
    for (n,p) in progs do
      if which.contains n then
        let s ← IO.monoMsNow
        let t := Task.spawn (prio := .dedicated) fun _ => p P
        while !(← IO.hasFinished t) && (← IO.monoMsNow) - s < lim do IO.sleep 5
        let e := (← IO.monoMsNow) - s
        out := out ++ s!"  {n}: " ++ if ← IO.hasFinished t then s!"{t.get} {e}" else s!"- {e}"
    IO.println out
    (← IO.getStdout).flush
  IO.Process.exit 0
