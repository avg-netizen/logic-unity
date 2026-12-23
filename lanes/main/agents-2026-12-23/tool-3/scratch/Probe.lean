import LogicUnity.CrossRepo.RoadCrossRootFastRead
import LogicUnity.CrossRepo.RoadCrossRootUniqSrc
import LogicUnity.CrossRepo.RoadCrossRootLeafJoin
import LogicUnity.CrossRepo.RoadCrossRootWqoMkt
import LogicUnity.CrossRepo.RoadCrossRootFastAll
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
def smE (X : Pat) : Option NONote := blockE (rowsFuel X.length) X
def lfE (U : Pat) : Option Desc := leafE (rowsFuel U.length) U
def D3 (P : Pat) := P.drop 3
def progs : List (String × (Pat → Bool)) := [
  ("old",fun P => (fastD (D3 P)).isSome),
  ("clQ",fun P => (clQ 60 (D3 P)).isSome),
  ("cl0",fun P => (cl smM0 lfM0 (D3 P)).isSome),
  ("clE",fun P => (cl smE lfE (D3 P)).isSome),
  ("tab0",fun P => (((tabOf smM0 lfM0 (D3 P)).1.look (D3 P)).getD none).isSome),
  ("tabE",fun P => (((tabOf smE lfE (D3 P)).1.look (D3 P)).getD none).isSome),
  ("tabM",fun P => (((tabOf smM0 lfE (D3 P)).1.look (D3 P)).getD none).isSome),
  ("path",fun P => (endpointQ (Walk.tapeFuel P.length) P).isSome),
  ("endF",fun P => (endF (Walk.tapeFuel P.length) P).isSome),
  ("expo",fun P => (Compose.Tm.expo (pathQ (rowsFuel (D3 P).length)) ((D3 P).length+1) (D3 P)).isSome),
  ("expoP",fun P => (expoP (rowsFuel (D3 P).length) (D3 P)).1.isSome)]
def main (a : List String) : IO Unit := do
  let lim := (a.headD "1000").toNat!
  let which := (a.getD 1 "").splitOn ","
  for f in a.drop 2 do
    let P := parse (← IO.FS.readFile (if f.startsWith "cut" then s!"../../tool-2/scratch/{f}.txt" else s!"../../tape-tool/tests/{f}.txt"))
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
