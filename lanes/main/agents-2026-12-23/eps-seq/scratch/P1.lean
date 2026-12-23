import LogicUnity.CrossRepo.RoadCrossRootToolMain
open LogicUnity.TrackA.Raw LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen
open LogicUnity.TrackA
open LogicUnity.CrossRepo.RawCallOrder Tool Tool.Cli
open Wide.Ask (Ty WT)
/-- The rank of a tape in `OrdW` as text, with depth up to 6; `?`: none. -/
partial def rk (P : Pat) (top : Nat := 200) : IO String := do
  let rec go (k : Nat) (P : Pat) : IO String := do
    if k > top then return "?"
    match Raw.case P with
      | .M => match Raw.M P with
        | some Q => go (k+1) Q
        | none => return "?"
      | c =>
        let t0 ← IO.monoMsNow
        let r ← IO.asTask (IO.lazyPure fun _ => (Wide.leafWF P).map fun t => tmS (Wide.back t)) .dedicated
        let mut n := 0
        while n < 80 && !(← IO.hasFinished r) do IO.sleep 100; n := n+1
        let w := s!"[{k} copy steps, then rule {match c with | .limit => 4 | .successor => 3 | .del => 2 | .zero => 1 | .M => 5}; {P.length} rows; {(← IO.monoMsNow) - t0} ms]"
        if ← IO.hasFinished r then
          match ← IO.ofExcept r.get with
          | some t => return t ++ "   " ++ w
          | none => return "none " ++ w
        else return "late " ++ w ++ showTape P
  go 0 P
def members (P : Pat) (n : Nat) (show' : Bool) : IO Unit := do
  for i in List.range n do
    match memberF 400 i P with
    | none => IO.println "  no member"
    | some (_,Q) =>
      IO.println s!"  {i}: {← rk Q}   ({Q.length} rows){if show' then " " ++ showTape Q else ""}"; (← IO.getStdout).flush
def main (a : List String) : IO Unit := do
  let n := (a.headD "2").toNat!
  for s in a.tail do
    let sh := s.startsWith "!"
    let s := if sh then String.ofList (s.toList.drop 1) else s
    if s.startsWith "@" then
      match readTape ((← IO.FS.readFile (String.ofList (s.toList.drop 1))).toList.filter fun c => !c.isWhitespace) [] with
      | .error e => IO.println s!"== {s}: {e}"
      | .ok P => IO.println s!"== {s}: {← rk P}  chain {inChain P} rows {P.length} {showTape P}"; members P n sh
    else match readText s with
      | .error e => IO.println s!"== {s}: {e}"
      | .ok t => match t.nt with
        | none => IO.println s!"== {s}: no term"
        | some w => match w.tape with
          | none => IO.println s!"== {s} = {tmS w.tm}: no tape"
          | some P => IO.println s!"== {s} = {tmS w.tm}  chain {inChain P} rows {P.length} {showTape P}"; members P n sh
