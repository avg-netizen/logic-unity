import LogicUnity.CrossRepo.RoadMixedFastTape
import LogicUnity.CrossRepo.RoadCrossRootToolMain

/-! Canonical tape and comparison of Mixed tapes over the epsilon step, from the command line.

    lean --run MixedTape.lean TAPE          is it a Mixed tape? its canonical tape
    lean --run MixedTape.lean TAPE TAPE     comparison of the two ranks

Tapes are written as for `tape.sh`; `@FILE` reads one from a file. The search path must contain the built library
(`lake env` in the folder `lean`). The answers are the values of `rewriteFast` and `compareFast`, which are proved
equal to the library's `rewriteTape` and `compareQi` (`canonQi_eq`, `cmpQi_eq`). Reading and writing text is not proved. -/

open LogicUnity.CrossRepo.RoadMixedFast LogicUnity.CrossRepo.BOPath.Above.Product
open LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.Tool.Cli (parse showTape)

def read (s : String) : IO LogicUnity.TrackA.Raw.Pat := do
  let t ← if s.startsWith "@" then IO.FS.readFile (s.drop 1).toString else pure s
  match parse t with
  | .ok P => return P
  | .error e => throw (IO.userError e)

def main (args : List String) : IO Unit := do
  match args with
  | [a] =>
    let U ← read a
    let (r, n) := rewriteFast (epsStep 5) (epsStep 5) U
    match r with
    | none => IO.println s!"Mixed tape: no   ({n} steps counted)"
    | some V =>
      IO.println s!"Mixed tape: yes   ({U.length} rows, {n} steps counted)"
      IO.println s!"canonical tape: {showTape V}   ({V.length} rows{if U == V then ", the tape itself" else ""})"
  | [a, b] =>
    let U ← read a
    let V ← read b
    let (r, n) := compareFast (epsStep 5) (epsStep 5) U V
    let s := match r with
      | none => "none: at least one of them is not a Mixed tape"
      | some .lt => "less: the rank of the first is smaller"
      | some .eq => "equal: the ranks are equal"
      | some .gt => "greater: the rank of the first is larger"
    IO.println s!"comparison: {s}   ({n} steps counted)"
  | _ => IO.println "one or two tapes, please"
