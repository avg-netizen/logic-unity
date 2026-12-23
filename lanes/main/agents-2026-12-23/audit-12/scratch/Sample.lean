import LogicUnity.CrossRepo.RoadCrossRootOpsCountStay
import LogicUnity.CrossRepo.RoadCrossRootTool
/-! Class answers for single tapes with functions of the library only (no table, no program outside Lean). One tape per line; stages are printed as they are reached.
 Theorems behind the answers: `valid_iff_syntax`; `Count.walk_in` (Z by the calls); `Tool.wide_yes` (Z); `Count.inC_yes`, `Cls.back` (C at the end of the calls);
 `Count.inA_no` (outside `OrdA`), `Count.inC_no`; `Count.outFour_out`. -/
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.CrossRepo LogicUnity.CrossRepo.RoadCrossRoot LogicUnity.CrossRepo.RoadCrossRoot.Calc LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen
def parseRow (w : String) : List ℕ × ℕ := match w.splitOn "/" with
  | [a,b] => ((a.splitOn ",").map String.toNat!,b.toNat!)
  | _ => ([],0)
partial def follow (n s : ℕ) (P : Pat) : ℕ × Char × Pat :=
  if s ≥ n ∨ P.length > 1500 then (s,'b',P) else match Compose.childOf P with
    | some Q => follow n (s+1) Q
    | none => (s,if P = base then 'z' else 'l',P)
partial def main (_ : List String) : IO Unit := do
  let i ← IO.getStdin; let o ← IO.getStdout
  let say (s : String) := do o.putStrLn s; o.flush
  let rec go : IO Unit := do
    let l ← i.getLine
    if l.isEmpty then return
    let P := (l.trimAscii.toString.splitOn " ").map parseRow
    say s!"valid {OmegaLinedSeeds.patternSyntax P}"
    if Count.outFour P then say "outFour"
    let (s,c,E) := follow 40000 0 P
    say s!"chain {c} {s}"
    if c = 'z' then
      if Count.walk base s P then say "in Z"
    else
      let mut fin := false
      if c = 'l' then
        for k in [2,5,10,20,40,80] do
          if fin then break
          match askB Count.leafCS k E with
          | some true => fin := true; say (if ((Tool.wide k E).bind id).isSome then "in Z" else "in C")
          | some false => say s!"end-out {k}"; break
          | none => pure ()
      for k in [2,5,10,20,40,80,160,320,640,1280,2560,5120,10240,20480,40960] do
        if fin then break
        match askB Count.leafAS k P with
        | some false => fin := true; say s!"out A {k}"
        | some true => fin := true; say (if askB Count.leafCS k P = some true then "in C" else "in A")
        | none => pure ()
        if !fin then
          if askB Count.leafCS k P = some false then say s!"out C {k}"
      if !fin then say "open"
    say "."
    go
  go
