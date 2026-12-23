import Lake.Build.Trace
import Lean.Data.Json
open Lake Lean System
/-! For every module of a list: the hash of the committed source against the trace of the build, the hash of the olean against the trace. -/
def srcHash (j : Json) (f : String) : Option String := do
  for x in (j.getObjValD "inputs").getArr?.toOption.getD #[] do
    let a := x.getArr?.toOption.getD #[]
    if h : a.size = 2 then
      if let .ok s := a[0].getStr? then if s.endsWith f then return a[1].getStr?.toOption.getD "?"
  none
def main (args : List String) : IO UInt32 := do
  let [list,src,bld,ole] := args | return 2
  let mut n := 0; let mut bad := 0
  for m in (← IO.FS.lines list) do
    let p := m.replace "." "/"
    let j ← match Json.parse (← IO.FS.readFile s!"{bld}/{p}.trace") with | .ok j => pure j | .error e => throw (.userError e)
    let some h := srcHash j s!"lean/{p}.lean" | do IO.println s!"NOSRC {m}"; bad := bad+1
    unless ← System.FilePath.pathExists s!"{src}/{p}.lean" do IO.println s!"NOT IN GIT {m}"; bad := bad+1; continue
    let c ← computeTextFileHash s!"{src}/{p}.lean"
    let o ← computeBinFileHash s!"{ole}/{p}.olean"
    let out := ((((j.getObjValD "outputs").getObjValD "o").getArr?.toOption.getD #[])[0]?.bind (·.getStr?.toOption)).getD "?"
    n := n+1
    if c.hex != h then bad := bad+1; IO.println s!"SOURCE {m} committed {c.hex} built {h}"
    if o.hex ++ ".olean" != out then bad := bad+1; IO.println s!"OLEAN {m} file {o.hex} trace {out}"
  IO.println s!"{n} modules, {bad} differences"
  return 0
