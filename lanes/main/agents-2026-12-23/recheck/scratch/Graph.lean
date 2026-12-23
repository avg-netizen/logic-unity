import Lean
open Lean
/-! Import closure of a list of modules: one line `module | file | imports`. -/
unsafe def main (args : List String) : IO UInt32 := do
  initSearchPath (← findSysroot)
  let mut todo := (← IO.FS.lines args[0]!).toList.map String.toName
  let mut seen : NameSet := {}
  while !todo.isEmpty do
    let m := todo.head!; todo := todo.tail!
    if seen.contains m then continue
    seen := seen.insert m
    let f ← findOLean m
    unless ← f.pathExists do IO.println s!"{m} | MISSING {f} | "; continue
    let (d,r) ← readModuleData f
    let im := d.imports.map (·.module)
    IO.println s!"{m} | {f} | {" ".intercalate (im.toList.map toString)} | {d.constNames.size}"
    todo := im.toList ++ todo
    let _ := r
  return 0
