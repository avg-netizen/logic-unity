import Lean
/-! Names of the given compiled files that a module of the family also declares. First argument: short names separated by commas; then files. -/
open Lean
def root : System.FilePath := "/home/other/storage/projects/palace2/projects/logic-unity/lean/.lake/build/lib/lean/LogicUnity/CrossRepo"
def main (args : List String) : IO Unit := do
  let mut own : Std.HashMap Name String := {}
  for m in args.head!.splitOn "," do
    let f := root / s!"RoadCrossRoot{m}.olean"
    if ← f.pathExists then
      let (d,_) ← readModuleData f
      for n in d.constNames do own := own.insert n m
  for f in args.tail do
    let (d,_) ← readModuleData f
    for n in d.constNames do
      if let some k := own[n]? then IO.println s!"{n} : {k} / {f}"
      own := own.insert n f
