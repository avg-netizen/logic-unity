import Lean
/-! Names declared by two modules of the CROSS-ROOT family, read from the compiled files one by one. -/
open Lean
def root : System.FilePath := "/home/other/storage/projects/palace2/projects/logic-unity/lean/.lake/build/lib/lean"
def file (n : Name) : System.FilePath := (n.components.foldl (fun p c => p / c.toString) root).withExtension "olean"
partial def go (todo : List Name) (seen : NameSet) (own : Std.HashMap Name Name) (out : Array String) : IO (NameSet × Array String) := do
  match todo with
  | [] => return (seen,out)
  | m :: rest =>
    if seen.contains m || !(`LogicUnity).isPrefixOf m then return ← go rest seen own out
    unless ← (file m).pathExists do IO.println s!"not compiled: {m}"; return ← go rest (seen.insert m) own out
    let (d,_) ← readModuleData (file m)
    let mut own := own
    let mut out := out
    for n in d.constNames do
      match own[n]? with
      | some k => out := out.push s!"{n} : {k} / {m}"
      | none => own := own.insert n m
    go (d.imports.toList.map (·.module) ++ rest) (seen.insert m) own out
def main (args : List String) : IO Unit := do
  let ms := args.map fun s => (`LogicUnity.CrossRepo).str ("RoadCrossRoot" ++ s)
  let (seen,out) ← go ms {} {} #[]
  for l in out do IO.println l
  IO.println s!"modules read: {seen.toList.length}, double names: {out.size}"
