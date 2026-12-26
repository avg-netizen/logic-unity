/- For the constants of the given .olean files: module, declaration range, and the constants among them that occur in type, value or constructors.
   Files are read one by one, without a common environment.
   Usage: lean --run deps.lean <list of olean files> <output> -/
import Lean
open Lean

unsafe def ranges (d : ModuleData) : NameMap DeclarationRanges := Id.run do
  let mut m := {}
  for (n, es) in d.entries do
    if n == ``Lean.declRangeExt then
      for e in es do
        let p : Name × DeclarationRanges := unsafeCast e
        m := m.insert p.1 p.2
  return m

unsafe def main (args : List String) : IO Unit := do
  let files := (← IO.FS.lines args[0]!)
  let mut ds : Array ModuleData := #[]
  let mut id : Std.HashMap Name Nat := {}
  for f in files do
    let (d, _) ← readModuleData f
    ds := ds.push d
    for c in d.constants do id := if id.contains c.name then id else id.insert c.name id.size
  let out ← IO.FS.Handle.mk args[1]! .write
  let mut i := 0
  for d in ds do
    let rs := ranges d
    for c in d.constants do
      let (a, b) := match rs.find? c.name with
        | some r => (r.range.pos.line, r.range.endPos.line)
        | none => (0, 0)
      let u := c.getUsedConstantsAsSet.toList.filterMap (id[·]?)
      let k := if c matches .thmInfo _ then "thm" else if c matches .axiomInfo _ then "axiom" else "def"
      out.putStrLn s!"{id[c.name]!}\t{i}\t{k}\t{a}\t{b}\t{c.name}\t{String.intercalate " " (u.map toString)}"
    i := i + 1
