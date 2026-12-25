/- For each constant the wanted constants that occur in its value.
   Usage: lean --run uses.lean <list of olean files> <file with wanted names> <output> -/
import Lean
open Lean

def main (args : List String) : IO Unit := do
  let files := (← IO.FS.lines args[0]!)
  let want : Std.HashSet String := (← IO.FS.lines args[1]!).foldl (·.insert ·) {}
  let out ← IO.FS.Handle.mk args[2]! .write
  for f in files do
    let (d, _) ← readModuleData f
    -- names of this module are compared as strings, once per name
    let mut seen : NameMap Bool := {}
    for c in d.constants do
      let some v := c.value? (allowOpaque := true) | continue
      let mut l : List String := []
      for n in v.getUsedConstants do
        let b ← match seen.find? n with
          | some b => pure b
          | none => let b := want.contains n.toString; seen := seen.insert n b; pure b
        if b then l := n.toString :: l
      if !l.isEmpty then out.putStrLn s!"{c.name}\t{String.intercalate "," l}"
