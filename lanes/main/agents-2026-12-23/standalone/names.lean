/- All names of mathlib and what it imports, one per line. Usage: OUT=<file> lean names.lean -/
import Mathlib
open Lean
run_cmd do
  let some out ← IO.getEnv "OUT" | throwError "OUT is not set"
  let mut s : Array String := #[]
  for (n, _) in (← getEnv).constants.map₁.toList do
    if !n.isInternal then s := s.push n.toString
  IO.FS.writeFile out (String.intercalate "\n" s.toList)
