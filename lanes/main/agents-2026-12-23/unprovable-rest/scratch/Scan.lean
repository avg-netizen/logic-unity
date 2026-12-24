import Lean
/-! Name clashes: which constants are declared in two modules of the union of the import closures of the modules listed in a file.
Usage: lean --run Scan.lean mods.txt out.txt [names.txt]. Follows the rule of `importModules`: two theorems with the same name, type and universe parameters are no clash. -/
open Lean
def subsumed (a b : ConstantInfo) : Bool :=
  match a, b with
  | .thmInfo x, .thmInfo y => x.name == y.name && x.type == y.type && x.levelParams == y.levelParams
  | .thmInfo x, .axiomInfo y => x.type == y.type && x.levelParams == y.levelParams
  | .axiomInfo x, .thmInfo y => x.type == y.type && x.levelParams == y.levelParams
  | .axiomInfo x, .axiomInfo y => x.type == y.type && x.levelParams == y.levelParams
  | _, _ => false
def show' (c : ConstantInfo) : String := match c with
  | .thmInfo _ => "thm" | .defnInfo _ => "def" | .axiomInfo _ => "ax" | .inductInfo _ => "ind" | .ctorInfo _ => "ctor" | .recInfo _ => "rec" | .opaqueInfo _ => "opq" | .quotInfo _ => "quot"
unsafe def main (args : List String) : IO Unit := do
  initSearchPath (← findSysroot)
  let own := ((← IO.FS.lines args[0]!).filter (· ≠ "")).map String.toName
  let ownS : NameSet := (← IO.FS.lines "own.txt").foldl (fun s l => if l == "" then s else s.insert l.toName) {}
  let out ← IO.FS.Handle.mk args[1]! .write
  let mut seen : NameSet := {}
  let mut todo := own
  let mut map : Std.HashMap Name (Name × ConstantInfo) := {}
  let mut n := 0; let mut cl := 0; let mut same := 0; let mut missing := 0
  while h : todo.size > 0 do
    let m := todo[todo.size - 1]
    todo := todo.pop
    if seen.contains m then continue
    seen := seen.insert m
    let f ← findOLean m
    unless ← f.pathExists do
      out.putStrLn s!"MISSING {m}"; missing := missing + 1; continue
    let (d, _) ← readModuleData f
    n := n + 1
    for i in d.imports do unless seen.contains i.module do todo := todo.push i.module
    for nm in d.constNames, c in d.constants do
      match map.get? nm with
      | none => map := map.insert nm (m, c)
      | some (m', c') =>
        if subsumed c c' || subsumed c' c then
          same := same + 1
          if ownS.contains m || ownS.contains m' then out.putStrLn s!"TWICE {nm} {m'} {m}"
        else
          cl := cl + 1
          out.putStrLn s!"CLASH {nm} {m'}{if ownS.contains m' then "+" else "-"} {m}{if ownS.contains m then "+" else "-"} {show' c'} {show' c}"
    if n % 1000 == 0 then IO.println s!"{n} modules, {cl} clashes"
  out.putStrLn s!"END modules {n} constants {map.size} clashes {cl} equal theorems twice {same} missing {missing}"
  if args.length > 2 then
    let h ← IO.FS.Handle.mk args[2]! .write
    for (nm, (m, _)) in map do unless nm.isInternal do h.putStrLn s!"{nm} {m}"
  IO.println s!"modules {n} constants {map.size} clashes {cl} equal theorems twice {same} missing {missing}"
