import Lean
open Lean
/-! `Uses.lean graph.txt mods.txt out`: for each module of `mods.txt` the modules (Mathlib and the toolchain included) whose constants occur in it, and those that the
compiler recorded for tactics, notations and the like (`extraModUses`). One line `module | by constants | recorded`. -/
unsafe def main (args : List String) : IO UInt32 := do
  let ls := (← IO.FS.lines args[0]!).filterMap fun l => match l.splitOn " | " with | [m,f,_,_] => some (m.toName,f) | _ => none
  let tg : NameSet := (← IO.FS.lines args[1]!).foldl (fun s l => s.insert l.toName) {}
  let mut tab : Std.HashMap Name Nat := {}
  let mut dup : Std.HashMap Name (Array Nat) := {}
  let mut k := 0
  let mut ds : Array (Name × ModuleData) := #[]
  for (m,f) in ls do
    let d ← if tg.contains m then
        let mut fs := #[System.FilePath.mk f]
        for l in [OLeanLevel.server,OLeanLevel.private] do let g := l.adjustFileName f; if ← g.pathExists then fs := fs.push g
        let some (d,_) := (← readModuleDataParts fs).back? | throw (.userError "empty")
        ds := ds.push (m,d); pure d
      else pure (← readModuleData f).1
    for n in d.constNames do
      if let some j := tab[n]? then dup := dup.alter n fun o => some ((o.getD #[j]).push k) else tab := tab.insert n k
    k := k+1
  let nm := ls.map (·.1)
  let out ← IO.FS.Handle.mk args[2]! .write
  for (m,d) in ds do
    let mut s : NameSet := {}
    for c in d.constants do for u in c.getUsedConstantsAsSet do
      match dup[u]? with
      | some a => s := s.insert (Name.mkSimple ("?" ++ "/".intercalate (a.toList.map fun j => toString nm[j]!)))
      | none => if let some j := tab[u]? then s := s.insert nm[j]!
    let mut x : NameSet := {}
    for (n,a) in d.entries do if n.toString.endsWith "extraModUses" then for e in a do
      let e : ExtraModUse := unsafeCast e; x := x.insert e.module
    out.putStrLn s!"{m} | {" ".intercalate (s.toList.map (·.toString (escape := false)))} | {" ".intercalate (x.toList.map toString)}"
  IO.println s!"{ls.size} modules, {ds.size} targets"
  return 0
