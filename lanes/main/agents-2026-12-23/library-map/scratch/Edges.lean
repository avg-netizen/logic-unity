import Lean
open Lean
/-! `Edges.lean graph.txt out`: which constant of the project names which, read from the compiled files. Lines of `out`:
`M module | imports | extensions with entries`, then for each constant of it `C number kind name` and `E number …` (constants of the project that occur in its type or value).
A name that is declared in several modules has several numbers; a reference is listed for all of them (`maplib.py` chooses one). -/
def kind : ConstantInfo → String
  | .thmInfo _ => "thm" | .defnInfo _ => "def" | .inductInfo _ => "ind" | .ctorInfo _ => "ctor" | .recInfo _ => "rec" | .opaqueInfo _ => "opaque" | .axiomInfo _ => "axiom" | .quotInfo _ => "quot"
unsafe def main (args : List String) : IO UInt32 := do
  let ls := (← IO.FS.lines args[0]!).filterMap fun l => match l.splitOn " | " with
    | [m,f,i,_] => if (f.splitOn "/toolchains/").length > 1 || (f.splitOn "/.lake/packages/").length > 1 then none else some (m.toName,f,((i.splitOn " ").filter (· ≠ "")).map String.toName)
    | _ => none
  let out ← IO.FS.Handle.mk args[1]! .write
  let mut tab : Std.HashMap Name (Array Nat) := {}
  let mut ds : Array (Name × List Name × ModuleData) := #[]
  let mut k := 0
  for (m,f,i) in ls do
    let mut fs := #[System.FilePath.mk f]
    for l in [OLeanLevel.server,OLeanLevel.private] do let g := l.adjustFileName f; if ← g.pathExists then fs := fs.push g
    let some (d,_) := (← readModuleDataParts fs).back? | throw (.userError "empty")
    ds := ds.push (m,i,d)
    for n in d.constNames do tab := tab.alter n fun o => some ((o.getD #[]).push k); k := k+1
  let mut j := 0
  for (m,i,d) in ds do
    let es := d.entries.filterMap fun (n,a) => if a.size > 0 then some s!"{n}:{a.size}" else none
    out.putStrLn s!"M {m} | {" ".intercalate (i.map toString)} | {" ".intercalate es.toList}"
    for (n,c) in d.constNames.zip d.constants do
      out.putStrLn s!"C {j} {kind c} {n}"
      let mut us := c.getUsedConstantsAsSet
      match c with
      | .inductInfo v => for x in v.ctors do us := us.insert x
      | .ctorInfo v => us := us.insert v.induct
      | .recInfo v => for x in v.all do us := us.insert x
      | _ => pure ()
      let mut e := ""
      for u in us do for x in tab.getD u #[] do if x ≠ j then e := e ++ s!" {x}"
      if e ≠ "" then out.putStrLn s!"E {j}{e}"
      j := j+1
  IO.println s!"{ds.size} modules, {k} constants"
  return 0
