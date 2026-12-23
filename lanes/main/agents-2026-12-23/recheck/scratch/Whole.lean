import Lean
open Lean
/-! `Whole.lean graph.txt skip.txt [from] `: all project modules at once. The environment is made from the modules outside the project only (toolchain, Mathlib, Batteries, …);
then every constant of the project modules goes through the kernel by `Lean.Environment.replay`, the function that `leanchecker` uses, in chunks in import order. -/
unsafe def main (args : List String) : IO Unit := do
  initSearchPath (← findSysroot)
  let skip : NameSet := (← IO.FS.lines args[1]!).foldl (fun s l => s.insert l.toName) {}
  let ls := (← IO.FS.lines args[0]!).filterMap fun l => match l.splitOn " | " with | [m,_,i,_] => some (m.toName,((i.splitOn " ").filter (· ≠ "")).map String.toName) | _ => none
  let info : Std.HashMap Name (List Name) := ls.foldl (fun h (m,i) => h.insert m i) {}
  let proj (m : Name) : Bool := [`LogicUnity,`Alexander313,`R1Calculator,`Proofs,`OriginalProblems].contains m.getRoot
  let mut ord : Array Name := #[]; let mut seen : NameSet := {}
  let mut stack : List (Name × Bool) := ls.toList.map fun p => (p.1,false)
  while !stack.isEmpty do
    let (m,d) := stack.head!; stack := stack.tail!
    if d then ord := ord.push m; continue
    if seen.contains m ∨ skip.contains m then continue
    seen := seen.insert m
    stack := (info[m]!.map fun x => (x,false)) ++ (m,true)::stack
  let ext := ord.filter (!proj ·); let prj := ord.filter proj
  IO.println s!"{ext.size} modules outside the project (trusted), {prj.size} project modules, {skip.size} left out"; (← IO.getStdout).flush
  let mut env ← importModules (ext.map fun m => {module := m}) {} (trustLevel := 0) (loadExts := false)
  let mut nm := 0; let mut nc := 0; let mut rep := 0
  let mut chunk : Std.HashMap Name ConstantInfo := {}
  for m in prj do
    let (d,_) ← readModuleData (← findOLean m)
    for (n,c) in d.constNames.zip d.constants do
      match env.constants.find? n <|> chunk[n]? with
      | some c' =>
        if c'.type == c.type && c'.levelParams == c.levelParams && (c matches .thmInfo _) && (c' matches .thmInfo _) then rep := rep+1
        else throw (.userError s!"clash at {n} in {m}")
      | none => chunk := chunk.insert n c
    nm := nm+1
    if chunk.size > 3000 ∨ nm = prj.size then
      env ← env.replay chunk
      nc := nc+chunk.size; chunk := {}
      IO.println s!"{nm} modules, {nc} constants, up to {m}"; (← IO.getStdout).flush
  IO.println s!"DONE {nm} modules, {nc} constants replayed, {rep} repeated theorems not checked twice"
