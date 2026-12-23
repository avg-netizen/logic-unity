import Lean
open Lean
/-! `Dup.lean graph.txt mods.txt root`: names in two project modules, at least one in the list, that the import does not merge (rule `subsumesInfo` of `Lean.Environment`:
only theorems of the same name, type, universe parameters). `root`: folder of the oleans. -/
def merge (a b : ConstantInfo) : Bool := a.name == b.name && a.type == b.type && a.levelParams == b.levelParams && match a,b with | .thmInfo x,.thmInfo y => x.all == y.all | _,_ => false
unsafe def main (args : List String) : IO Unit := do
  initSearchPath (← findSysroot)
  let tg : NameSet := (← IO.FS.lines args[1]!).foldl (fun s l => s.insert l.toName) {}
  let mut tab : Std.HashMap Name (Array (Name × ConstantInfo)) := {}
  let mut k := 0; let mut same := 0; let mut mods := 0
  for l in (← IO.FS.lines args[0]!) do
    let ms := (l.splitOn " | ")[0]!
    let f : System.FilePath := s!"{args[2]!}/{ms.replace "." "/"}.olean"
    unless ← f.pathExists do continue
    mods := mods+1
    let (d,_) ← readModuleData f
    for (n,c) in d.constNames.zip d.constants do
      for (m',c') in tab.getD n #[] do
        if tg.contains m' ∨ tg.contains ms.toName then
          if merge c c' then do same := same+1; IO.println s!"SAME {n} | {m'} | {ms}" else do k := k+1; IO.println s!"CLASH {n} | {m'} | {ms} | same type {c.type == c'.type}"
      tab := tab.insert n ((tab.getD n #[]).push (ms.toName,c))
  IO.println s!"{mods} project modules, {tab.size} names; {k} clashes, {same} harmless repetitions of a theorem"
