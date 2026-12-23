import Lean
open Lean
/-!
`AxAll.lean graph.txt target.txt out`: the axioms under every constant of the target modules, computed from the compiled files, all imports included (toolchain and Mathlib too).
All parts of an olean are read (exported, server, private), so the proofs of Mathlib are included. No axiom list by hand, no `#print axioms`.
Also: constants that are unsafe, partial or opaque; entries of `implemented_by`, `extern`, `csimp`; names declared in two modules.
-/
structure Inf where
  ax : Nat := 0
  op : Nat := 0
deriving Inhabited
structure St where
  axs : Array Name := #[]
  ops : Array Name := #[]
  tab : Std.HashMap Name (Array (Nat × Inf)) := {}
  imps : Array (Array Nat) := #[]
  clos : Std.HashMap Nat (Std.HashSet Nat) := {}
  loc : Std.HashMap Name Inf := {}
  open_ : NameSet := {}
  missing : Array (Name × Name) := #[]
abbrev M := StateRefT St IO
def idx (a : Array Name) (n : Name) : Nat × Array Name := match a.idxOf? n with | some i => (i,a) | none => (a.size,a.push n)
partial def closure (i : Nat) : M (Std.HashSet Nat) := do
  if let some s := (← get).clos[i]? then return s
  let mut s : Std.HashSet Nat := {}
  let mut todo := #[i]
  while todo.size > 0 do
    let j := todo.back!; todo := todo.pop
    if s.contains j then continue
    s := s.insert j; todo := todo ++ (← get).imps[j]!
  modify fun st => { st with clos := st.clos.insert i s }
  return s
def imported (i : Nat) (at_ n : Name) : M Inf := do
  match (← get).tab[n]? with
  | none => modify (fun s => { s with missing := s.missing.push (at_,n) }); return {}
  | some a =>
    if a.size = 1 then return a[0]!.2
    let c ← closure i
    match a.find? fun p => c.contains p.1 with
    | some p => return p.2
    | none => modify (fun s => { s with missing := s.missing.push (at_,n) }); return {}
partial def visit (i : Nat) (cs : Std.HashMap Name ConstantInfo) (n : Name) : M Inf := do
  let some ci := cs[n]? | imported i .anonymous n
  if let some r := (← get).loc[n]? then return r
  if (← get).open_.contains n then return {}
  modify fun s => { s with open_ := s.open_.insert n }
  let mut r : Inf := {}
  let mut us : NameSet := {}
  match ci with
  | .axiomInfo v =>
    let (k,a) := idx (← get).axs n; modify fun s => { s with axs := a }; r := { r with ax := 1 <<< k }; us := v.type.getUsedConstantsAsSet
  | .opaqueInfo v =>
    let (k,a) := idx (← get).ops n; modify fun s => { s with ops := a }; r := { r with op := 1 <<< k }; us := ci.getUsedConstantsAsSet; let _ := v
  | .ctorInfo v => us := us.insert v.induct
  | .recInfo v => us := (ci.getUsedConstantsAsSet.erase n); for m in v.all do us := us.insert m
  | .inductInfo v =>
    for m in v.all do
      if let some (.inductInfo w) := cs[m]? then
        us := us.append w.type.getUsedConstantsAsSet
        for c in w.ctors do if let some d := cs[c]? then us := us.append d.type.getUsedConstantsAsSet
    for m in v.all do
      us := us.erase m
      if let some (.inductInfo w) := cs[m]? then for c in w.ctors do us := us.erase c
  | _ => us := ci.getUsedConstantsAsSet
  for u in us do
    let q ← if cs.contains u then visit i cs u else imported i n u
    r := ⟨r.ax ||| q.ax,r.op ||| q.op⟩
  modify fun s => { s with loc := s.loc.insert n r }
  return r
def names (a : Array Name) (k : Nat) : List Name := (a.toList.zipIdx.filter fun p => k.testBit p.2).map (·.1)
unsafe def run (args : List String) : M Unit := do
  let ls := (← IO.FS.lines args[0]!).filterMap fun l => match l.splitOn " | " with | [m,f,i,_] => some (m.toName,f,((i.splitOn " ").filter (· ≠ "")).map String.toName) | _ => none
  let tg : NameSet := (← IO.FS.lines args[1]!).foldl (fun s l => s.insert l.toName) {}
  let info : Std.HashMap Name (String × List Name) := ls.foldl (fun h (m,f,i) => h.insert m (f,i)) {}
  -- order: imports first
  let mut ord : Array Name := #[]; let mut pos : Std.HashMap Name Nat := {}
  let mut stack : List (Name × Bool) := (ls.toList.map fun p => (p.1,false)); let mut seen : NameSet := {}
  while !stack.isEmpty do
    let (m,d) := stack.head!; stack := stack.tail!
    if d then pos := pos.insert m ord.size; ord := ord.push m; continue
    if seen.contains m then continue
    seen := seen.insert m
    stack := (info[m]!.2.map fun x => (x,false)) ++ (m,true)::stack
  let out ← IO.FS.Handle.mk args[2]! .write
  let mut hist : Std.HashMap (List Name) (Nat × Nat) := {}
  let mut nc := 0; let mut nt := 0; let mut nd := 0; let mut na := 0; let mut no := 0; let mut nu := 0; let mut np := 0
  let snap := (← IO.getEnv "SNAP").getD "/home/other/.cache/logic-unity-olean-mirror/agents/recheck-out/"
  for m in ord do
    let i := pos[m]!
    let s : System.FilePath := s!"{snap}{(toString m).replace "." "/"}.olean"
    let f : System.FilePath := if ← s.pathExists then s else info[m]!.1
    let mut fs := #[f]
    for l in [OLeanLevel.server,OLeanLevel.private] do let g := l.adjustFileName f; if ← g.pathExists then fs := fs.push g
    let ps ← readModuleDataParts fs
    let some (d,_) := ps.back? | throw (.userError "empty")
    let cs : Std.HashMap Name ConstantInfo := (d.constNames.zip d.constants).foldl (fun h (n,c) => h.insert n c) (Std.HashMap.emptyWithCapacity d.constNames.size)
    modify fun s => { s with imps := s.imps.push (info[m]!.2.toArray.map (pos[·]!)), loc := {}, open_ := {} }
    for n in d.constNames do discard <| visit i cs n
    let isT := tg.contains m
    for (n,c) in d.constNames.zip d.constants do
      let r := (← get).loc[n]!
      if let some a := (← get).tab[n]? then
        let ms := a.map fun p => ord[p.1]!
        out.putStrLn s!"TWICE {n} | {m} | {ms.toList} | {match c with | .thmInfo _ => "theorem" | _ => "other"}"
      modify fun s => { s with tab := s.tab.alter n fun o => some ((o.getD #[]).push (i,r)) }
      if isT then
        nc := nc+1
        if c.isUnsafe then nu := nu+1; out.putStrLn s!"UNSAFE {m} {n}"
        if c.isPartial then np := np+1; out.putStrLn s!"PARTIAL {m} {n}"
        match c with
        | .thmInfo _ => nt := nt+1
        | .defnInfo _ => nd := nd+1
        | .axiomInfo _ => na := na+1; out.putStrLn s!"AXIOM {m} {n}"
        | .opaqueInfo _ => no := no+1; out.putStrLn s!"OPAQUE {m} {n}"
        | _ => pure ()
        let l := names (← get).axs r.ax
        let l := l.toArray.qsort (·.toString < ·.toString) |>.toList
        let (x,y) := hist[l]?.getD (0,0)
        hist := hist.insert l (match c with | .thmInfo _ => (x+1,y) | _ => (x,y+1))
        if l.any fun a => a ≠ ``propext ∧ a ≠ ``Classical.choice ∧ a ≠ ``Quot.sound then out.putStrLn s!"BAD {m} {n} {l}"
        if r.op ≠ 0 then out.putStrLn s!"USES-OPAQUE {match c with | .thmInfo _ => "theorem" | _ => "other"} {m} {n} {names (← get).ops r.op}"
    for (e,xs) in d.entries do
      if xs.size > 0 ∧ (m.getRoot == `LogicUnity ∨ m.getRoot == `Ctl ∨ m.getRoot == `Alexander313 ∨ m.getRoot == `R1Calculator ∨ m.getRoot == `Proofs ∨ m.getRoot == `OriginalProblems) then
        let t := toString e
        if (t.splitOn "mplementedBy").length > 1 ∨ (t.splitOn "xtern").length > 1 ∨ (t.splitOn "simpExt").length > 1 then
          if (t.splitOn "CSimp").length > 1 ∨ (t.splitOn "mplementedBy").length > 1 ∨ (t.splitOn "externAttr").length > 1 then out.putStrLn s!"ENTRY {m} {e} {xs.size}"
  IO.println s!"{ord.size} modules read, {(← get).tab.size} names; targets: {nc} constants, {nt} theorems, {nd} definitions, {na} axioms, {no} opaque, {nu} unsafe, {np} partial"
  IO.println s!"unresolved references: {(← get).missing.size} {((← get).missing.toList.take 5)}"
  IO.println s!"all axioms met in any module: {(← get).axs}"
  for (l,x,y) in hist.toList do IO.println s!"{l}: {x} theorems, {y} others"
unsafe def main (args : List String) : IO Unit := do initSearchPath (← findSysroot); discard <| (run args).run {}
