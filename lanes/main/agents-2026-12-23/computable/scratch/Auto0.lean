import LogicUnity.CrossRepo.RoadCrossRootMainCompTree
open Lean Meta Elab Command LogicUnity.CrossRepo.RoadCrossRoot
namespace Auto
partial def deps (env : Environment) (c : Name) : StateM (NameSet × Array Name) Unit := do
  let (s,_) ← get
  if s.contains c then return
  modify fun (s,a) => (s.insert c,a)
  let some i := env.find? c | return
  let mod := (env.getModuleIdxFor? c).map fun i => env.header.moduleNames[i.toNat]!
  unless (mod.getD .anonymous).getRoot == `LogicUnity do return
  if i.isTheorem then return
  if let some v := i.value? then for d in v.getUsedConstants do deps env d
  modify fun (s,a) => (s,a.push c)

def fullArrow (t : Expr) : MetaM Bool := do return (← whnf t).isForall
/-- candidates for measures of an argument `s` of type `t` -/
def meas (t : Expr) (s : String) : MetaM (List String) := do
  let t ← whnfR t
  if t.isConstOf ``Nat then return [s]
  if t.isAppOf ``List then
    let c ← isDefEq t (mkConst ``LogicUnity.CrossRepo.PointerCover.Stack.Cnf)
    return [s!"{s}.length"] ++ (if c then [s!"tsz (show LogicUnity.CrossRepo.PointerCover.Stack.Cnf from {s})"] else [])
  match t.getAppFn with
  | .const n _ => if (← isInductive n) && n != ``Prod && n != ``Option then return [s!"tsz {s}"] else return []
  | _ => return []
def projs (p : String) (n : ℕ) : List String := (List.range n).map fun i => if n == 1 then p else if i+1 == n then p ++ String.join (List.replicate i ".2") else p ++ String.join (List.replicate i ".2") ++ ".1"
def tyS (e : Expr) : MetaM String := do
  let f ← withOptions (fun o => (o.set `pp.fullNames true).set `format.width (100000:ℕ)) (ppExpr e)
  return f.pretty 100000
set_option Elab.async false
/-- statement and list of proofs to try -/
partial def stmtGo (f : Name) (xs : Array Expr) (r : Expr) : MetaM (String × List String) := do
    let rw ← whnf r
    if rw.isForall then
      return ← forallBoundedTelescope rw (some 1) fun ys r => stmtGo f (xs ++ ys) r
    if rw.isSort then throwError "type"
    let mut bs := ""; let mut fo : Array (ℕ × String) := #[]; let mut hs := ""; let mut hh := ""
    let mut args : Array String := #[]; let mut hasF := false
    for x in xs do if (← fullArrow (← inferType x)) && !(← isProp (← inferType x)) then hasF := true
    let mut i := 0
    for x in xs do
      let d ← x.fvarId!.getDecl
      let t := d.type
      if (← whnf t).isSort then
        let n := s!"α{i}"
        bs := bs ++ s!"\{{n} : Type} [Primcodable {n}] "; args := args.push n
      else if d.binderInfo.isInstImplicit then throwError "instance argument"
      else if ← isProp t then throwError "proof argument"
      else if ← fullArrow t then
        let ty ← tyS t
        let n := s!"f{i}"
        let as ← forallTelescopeReducing t fun ys _ => ys.mapM fun y => do tyS (← inferType y)
        bs := bs ++ s!"\{{n} : ρ → {ty}} "
        hs := hs ++ s!"(h{i} : Computable fun p : ρ × {" × ".intercalate (as.toList.map fun a => s!"({a})")} => {n} p.1 {" ".intercalate (projs "p.2" as.size)}) "
        args := args.push s!"({n} p.1)"
      else
        fo := fo.push (args.size,← tyS t); args := args.push "?"
      i := i+1
    let _ := hh
    let base := if hasF then "p.2" else "p"
    let ps := projs base fo.size
    let mut ms : List String := []
    let mut j := 0
    for ((k,_),p) in fo.toList.zip ps do
      args := args.set! k p
      ms := ms ++ (← meas (← inferType xs[k]!) p)
      j := j+1
    if fo.isEmpty && !hasF then throwError "constant"
    let dom := " × ".intercalate ((if hasF then ["ρ"] else []) ++ fo.toList.map fun a => s!"({a.2})")
    let nm := "c_" ++ (toString (f.replacePrefix `LogicUnity.CrossRepo.RoadCrossRoot .anonymous |>.replacePrefix `LogicUnity.CrossRepo .anonymous |>.replacePrefix `LogicUnity .anonymous)).replace "." "_"
    let hd := if hasF then "{ρ : Type} [Primcodable ρ] " else ""
    let st := s!"@[rcomp] theorem {nm} {hd}{bs}{hs}: Computable fun p : {dom} => @{f} {" ".intercalate args.toList} := by "
    let isR ← isRecursiveDefinition f
    let prfs := if !isR then ["comp"] else
      (ms.map fun m => s!"comp_rec fun p => {m}") ++ (if ms.length ≥ 2 && ms.length ≤ 3 then (ms.flatMap fun m => ms.filterMap fun m' => if m == m' then none else some s!"comp_lex (fun p => {m}) (fun p => {m'})") ++ [s!"comp_rec fun p => {"+".intercalate ms}"] else [])
    return (st,prfs)
def stmt (f : Name) : MetaM (String × List String) := do stmtGo f #[] (← getConstInfo f).type

def tryAll (st : String) (ps : List String) : CommandElabM (Except String String) := do
  let mut errs : Array String := #[]
  for p in ps do
    let s ← get
    let src := st ++ p
    match Parser.runParserCategory s.env `command src with
    | .error e => return .error s!"PARSE {e} IN {src}"
    | .ok stx =>
      modify fun s => {s with messages := {}, snapshotTasks := #[]}
      try elabCommand stx catch e => logException e
      let ms := (← get).snapshotTasks.foldl (fun m t => t.get.getAll.foldl (fun m x => m ++ x.diagnostics.msgLog) m) (← get).messages
      let nm := (st.splitOn " ").getD 2 ""
      let clean ← (do
        let some (_,_) := ((← get).env.find? (.mkSimple nm)).map fun i => (i,()) | return false
        let ax ← collectAxioms (.mkSimple nm)
        return !ax.contains ``sorryAx && ax.all fun a => a == ``propext || a == ``Classical.choice || a == ``Quot.sound : CommandElabM Bool)
      if clean && !ms.hasErrors && !(ms.toList.any fun m => m.severity == .error) then
        modify fun s' => {s' with messages := s.messages, snapshotTasks := s.snapshotTasks}
        return .ok src
      let e := (← ms.toList.filterMapM fun m => do if m.severity == .error then return some (← m.data.toString) else return none)
      errs := errs.push s!"[{p}] {(" ## ".intercalate e).take 700}"
      set s
  return .error ("\n".intercalate errs.toList)
elab "#auto " ids:ident* : command => do
  let env ← getEnv
  let ds := ((ids.forM fun i => do deps env (← pure i.getId) : StateM _ Unit).run ({},#[])).2.2
  let mut bad : NameSet := {}
  for c in ds do
    let env ← getEnv
    if c.isInternal || (← liftTermElabM (isInstance c)) then continue
    let some (.defnInfo d) := env.find? c | continue
    if (Comp.Tac.ruleExt.getState env).1.contains c then continue
    if isMatcherCore env c || isAuxRecursor env c || isNoConfusion env c || (isSparseCasesOn env c) then continue
    if c.components.any fun n => [`brecOn,`elim,`ctorElim,`ctorIdx,`noConfusion,`recOn,`casesOn,`below].contains n then continue
    if (toString c).splitOn "instDecidable" |>.length |> (· > 1) then continue
    let used := d.value.getUsedConstants.filter bad.contains
    let r ← try pure (Except.ok (← liftTermElabM (stmt c))) catch e => pure (Except.error (← e.toMessageData.toString))
    match r with
    | .error e => if e != "type" && e != "constant" then IO.println s!"SKIP {c}: {e}"; bad := bad.insert c
    | .ok (st,ps) =>
      match ← tryAll st ps with
      | .ok s => IO.println s!"OK {s}"
      | .error e => bad := bad.insert c; IO.println s!"FAIL {c} (needs {used.toList}):\n  {st}\n{e}\n"
end Auto
open LogicUnity.CrossRepo.RoadCrossRoot.Comp
-- control: a false size must be refused
run_cmd do
  let r ← Auto.tryAll "@[rcomp] theorem c_ctl1 : Computable fun p : (LogicUnity.CrossRepo.RoadCrossRoot.Compose.Tm) => LogicUnity.CrossRepo.RoadCrossRoot.Compose.Tm.sz p := by " ["comp_rec fun p => nosuch p","comp_rec fun p => 0","comp"]
  IO.println (match r with | .ok s => "CONTROL BAD " ++ s | .error e => "CONTROL GOOD " ++ e.take 300)
#auto LogicUnity.CrossRepo.RoadCrossRoot.Compose.Tm.pTape
