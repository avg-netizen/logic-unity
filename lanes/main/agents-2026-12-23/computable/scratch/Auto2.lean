import LogicUnity.CrossRepo.RoadCrossRootMainCompHand
open Lean Meta Elab Command LogicUnity.CrossRepo.RoadCrossRoot
namespace Auto
partial def deps (env : Environment) (c : Name) : StateM (NameSet × Array Name) Unit := do
  let (s,_) ← get
  if s.contains c then return
  modify fun (s,a) => (s.insert c,a)
  let some i := env.find? c | return
  let mod := (env.getModuleIdxFor? c).map fun i => env.header.moduleNames[i.toNat]!
  unless (mod.getD .anonymous).getRoot == `LogicUnity || c.getRoot == `ONote || c.getRoot == `NONote do return
  if i.isTheorem then return
  let es := (Comp.Tac.eqExt.getState env).find? c |>.getD #[]
  if es.isEmpty then
    if let some v := i.value? then for d in v.getUsedConstants do deps env d
  else for t in es do
    if let some (.thmInfo t) := env.find? t then
      let mut ty := t.type
      while ty.isForall do ty := ty.bindingBody!
      for d in ty.appArg!.getUsedConstants do deps env d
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
def isTrial (t : Expr) : MetaM (Option Expr) := do
  let t ← whnf t
  if t.isAppOfArity ``LogicUnity.CrossRepo.RoadCrossRoot.Calc.Trial 1 then return some t.appArg! else return none
/-- the types of the arguments of a function argument, and whether the value is a trial -/
partial def argTys (t : Expr) : MetaM (Array String × Bool) := do
  let w ← whnf t
  if w.isForall then
   return ← forallBoundedTelescope w (some 1) fun ys r => do
    if ys.any fun y => r.containsFVar y.fvarId! then throwError "dependent function argument"
    let (a,b) ← argTys r
    return (#[← tyS (← inferType ys[0]!)] ++ a,b)
  if (← isTrial w).isSome then return (#[],true)
  return (#[],false)
/-- statement and list of proofs to try -/
partial def stmtGo (f : Name) (xs : Array Expr) (r : Expr) : MetaM (String × List String) := do
    let rw ← whnf r
    if rw.isForall then
      return ← forallBoundedTelescope rw (some 1) fun ys r => stmtGo f (xs ++ ys) r
    if rw.isSort || r.isAppOf ``LogicUnity.CrossRepo.PointerCover.Stack.Mixed.Parse.Placement then throwError "type"
    let resT := (← isTrial r).isSome
    let mut hasF := resT
    for x in xs do
      let t ← inferType x
      if !(← isProp t) && !(← whnf t).isSort then
        if (← fullArrow t) || (← isTrial t).isSome then hasF := true
    let nm := (toString (f.replacePrefix `LogicUnity.CrossRepo.RoadCrossRoot .anonymous |>.replacePrefix `LogicUnity.CrossRepo .anonymous |>.replacePrefix `LogicUnity .anonymous)).replace "." "_"
    let mut ts := ""; let mut bs := ""; let mut hs := ""; let mut args : Array String := #[]; let mut core : Array String := #[]
    let mut fo : Array (ℕ × String × Expr) := #[]; let mut i := 0
    for x in xs do
      let d ← x.fvarId!.getDecl
      let t := d.type
      if (← whnf t).isSort then
        let n := s!"α{i}"
        ts := ts ++ s!"\{{n} : Type} [Primcodable {n}] "; args := args.push n; core := core.push n
      else if d.binderInfo.isInstImplicit then throwError "instance argument"
      else if ← isProp t then throwError "proof argument"
      else if (← fullArrow t) || (← isTrial t).isSome then
        let (as,tr) ← argTys t
        let n := s!"f{i}"
        bs := bs ++ s!"\{{n} : γ → {← tyS t}} "
        let as := if tr then as.push "ℕ" else as
        let ps := projs "p.2" as.size
        let ap := if tr then s!"({n} p.1 {" ".intercalate ps.dropLast}).run {ps.getLast!}" else s!"{n} p.1 {" ".intercalate ps}"
        hs := hs ++ s!"(h{i} : RC F (fun p : γ × ({" × ".intercalate (as.toList.map fun a => s!"({a})")}) => I p.1) (fun p => R p.1) fun p => {ap}) "
        args := args.push s!"({n} c)"; core := core.push s!"({n} p.1)"
      else
        let n := s!"a{i}"; let ty ← tyS t
        if t.isAppOf ``LogicUnity.CrossRepo.PointerCover.Stack.Mixed.Parse.Placement then throwError "type"
        if hasF then
          bs := bs ++ s!"\{{n} : γ → {ty}} "; hs := hs ++ s!"(h{i} : RC F I R {n}) "
        fo := fo.push (args.size,ty,t); args := args.push s!"({n} c)"; core := core.push "?"
      i := i+1
    if resT then
      bs := bs ++ s!"\{n : γ → ℕ} "; hs := hs ++ s!"(hn : RC F I R n) "
      fo := fo.push (args.size,"ℕ",mkConst ``Nat); args := args.push "?"; core := core.push "?"
    if fo.isEmpty && !hasF then throwError "constant"
    let ps := projs (if hasF then "p.2" else "p") fo.size
    let mut ms : List String := []
    for ((k,_,t),p) in fo.toList.zip ps do
      core := core.set! k p
      ms := ms ++ (← meas t p)
    let call (as : Array String) (n : String) : String := if resT then s!"(@{f} {" ".intercalate as.toList.dropLast}).run {n}" else s!"@{f} {" ".intercalate as.toList}"
    let dom := " × ".intercalate (fo.toList.map fun a => s!"({a.2.1})")
    let isR ← isRecursiveDefinition f
    if !hasF then
      let st := s!"@[rcomp] theorem c_{nm} {ts}: Computable fun p : {dom} => {call core ""} := by "
      let prfs := if !isR then ["comp"] else
        (ms.map fun m => s!"comp_rec fun p => {m}") ++ (if ms.length ≥ 2 && ms.length ≤ 3 then (ms.flatMap fun m => ms.filterMap fun m' => if m == m' then none else some s!"comp_lex (fun p => {m}) (fun p => {m'})") ++ [s!"comp_rec fun p => {"+".intercalate ms}"] else [])
      return (st,prfs)
    let st := s!"@[rcomb] theorem r_{nm} {ts}{bs}{hs}: RC F I R fun c => {call args "(n c)"} := by "
    if !isR then return (st,["rel"])
    if fo.isEmpty then throwError "recursion without data"
    let pre := s!"\n  have k : RC F (fun p : γ × ({dom}) => I p.1) (fun p => R p.1) fun p => {call core ps.getLast!} := by "
    let hy := (fo.toList.map fun (k,_,_) => if resT && k+1 == args.size then "hn" else "h" ++ ((args[k]!.drop 2).dropRight 3))
    let rec tup : List String → String
      | [] => "" | [h] => h | h::t => s!"({h}.pair {tup t})"
    let post := s!"\n  exact k.sub (RC.id.pair {tup hy}) (fun _ h => h) fun _ _ _ h => h"
    let prfs := (ms.map fun m => s!"rel_rec fun p => {m}") ++ (if ms.length ≥ 2 && ms.length ≤ 3 then (ms.flatMap fun m => ms.filterMap fun m' => if m == m' then none else some s!"rel_lex (fun p => {m}) (fun p => {m'})") else [])
    return (st,prfs.map fun p => pre ++ p ++ post)
partial def renT (i : ℕ) : Expr → Expr
  | .forallE n d b bi => .forallE (if d.isSort then .mkSimple s!"α{i}" else n) d (renT (i+1) b) bi
  | e => e
def stmt (f : Name) : MetaM (String × List String) := do stmtGo f #[] (renT 0 (← getConstInfo f).type)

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
      let nm := (((st.splitOn "theorem ").getD 1 "").splitOn " ").getD 0 ""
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
def one (c : Name) (bad : NameSet) (used : Array Name) : CommandElabM NameSet := do
  let r ← try pure (Except.ok (← liftTermElabM (stmt c))) catch e => pure (Except.error (← e.toMessageData.toString))
  match r with
  | .error e =>
    if e != "type" && e != "constant" then IO.println s!"SKIP {c}: {e}"
    return bad.insert c
  | .ok (st,ps) =>
    match ← tryAll st ps with
    | .ok s => IO.println s!"OK {s}"; return bad
    | .error e => IO.println s!"FAIL {c} (needs {used.toList}):\n  {st}\n{e}\n"; return bad.insert c
elab "#one " ids:ident* : command => do for i in ids do discard <| one i.getId {} #[]
elab "#auto " ids:ident* : command => do
  let env ← getEnv
  let ds := ((ids.forM fun i => do deps env (← pure i.getId) : StateM _ Unit).run ({},#[])).2.2
  let mut bad : NameSet := {}
  for c in ds do
    let env ← getEnv
    if c.isInternal || (← liftTermElabM (isInstance c)) then continue
    let some (.defnInfo d) := env.find? c | continue
    let (r1,r2) := Comp.Tac.ruleExt.getState env
    if r1.contains c || r2.contains c || r2.contains (`run ++ c) || (Comp.Tac.eqExt.getState env).contains c || (Comp.Tac.eqExt.getState env).contains (`run ++ c) then continue
    if isMatcherCore env c || isAuxRecursor env c || isNoConfusion env c || (isSparseCasesOn env c) then continue
    if c.components.any fun n => [`brecOn,`elim,`ctorElim,`ctorIdx,`noConfusion,`recOn,`casesOn,`below].contains n then continue
    if (toString c).splitOn "instDecidable" |>.length |> (· > 1) then continue
    let used := d.value.getUsedConstants.filter bad.contains
    bad ← one c bad used
end Auto
variable {β γ τ : Type} [Primcodable β] [Primcodable γ] [Primcodable τ] {F : β → τ} {I : γ → Prop} {R : γ → β → Prop}
open LogicUnity.CrossRepo.RoadCrossRoot.Comp
#one List.findIdx.go List.takeWhile List.dropWhile
#auto LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.tabS LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.nameCl
