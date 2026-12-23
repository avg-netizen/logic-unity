import LogicUnity.CrossRepo.RoadCrossRootMainCompHand
set_option synthInstance.maxSize 2000
set_option synthInstance.maxHeartbeats 400000
set_option maxRecDepth 4000
set_option maxHeartbeats 2000000
open Lean Meta Elab Command LogicUnity.CrossRepo.RoadCrossRoot
namespace Auto
partial def deps (env : Environment) (c : Name) : StateM (NameSet × Array Name) Unit := do
  let (s,_) ← get
  if s.contains c then return
  modify fun (s,a) => (s.insert c,a)
  let some i := env.find? c | return
  let (q1,q2) := Comp.Tac.ruleExt.getState env
  if q1.contains c || q2.contains c || q2.contains (`run ++ c) then return
  let mod := (env.getModuleIdxFor? c).map fun i => env.header.moduleNames[i.toNat]!
  unless mod.isNone || (mod.getD .anonymous).getRoot == `LogicUnity || c.getRoot == `ONote || c.getRoot == `NONote do return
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
/-- output, also to a file, so that it can be read while the program runs -/
def say (s : String) : IO Unit := do IO.println s; IO.FS.withFile "live.txt" .append fun h => h.putStrLn s
structure St where
  nm : String
  ts : String
  bsF : String
  hsF : String
  hF : String
  dom : String
  core : String
  ms : List String
  hasF : Bool
  head : String
  tup : String
  fn : String
  deriving Inhabited
/-- statement and list of proofs to try -/
partial def stmtGo (f : Name) (xs : Array Expr) (r : Expr) (mut_ : Bool := false) : MetaM (String × List String × Option St) := do
    let rw ← whnf r
    if rw.isForall then
      return ← forallBoundedTelescope rw (some 1) fun ys r => stmtGo f (xs ++ ys) r mut_
    if rw.isSort || r.isAppOf ``LogicUnity.CrossRepo.PointerCover.Stack.Mixed.Parse.Placement then throwError "type"
    let resT := (← isTrial r).isSome
    let mut hasF := resT || mut_
    let mut bsF := ""; let mut hsF := ""; let mut hF := ""; let mut realF := resT
    for x in xs do
      if !x.isFVar then continue
      let t ← inferType x
      if !(← isProp t) && !(← whnf t).isSort then
        if (← fullArrow t) || (← isTrial t).isSome then hasF := true; realF := true
    let nm := (toString (f.replacePrefix `LogicUnity.CrossRepo.RoadCrossRoot .anonymous |>.replacePrefix `LogicUnity.CrossRepo .anonymous |>.replacePrefix `LogicUnity .anonymous)).replace "." "_"
    let mut ts := ""; let mut bs := ""; let mut hs := ""; let mut args : Array String := #[]; let mut core : Array String := #[]
    let mut fo : Array (ℕ × String × Expr) := #[]; let mut i := 0
    for x in xs do
      if !x.isFVar then
        let e ← tyS x
        args := args.push s!"({e})"; core := core.push s!"({e})"; i := i+1
        continue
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
        let hh := s!"(h{i} : RC F (fun p : γ × ({" × ".intercalate (as.toList.map fun a => s!"({a})")}) => I p.1) (fun p => R p.1) fun p => {ap}) "
        hs := hs ++ hh; hsF := hsF ++ hh; bsF := bsF ++ s!"\{{n} : γ → {← tyS t}} "; hF := hF ++ s!" h{i}"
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
    let env ← getEnv
    let sp ← (Lean.Meta.getStructuralRecArgPos? f)
    for ((k,_,t),p) in fo.toList.zip ps do
      core := core.set! k p
      -- the argument of a structural recursion comes first
      if sp == some k then ms := (← meas t p).reverse ++ ms else ms := ms ++ (← meas t p)
    let call (as : Array String) (n : String) : String := if resT then s!"(@{f} {" ".intercalate as.toList.dropLast}).run {n}" else s!"@{f} {" ".intercalate as.toList}"
    let dom := " × ".intercalate (fo.toList.map fun a => s!"({a.2.1})")
    let isR ← isRecursiveDefinition f
    let hy0 := (fo.toList.map fun (k,_,_) => if resT && k+1 == args.size then "hn" else "h" ++ ((args[k]!.drop 2).dropRight 3))
    let rec tup : List String → String
      | [] => "" | [h] => h | h::t => s!"({h}.pair {tup t})"
    if mut_ then
      if fo.isEmpty then throwError "recursion without data"
      let mut core1 := core
      for ((k,_,_),p) in fo.toList.zip (projs "p" fo.size) do core1 := core1.set! k p
      let coreS := call core ps.getLast!
      let head := if realF then s!"@[rcomb] theorem r_{nm} {ts}{bs}{hs}: RC F I R fun c => {call args "(n c)"} := "
        else s!"@[rcomp] theorem c_{nm} {ts}: Computable fun p : {dom} => {call core1 ""} := "
      return ("",[],some {nm,ts,bsF,hsF,hF,dom,core := coreS,ms,hasF := realF,head,tup := tup hy0,fn := toString f})
    if !hasF then
      let st := s!"@[rcomp] theorem c_{nm} {ts}: Computable fun p : {dom} => {call core ""} := by "
      let prfs := if !isR then ["comp"] else
        (ms.map fun m => s!"comp_rec fun p => {m}") ++ (if ms.length ≥ 2 && ms.length ≤ 3 then (ms.flatMap fun m => ms.filterMap fun m' => if m == m' then none else some s!"comp_lex (fun p => {m}) (fun p => {m'})") ++ [s!"comp_rec fun p => {"+".intercalate ms}"] else [])
      return (st,prfs,none)
    let st := s!"@[rcomb] theorem r_{nm} {ts}{bs}{hs}: RC F I R fun c => {call args "(n c)"} := by "
    if !isR then return (st,["rel"],none)
    if fo.isEmpty then throwError "recursion without data"
    let pre := s!"\n  have k : RC F (fun p : γ × ({dom}) => I p.1) (fun p => R p.1) fun p => {call core ps.getLast!} := by "
    let hy := hy0
    let post := s!"\n  exact k.sub (RC.id.pair {tup hy}) (fun _ h => h) fun _ _ _ h => h"
    let prfs := (ms.map fun m => s!"rel_rec fun p => {m}") ++ (if ms.length ≥ 2 && ms.length ≤ 3 then (ms.flatMap fun m => ms.filterMap fun m' => if m == m' then none else some s!"rel_lex (fun p => {m}) (fun p => {m'})") else [])
    return (st,prfs.map fun p => pre ++ p ++ post,none)
partial def renT (i : ℕ) : Expr → Expr
  | .forallE n d b bi => .forallE (if d.isSort then .mkSimple s!"α{i}" else n) d (renT (i+1) b) bi
  | e => e
/-- functions on `Te ι` are treated for `ι = ℕ` -/
def startArgs (f : Name) : MetaM (Array Expr × Expr) := do
  let t := renT 0 (← getConstInfo f).type
  let .forallE _ d b _ := t | return (#[],t)
  unless d.isSort && (f.getPrefix == ``LogicUnity.CrossRepo.RoadCrossRoot.Compose.Te || f == ``LogicUnity.CrossRepo.RoadCrossRoot.Compose.Op.on) do return (#[],t)
  let t := b.instantiate1 (mkConst ``Nat)
  let .forallE _ d b bi := t | return (#[mkConst ``Nat],t)
  unless bi.isInstImplicit do return (#[mkConst ``Nat],t)
  let i ← synthInstance d
  return (#[mkConst ``Nat,i],b.instantiate1 i)
def stmt (f : Name) : MetaM (String × List String) := do
  let (as,t) ← startArgs f
  let (a,b,_) ← stmtGo f as t; return (a,b)
def stmtM (f : Name) : MetaM St := do
  let some a := (← stmtGo f (← startArgs f).1 (← startArgs f).2 true).2.2 | throwError "mutual"
  return a

def tryAll (st : String) (ps0 : List String) : CommandElabM (Except String String) := do
  let ps := ps0.take 5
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
    if e != "type" && e != "constant" then say s!"SKIP {c}: {e}"
    return bad.insert c
  | .ok (st,ps) =>
    match ← tryAll st ps with
    | .ok s => say s!"OK {s}"; return bad
    | .error e => say s!"FAIL {c} (needs {used.toList}):\n  {st}\n{e}\n"; return bad.insert c
/-- all functions of a mutual recursion -/
def many (cs : List Name) (bad : NameSet) (used : Array Name) : CommandElabM NameSet := do
  let r ← try pure (Except.ok (← liftTermElabM (cs.mapM fun c => (stmtM c : MetaM St)))) catch e => pure (Except.error (← e.toMessageData.toString))
  match r with
  | .error e => say s!"SKIP {cs}: {e}"; return cs.foldl (·.insert ·) bad
  | .ok ss =>
    let a := ss.head!
    let R (s : St) := s!"(RC F (fun p : γ × ({s.dom}) => I p.1) (fun p => R p.1) fun p => {s.core})"
    let st := s!"theorem m_{a.nm} {a.ts}{a.bsF}{a.hsF}: {" ∧ ".intercalate (ss.map R)} := "
    let combos := ss.foldr (fun s acc => ((s.ms.filter (!·.endsWith ".length") ++ s.ms.filter (·.endsWith ".length")).flatMap fun m => acc.map fun l => m::l)) [[]]
    let ps := (combos.take 5).map fun l => s!"fix_{if ss.length == 2 then "two" else "three"} {" ".intercalate (l.map fun m => s!"(fun p => {m})")} {" ".intercalate (l.map fun _ => "(by rel_mut)")}"
    match ← tryAll st ps with
    | .error e => say s!"FAIL {cs.head!} (needs {used.toList}):\n  {st}\n{e}\n"; return cs.foldl (·.insert ·) bad
    | .ok s0 =>
      say s!"OK {s0}"
      let mut bad := bad; let mut i := 0
      for (c,s) in cs.zip ss do
        let sel := if ss.length == 2 then #["1","2"][i]! else #["1","2.1","2.2"][i]!
        i := i+1
        let p := if s.hasF then s!"(m_{a.nm}{s.hF}).{sel}.sub (RC.id.pair {s.tup}) (fun _ h => h) fun _ _ _ h => h"
          else s!"RC.plain ((m_{a.nm} (F:=fun _ : Unit => ()) (I:=fun _ : Unit => True) (R:=fun _ _ => True)).{sel}.sub ((RC.const ()).pair RC.id) (fun _ _ => trivial) fun _ _ _ _ => trivial)"
        match ← tryAll s.head [p] with
        | .ok s => say s!"OK {s}"
        | .error e => say s!"FAIL {c} (needs []):\n  {s.head}\n{e}\n"; bad := bad.insert c
      return bad
elab "#one " ids:ident* : command => do for i in ids do discard <| one i.getId {} #[]
elab "#auto " ids:ident* : command => do
  let env ← getEnv
  let ds := ((ids.forM fun i => do deps env (← pure i.getId) : StateM _ Unit).run ({},#[])).2.2
  let mut bad : NameSet := {}
  for c in ds do
    let env ← getEnv
    if [``LogicUnity.CrossRepo.RoadCrossRoot.Calc.Trial.run,``ONote.repr,``NONote.repr,``NONote.mk,``NONote.oadd,``LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.asmI].contains c then continue
    if c.isInternal || (← liftTermElabM (isInstance c)) then continue
    let some (.defnInfo d) := env.find? c | continue
    let (r1,r2) := Comp.Tac.ruleExt.getState env
    if r1.contains c || r2.contains c || r2.contains (`run ++ c) || (Comp.Tac.eqExt.getState env).contains c || (Comp.Tac.eqExt.getState env).contains (`run ++ c) then continue
    if isMatcherCore env c || isAuxRecursor env c || isNoConfusion env c || (isSparseCasesOn env c) then continue
    if c.components.any fun n => [`brecOn,`brecOn_1,`elim,`ctorElim,`ctorIdx,`noConfusion,`recOn,`casesOn,`below].contains n then continue
    if (toString c).splitOn "instDecidable" |>.length |> (· > 1) then continue
    if bad.contains c then continue
    let used := d.value.getUsedConstants.filter bad.contains
    IO.FS.withFile "prog.txt" .append fun h => h.putStrLn s!"{c}"
    let t0 ← IO.monoMsNow
    let all := d.all.filter fun n => match env.find? n with | some (.defnInfo _) => !(isAuxRecursor env n) | _ => false
    if all.length == 2 || all.length == 3 then
      bad ← many all bad used
    else bad ← one c bad used
    let t1 ← IO.monoMsNow
    if t1-t0 > 3000 then say s!"TIME {c} {t1-t0}"
end Auto
variable {β γ τ : Type} [Primcodable β] [Primcodable γ] [Primcodable τ] {F : β → τ} {I : γ → Prop} {R : γ → β → Prop}
open LogicUnity.CrossRepo.RoadCrossRoot.Comp LogicUnity.TrackA.Raw LogicUnity.CrossRepo
#one List.findIdx.go List.takeWhile List.dropWhile
#auto LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.tabS LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.highS LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.Wd.dS LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.stp LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.innRows LogicUnity.CrossRepo.RoadCrossRoot.Calc.Src.im4 LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.opRows LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.nestS LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.capStep LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.innStep LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.ptrStep LogicUnity.CrossRepo.RoadCrossRoot.Calc.two LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.rowsTo LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.Wd.wide LogicUnity.CrossRepo.BOPath.Above.Product.placed
#eval Auto.say "BLOCK b4"
/-! ### Trees, insertions and words: the tapes of the recursive class -/
/-- The piece `m` of a word along the right side. -/
def pk : Calc.Gen.Wd → ℕ → Option Calc.Gen.Wd
  | .cat a _,0 => some a
  | .cat _ b,m+1 => pk b m
  | _,_ => none
/-- What stands after the piece `m`. -/
def tk : Calc.Gen.Wd → ℕ → Option Calc.Gen.Wd
  | .cat _ b,0 => some b
  | .cat _ b,m+1 => tk b m
  | _,_ => none
@[rceq] theorem parts_eq (w : Calc.Gen.Wd) (m j : ℕ) : w.parts m j = (pk w m).elim [] fun a => a.den j := by
  fun_induction pk w m with
  | case1 => rw [Calc.Gen.Wd.parts]; rfl
  | case2 _ _ _ ih => rw [Calc.Gen.Wd.parts,ih]
  | case3 w m h k => rw [Calc.Gen.Wd.parts] <;> first | assumption | rfl
@[rceq] theorem tl_eq (w : Calc.Gen.Wd) (m j : ℕ) : w.tl m j = (tk w m).elim [] fun a => a.den j := by
  fun_induction tk w m with
  | case1 => rw [Calc.Gen.Wd.tl]; rfl
  | case2 _ _ _ ih => rw [Calc.Gen.Wd.tl,ih]
  | case3 w m h k => rw [Calc.Gen.Wd.tl] <;> first | assumption | rfl
theorem pk_sz (w : Calc.Gen.Wd) (m : ℕ) : ∀ {a}, pk w m = some a → tsz a < tsz w := by
  fun_induction pk w m with
  | case1 => intro a h; cases h; simp <;> omega
  | case2 _ _ _ ih => intro a h; have := ih h; simp; omega
  | case3 => intro a h; cases h
theorem tk_sz (w : Calc.Gen.Wd) (m : ℕ) : ∀ {a}, tk w m = some a → tsz a < tsz w := by
  fun_induction tk w m with
  | case1 => intro a h; cases h; simp <;> omega
  | case2 _ _ _ ih => intro a h; have := ih h; simp; omega
  | case3 => intro a h; cases h
@[rcomp] theorem c_pk : Computable fun p : Calc.Gen.Wd × ℕ => pk p.1 p.2 := by comp_rec fun p => p.2
@[rcomp] theorem c_tk : Computable fun p : Calc.Gen.Wd × ℕ => tk p.1 p.2 := by comp_rec fun p => p.2
@[rceq] theorem step_eq (s : Calc.Gen.Sp) (j : ℕ) : s.step j = Calc.Gen.Sp.casesOn (motive_2:=fun _ => Pat) s (BOPath.Above.Product.epsStep j) fun i p q => Calc.Gen.stp i p.rows q.rows j := by
  cases s <;> rw [Calc.Gen.Sp.step]
macro_rules | `(tactic| rc_more $hc) => `(tactic| (have hm := pk_sz _ _ ($hc).2; simp_all <;> omega))
macro_rules | `(tactic| rc_more $hc) => `(tactic| (have hm := tk_sz _ _ ($hc).2; simp_all <;> omega))
theorem den_three : (Computable fun p : Calc.Gen.Tr => p.rows) ∧ (Computable fun p : Calc.Gen.Wd × ℕ => p.1.den p.2) ∧
    Computable fun p : Calc.Gen.Wd × List Calc.Gen.Dir × ℕ => p.1.mkpos p.2.1 p.2.2 := by
  have h := fix_three (F:=fun _ : Unit => ()) (I1:=fun _ => True) (I2:=fun _ => True) (I3:=fun _ => True) (R1:=fun _ _ => True) (R2:=fun _ _ => True) (R3:=fun _ _ => True)
    (f:=fun p : Calc.Gen.Tr => p.rows) (g:=fun p : Calc.Gen.Wd × ℕ => p.1.den p.2) (k:=fun p : Calc.Gen.Wd × List Calc.Gen.Dir × ℕ => p.1.mkpos p.2.1 p.2.2)
    (fun p => tsz p) (fun p => tsz p.1) (fun p => tsz p.1) (by rel_mut) (by rel_mut) (by rel_mut)
  exact ⟨RC.plain h.1,RC.plain h.2.1,RC.plain h.2.2⟩
@[rcomp] theorem c_Tr_rows : Computable fun p : Calc.Gen.Tr => p.rows := den_three.1
@[rcomp] theorem c_Wd_den : Computable fun p : Calc.Gen.Wd × ℕ => p.1.den p.2 := den_three.2.1
@[rcomp] theorem c_Wd_mkpos : Computable fun p : Calc.Gen.Wd × List Calc.Gen.Dir × ℕ => p.1.mkpos p.2.1 p.2.2 := den_three.2.2
#auto LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.leafG LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.asExpr LogicUnity.CrossRepo.RoadCrossRoot.Calc.Src.lv4 LogicUnity.CrossRepo.RoadCrossRoot.Calc.Src.term LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.Desc.add LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.finS LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.absorbS LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.smallG LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.rpN LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.towN LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.Wd.wide LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.Wd.dS LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.Wd.shut LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.Wd.has LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.cmpG LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.sameS LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.pureD
#eval Auto.say "BLOCK b7"
/-! ### The sums of the words: the reader of the recursive class -/
/-- The last insertion of a word. -/
def lstS : Calc.Gen.Wd → Option Calc.Gen.Sp
  | .one s => some s
  | .put s _ => some s
  | .sm s _ _ => some s
  | .cat _ b => lstS b
  | .cap s _ => some s
  | .inn s _ => some s
  | .ptr s _ _ => some s
  | .ovr s _ _ _ => some s
  | .nst s _ _ _ => some s
  | .hi s _ _ => some s
  | .mk s _ _ _ => some s
@[rceq] theorem fin_eq (w : Calc.Gen.Wd) (k : Calc.Gen.SKey) : w.fin k = ((lstS w).bind fun s => s.key.map (Calc.Gen.sameS k)).getD false := by
  fun_induction lstS w with
  | case4 a b ih => rw [Calc.Gen.Wd.fin,ih]
  | _ => rw [Calc.Gen.Wd.fin]; rfl
theorem lstS_sz (w : Calc.Gen.Wd) : ∀ {s}, lstS w = some s → tsz s < tsz w := by
  fun_induction lstS w with
  | case4 a b ih => intro s h; have := ih h; simp; omega
  | _ => intro s h; cases h; simp <;> omega
@[rcomp] theorem c_lstS : Computable fun w : Calc.Gen.Wd => lstS w := by comp_rec fun w => tsz w
macro_rules | `(tactic| rc_more $hc) => `(tactic| (have hm := lstS_sz _ ($hc).2; simp_all <;> omega))
theorem desc_three : (Computable fun p : Calc.Gen.Tr => p.desc) ∧ (Computable fun p : Calc.Gen.Sp => p.key) ∧
    Computable fun p : Calc.Gen.Wd × Calc.Gen.Desc × Calc.Gen.SKey => p.1.inc p.2.1 p.2.2 := by
  have h := fix_three (F:=fun _ : Unit => ()) (I1:=fun _ => True) (I2:=fun _ => True) (I3:=fun _ => True) (R1:=fun _ _ => True) (R2:=fun _ _ => True) (R3:=fun _ _ => True)
    (f:=fun p : Calc.Gen.Tr => p.desc) (g:=fun p : Calc.Gen.Sp => p.key) (k:=fun p : Calc.Gen.Wd × Calc.Gen.Desc × Calc.Gen.SKey => p.1.inc p.2.1 p.2.2)
    (fun p => tsz p) (fun p => tsz p) (fun p => tsz p.1) (by rel_mut) (by rel_mut) (by rel_mut)
  exact ⟨RC.plain h.1,RC.plain h.2.1,RC.plain h.2.2⟩
@[rcomp] theorem c_Tr_desc : Computable fun p : Calc.Gen.Tr => p.desc := desc_three.1
@[rcomp] theorem c_Sp_key : Computable fun p : Calc.Gen.Sp => p.key := desc_three.2.1
@[rcomp] theorem c_Wd_inc : Computable fun p : Calc.Gen.Wd × Calc.Gen.Desc × Calc.Gen.SKey => p.1.inc p.2.1 p.2.2 := desc_three.2.2
#auto LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.treeC LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.clauseK LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.cutNm LogicUnity.CrossRepo.RoadCrossRoot.Walk.nameOfCut LogicUnity.CrossRepo.RoadCrossRoot.Walk.lessB LogicUnity.CrossRepo.RoadCrossRoot.Compose.lst LogicUnity.CrossRepo.RoadCrossRoot.Compose.trm
#eval Auto.say "BLOCK b5"
/-! ### Terms over `Fin n` as terms over `ℕ` -/
namespace TeUp
open Compose Compose.Te
variable {n : ℕ} {π : ℕ → Pat}
theorem up_z {t : Te (Fin n)} : up t = .z ↔ t = .z := by cases t <;> simp [up]
theorem up_inj : ∀ {s t : Te (Fin n)}, up s = up t → s = t
  | .z,.z,_ => rfl
  | .pw a b,.pw c d,h => by rw [up,up] at h; injection h with h k; rw [up_inj h,up_inj k]
  | .ep a b,.ep c d,h => by rw [up,up] at h; injection h with h k; rw [Fin.ext h,up_inj k]
  | .z,.pw _ _,h => by cases h
  | .z,.ep _ _,h => by cases h
  | .pw _ _,.z,h => by cases h
  | .ep _ _,.z,h => by cases h
  | .pw _ _,.ep _ _,h => by cases h
  | .ep _ _,.pw _ _,h => by cases h
theorem up_cons (e r : Te (Fin n)) : up (cons e r) = cons (up e) (up r) := by
  unfold cons
  split
  · rfl
  · rename_i h
    split
    · rename_i f g r' q
      cases e with
      | ep a b => rw [up] at q; injection q with q q'; exact absurd (by rw [up_z.mp q']) (h a)
      | _ => cases q
    · rfl
theorem up_split (t : Te (Fin n)) : split (up t) = (split t).map fun p => (up p.1,up p.2) := by cases t <;> rfl
theorem up_vs : ∀ (t : Te (Fin n)) f, vsEps (up t) f.1 = vsEps t f
  | .z,_ => rfl
  | .pw e _,f => by rw [up,vsEps,vsEps,up_vs e f]
  | .ep g r,f => by rw [up,vsEps,vsEps]; simp only [Fin.lt_def,up_z]
theorem up_cmp : ∀ s t : Te (Fin n), cmp (up s) (up t) = cmp s t
  | .z,.z => rfl
  | .z,.pw _ _ => rfl
  | .z,.ep _ _ => rfl
  | .pw _ _,.z => rfl
  | .ep _ _,.z => rfl
  | .pw a b,.pw c d => by rw [up,up,Te.cmp,Te.cmp,up_cmp a c,up_cmp b d]
  | .pw a b,.ep c d => by rw [up,up,Te.cmp,Te.cmp,up_vs]
  | .ep a b,.pw c d => by rw [up,up,Te.cmp,Te.cmp,up_vs]
  | .ep a b,.ep c d => by rw [up,up,Te.cmp,Te.cmp,up_cmp b d]; simp only [Fin.lt_def]
theorem up_place (e s : Te (Fin n)) : up (place e s) = place (up e) (up s) := by
  unfold place
  rw [up_split]
  cases h : split s with
  | none => exact up_cons _ _
  | some p => simp only [Option.map_some,up_cmp]; split; · rfl
              exact up_cons _ _
theorem up_add : ∀ a b : Te (Fin n), up (add a b) = add (up a) (up b)
  | .z,_ => rfl
  | .pw e r,b => by rw [add,up_place,up_add r b,up,add]
  | .ep f r,b => by rw [add,up_place,up_add r b]; rfl
theorem up_pow (e : Te (Fin n)) : up (pow e) = pow (up e) := up_cons _ _
theorem up_sub : ∀ a d : Te (Fin n), up (sub a d) = sub (up a) (up d)
  | .z,_ => rfl
  | .pw e r,d => by
    rw [Te.sub,up,Te.sub,up_split]
    cases h : split d with
    | none => rfl
    | some p => simp only [Option.map_some,up_cmp]; split; · exact up_sub _ _
                rfl
  | .ep f r,d => by
    rw [Te.sub,up,Te.sub,up_split]
    cases h : split d with
    | none => rfl
    | some p =>
      simp only [Option.map_some,show (Te.ep f.1 Te.z : Te ℕ) = up (.ep f .z) from rfl,up_cmp]; split; · exact up_sub _ _
      rfl
theorem up_lead (t : Te (Fin n)) : up (lead t) = lead (up t) := by
  unfold lead; rw [up_split]; cases split t <;> rfl
theorem up_mulPow (a b : Te (Fin n)) : up (mulPow a b) = mulPow (up a) (up b) := by
  unfold mulPow; simp only [up_z]; split; · rfl
  rw [up_pow,up_add,up_lead]
theorem up_top : ∀ t : Te (Fin n), top (up t) = (top t).map Fin.val
  | .z => rfl
  | .pw e _ => up_top e
  | .ep _ _ => rfl
theorem up_sz : ∀ t : Te (Fin n), sz (up t) = sz t
  | .z => rfl
  | .pw e r => by rw [up,sz,sz,up_sz e,up_sz r]
  | .ep _ r => by rw [up,sz,sz,up_sz r]
theorem up_eT (g : Option (Fin n)) : ∀ k, up (eT g k) = eT (g.map Fin.val) k
  | 0 => by cases g <;> rfl
  | k+1 => by rw [eT,up_add,up_pow,up_eT g k,eT]
theorem up_find (g : Option (Fin n)) (e : Te (Fin n)) : ∀ k m, findN (g.map Fin.val) (up e) k m = findN g e k m
  | 0,_ => rfl
  | k+1,m => by rw [findN,findN,← up_eT,up_cmp,up_find g e k]
theorem up_bot (g : Option (Fin n)) : bot π (g.map Fin.val) = bot (fun m => π m.1) g := by cases g <;> rfl
theorem up_tow (g : Option (Fin n)) : ∀ k, tow π (g.map Fin.val) k = tow (fun m : Fin n => π m.1) g k
  | 0 => up_bot g
  | k+1 => by rw [tow,tow,up_tow g k]
theorem up_pT : ∀ k (t : Te (Fin n)), pT π k (up t) = pT (fun m : Fin n => π m.1) k t
  | 0,_ => rfl
  | k+1,.z => rfl
  | k+1,.ep f r => by rw [up,pT,pT,up_pT k r]; rfl
  | k+1,.pw e r => by
    rw [up,pT,pT]
    simp only [up_top,up_sz,up_find,up_tow,← up_eT,← up_sub,up_pT k]
theorem up_pTape (t : Te (Fin n)) : pTape π (up t) = pTape (fun m : Fin n => π m.1) t := by rw [pTape,pTape,up_sz,up_pT]
theorem up_digs : ∀ t : Te (Fin n), digs π (up t) = digs (fun m : Fin n => π m.1) t
  | .z => rfl
  | .pw e r => by rw [up,digs,digs,up_pTape,up_digs r]
  | .ep f r => by rw [up,digs,digs,up_digs r,← up_pTape]; rfl
theorem up_name (T : ℕ → Pat) (f : ℕ) (t : Te (Fin n)) : nameT T (fun m : Fin n => π m.1) f t = nameT T π f (up t) := by rw [nameT,nameT,up_digs]
theorem up_mulGo (t : Te (Fin n)) : ∀ s, up (mulGo t s) = mulGo (up t) (up s)
  | .z => rfl
  | .pw e r => by rw [mulGo,up_add,up_mulPow,up_mulGo t r,up,mulGo]
  | .ep f r => by rw [mulGo,up_add,up_mulPow,up_mulGo t r]; rfl
theorem up_mulT (t s : Te (Fin n)) : up (mulT t s) = mulT (up t) (up s) := by
  unfold mulT; simp only [up_z]; split; · rfl
  exact up_mulGo t s
theorem up_one : up (one : Te (Fin n)) = one := up_pow _
theorem up_powStep (t e : Te (Fin n)) : up (powStep t e) = powStep (up t) (up e) := by
  unfold powStep; simp only [← up_lead,up_z]
  split; · rfl
  split
  · rw [up_pow,up_pow,up_sub,up_one]
  · rw [up_pow,up_mulPow]
theorem up_powGo (t : Te (Fin n)) : ∀ s, up (powGo t s) = powGo (up t) (up s)
  | .z => up_one
  | .pw e r => by rw [powGo,up_mulT,up_powStep,up_powGo t r,up,powGo]
  | .ep f r => by rw [powGo,up_mulT,up_powStep,up_powGo t r]; rfl
theorem up_opow (t s : Te (Fin n)) : up (opowT t s) = opowT (up t) (up s) := by
  have o : up t = one ↔ t = one := ⟨fun h => up_inj (h.trans up_one.symm),fun h => by rw [h,up_one]⟩
  unfold opowT; simp only [up_z,o]
  split; · exact up_one
  split; · rfl
  split; · exact up_one
  exact up_powGo t s
theorem up_on (o : Op) (s t : Te (Fin n)) : up (o.on s t) = o.on (up s) (up t) := by
  cases o
  exacts [up_pow s,up_mulT s t,up_opow s t]
end TeUp
/-- `Te.norm` with values over `ℕ`. -/
def normN (n : ℕ) : Compose.Te ℕ → Compose.Te ℕ
  | .z => .z
  | .pw e r => Compose.Te.place (normN n e) (normN n r)
  | .ep k r => if k < n then Compose.Te.place (.ep k .z) (normN n r) else normN n r
theorem normN_eq (n : ℕ) : ∀ t, Compose.Te.up (Compose.Te.norm n t) = normN n t
  | .z => rfl
  | .pw e r => by rw [Compose.Te.norm,TeUp.up_place,normN_eq n e,normN_eq n r,normN]
  | .ep k r => by
    rw [Compose.Te.norm,normN]
    split
    · rw [TeUp.up_place,normN_eq n r]; rfl
    · exact normN_eq n r
/-- `tryAt` with terms over `ℕ`. -/
@[rceq] theorem tryAt_eq (T A : ℕ → Pat) (o : Compose.Op) (f : ℕ) (i j : Walk.CutAddr) (c : Compose.Cand) : Compose.tryAt T A o f i j c =
    if Compose.Rising T A f c.1 then
      (Compose.Te.nameT T (fun m => A (c.1.getD m 0)) f (normN c.1.length c.2.1)).bind fun a =>
        (Compose.Te.nameT T (fun m => A (c.1.getD m 0)) f (normN c.1.length c.2.2)).bind fun b =>
          if Walk.cmpE T a i = .eq ∧ Walk.cmpE T b j = .eq then
            Compose.Te.nameT T (fun m => A (c.1.getD m 0)) f (o.on (normN c.1.length c.2.1) (normN c.1.length c.2.2)) else none
    else none := by
  have e : Compose.atomsAt A c.1 = fun m : Fin c.1.length => A (c.1.getD m.1 0) := by
    funext m; rw [Compose.atomsAt,List.getD_eq_getElem _ _ m.2]; rfl
  unfold Compose.tryAt
  simp only [e,TeUp.up_name (π:=fun m => A (c.1.getD m 0)),TeUp.up_on,normN_eq]
#eval Auto.say "BLOCK b6"
/-! ### The canonical name: a search without a budget that always ends -/
/-- A total search is computable. -/
theorem search_comp {α σ : Type} [Primcodable α] [Primcodable σ] {p : α → ℕ → Option σ} (h : Computable fun x : α × ℕ => p x.1 x.2) {b : α → Bool} (hb : Computable b) {g : α → Option σ}
    (yes : ∀ a, b a = true → ∃ n, p a n = g a ∧ (g a).isSome = true ∧ ∀ m < n, (p a m).isSome = false) (no : ∀ a, b a = false → g a = none) : Computable g := by
  have k : Partrec fun a => cond (b a) ((Nat.rfindOpt (p a)).map some) (Part.some (none : Option σ)) :=
    Partrec.cond hb ((Partrec.rfindOpt (f:=p) h).map (Computable.option_some.comp .snd).to₂) (Computable.const none).partrec
  refine Partrec.of_eq k fun a => ?_
  cases e : b a with
  | false => show _ = Part.some (g a); rw [cond_false,no a e]
  | true =>
    obtain ⟨n,q,s,l⟩ := yes a e
    obtain ⟨x,hx⟩ := Option.isSome_iff_exists.mp s
    have m : x ∈ Nat.rfindOpt (p a) := by
      refine Part.mem_bind_iff.mpr ⟨n,Nat.mem_rfind.mpr ⟨?_,fun {m} hm => ?_⟩,?_⟩
      · show true ∈ Part.some _; rw [q,s]; exact Part.mem_some _
      · show false ∈ Part.some _; rw [l m hm]; exact Part.mem_some _
      · rw [q,hx]; exact Part.mem_coe.mpr rfl
    show _ = Part.some (g a)
    rw [cond_true,Part.eq_some_iff.mpr m,hx]
    exact Part.map_some _ _
@[rcomp] theorem c_canO : Computable fun i : Walk.CutAddr => Calc.Gen.canO i := by
  have h : Computable fun x : Walk.CutAddr × ℕ => Walk.nameOfCut BOPath.Above.Product.epsStep (Calc.Gen.cutNm x.1) x.2 := by comp
  have b : Computable fun i : Walk.CutAddr => Calc.Gen.isName i := by comp
  refine search_comp (p:=fun i f => Walk.nameOfCut BOPath.Above.Product.epsStep (Calc.Gen.cutNm i) f) h b (fun i e => ?_) fun i e => ?_
  · refine ⟨Nat.find (Calc.Gen.cutNm_halts e),?_,?_,fun m hm => Bool.eq_false_iff.mpr (Nat.find_min (Calc.Gen.cutNm_halts e) hm)⟩
    · rw [Calc.Gen.canO,dif_pos e,Calc.Gen.canN,Option.some_get]
    · rw [Calc.Gen.canO,dif_pos e]; rfl
  · rw [Calc.Gen.canO,dif_neg (by rw [e]; exact Bool.false_ne_true)]
/-- `leafCB` does not need the value of `asmI`, only whether there is one. -/
@[rceq] theorem leafCB_eq (U : Pat) : Calc.Gen.leafCB U = ((Calc.Gen.descT U).isSome || (Compose.Tm.expo (Calc.Gen.pathQ (Calc.Gen.rowsFuel U.length)) (U.length+1) U).isSome || (Calc.Gen.gapT U).isSome ||
    (U.all Calc.formOK && (Calc.Gen.endpointQ (Walk.tapeFuel (BOPath.Above.Product.stem++U).length) (BOPath.Above.Product.stem++U)).isSome)) := by
  rw [Calc.Gen.leafCB,Calc.Gen.asmI,Option.isSome_map]
#auto LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.nameCl
