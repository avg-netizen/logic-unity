import LogicUnity.CrossRepo.RoadCrossRootMainCompName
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
#eval Auto.say "BLOCK b8"
section
open Encodable
variable {σ : Type} [Primcodable σ]
/-! ### `Calc.Gen.Ot` -/
noncomputable def otCode : Calc.Gen.Ot → ℕ
  | .z => 0
  | .ep D r => 2*(Nat.pair (encode D) (otCode r))+1
  | .pw e r => 2*(Nat.pair (otCode e) (otCode r))+2
theorem ot_inj : Function.Injective (otCode : Calc.Gen.Ot → ℕ) := by
  intro x
  induction x with
  | z   =>
    intro y h
    cases y with
    | z => rfl
    | _ => simp only [otCode] at h; omega
  | ep D r ihr =>
    intro y h
    cases y with
    | ep D2 r2 =>
      simp only [otCode] at h
      have h := mul_right_injective₀ (a:=2) (by norm_num) (Nat.add_right_cancel h)
      try dsimp only at h
      try simp only [Nat.pair_eq_pair] at h
      have e0 := encode_injective (h.1)
      have e1 := ihr (h.2)
      subst e0; subst e1; rfl
    | _ => simp only [otCode] at h; omega
  | pw e r ihe ihr =>
    intro y h
    cases y with
    | pw e2 r2 =>
      simp only [otCode] at h
      have h := mul_right_injective₀ (a:=2) (by norm_num) (Nat.add_right_cancel h)
      try dsimp only at h
      try simp only [Nat.pair_eq_pair] at h
      have e0 := ihe (h.1)
      have e1 := ihr (h.2)
      subst e0; subst e1; rfl
    | _ => simp only [otCode] at h; omega
theorem ot_surj : Function.Surjective (otCode : Calc.Gen.Ot → ℕ) := fun n => by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    by_cases q0 : n = 0
    · exact ⟨.z,q0.symm⟩
    obtain ⟨t,j,ht,hj⟩ : ∃ t j, n = 2*t+1+j ∧ j < 2 := ⟨(n-1)/2,(n-1)%2,by omega,by omega⟩
    by_cases p0 : j = 0
    · obtain ⟨a0,r0,rr0,la0,lr0⟩ := ups t
      obtain ⟨xD,hD⟩ := Full.surj (α:=Calc.Gen.Desc) a0
      obtain ⟨xr,hr⟩ := ih r0 (by omega)
      refine ⟨.ep xD xr,?_⟩
      simp only [otCode,hD,hr,rr0]; omega
    obtain ⟨a0,r0,rr0,la0,lr0⟩ := ups t
    obtain ⟨xe,he⟩ := ih a0 (by omega)
    obtain ⟨xr,hr⟩ := ih r0 (by omega)
    refine ⟨.pw xe xr,?_⟩
    simp only [otCode,he,hr,rr0]; omega
noncomputable instance : Primcodable (Calc.Gen.Ot) := ofCode otCode ⟨ot_inj,ot_surj⟩
instance : Full (Calc.Gen.Ot) := ofCode_full ⟨ot_inj,ot_surj⟩
/-! ### `Calc.Gen.Ot` -/
abbrev otV : Type := Unit ⊕ (Calc.Gen.Desc × Calc.Gen.Ot) ⊕ (Calc.Gen.Ot × Calc.Gen.Ot)
def otMk : otV → Calc.Gen.Ot
  | .inl () => .z
  | .inr (.inl (x0,x1)) => .ep x0 x1
  | .inr (.inr ((x0,x1))) => .pw x0 x1
def otView : Calc.Gen.Ot → otV
  | .z  => .inl ()
  | .ep x0 x1 => .inr (.inl (x0,x1))
  | .pw x0 x1 => .inr (.inr ((x0,x1)))
theorem ot_mkview (t : Calc.Gen.Ot) : otMk (otView t) = t := by cases t <;> rfl
theorem ot_viewmk (v : otV) : otView (otMk v) = v := by
  rcases v with ⟨_⟩ | ⟨_,_⟩ | ⟨_,_⟩ <;> rfl
theorem ot_mk_comp : Computable (otMk : otV → Calc.Gen.Ot) := by
  refine Computable.encode_iff.mp (RC.plain ?_)
  refine RC.congr (e':=fun v : otV => match v with | .inl _ => 0 | .inr (.inl p) => 2*(Nat.pair (encode p.1) (encode p.2))+1 | .inr (.inr (p)) => 2*(Nat.pair (encode p.1) (encode p.2))+2) ?_ fun v _ => ?_
  · rc
  · rcases v with ⟨_⟩ | ⟨_,_⟩ | ⟨_,_⟩ <;> rfl
theorem ot_view_comp : Computable (otView : Calc.Gen.Ot → otV) := inv_comp ot_mk_comp ot_viewmk ot_mkview
@[rcomp] theorem ot_ep : Computable fun p : Calc.Gen.Desc × Calc.Gen.Ot => (.ep p.1 p.2 : Calc.Gen.Ot) := by
  have h : Computable fun p : Calc.Gen.Desc × Calc.Gen.Ot => (.inr (.inl p) : otV) := by comp
  exact ot_mk_comp.comp h
@[rcomp] theorem ot_pw : Computable fun p : Calc.Gen.Ot × Calc.Gen.Ot => (.pw p.1 p.2 : Calc.Gen.Ot) := by
  have h : Computable fun p : Calc.Gen.Ot × Calc.Gen.Ot => (.inr (.inr (p)) : otV) := by comp
  exact ot_mk_comp.comp h
def ot_d0 : Calc.Gen.Ot → Option (Unit)
  | .z => some ()
  | _ => none
theorem ot_d0_comp : Computable (ot_d0 : Calc.Gen.Ot → Option (Unit)) := by
  have h : Computable fun v : otV => (match v with | .inl x => some x | _ => none : Option (Unit)) := by comp
  exact (h.comp ot_view_comp).of_eq fun t => by cases t <;> rfl
def ot_d1 : Calc.Gen.Ot → Option (Calc.Gen.Desc × Calc.Gen.Ot)
  | .ep x0 x1 => some (x0,x1)
  | _ => none
theorem ot_d1_comp : Computable (ot_d1 : Calc.Gen.Ot → Option (Calc.Gen.Desc × Calc.Gen.Ot)) := by
  have h : Computable fun v : otV => (match v with | .inr (.inl x) => some x | _ => none : Option (Calc.Gen.Desc × Calc.Gen.Ot)) := by comp
  exact (h.comp ot_view_comp).of_eq fun t => by cases t <;> rfl
def ot_d2 : Calc.Gen.Ot → Option (Calc.Gen.Ot × Calc.Gen.Ot)
  | .pw x0 x1 => some (x0,x1)
  | _ => none
theorem ot_d2_comp : Computable (ot_d2 : Calc.Gen.Ot → Option (Calc.Gen.Ot × Calc.Gen.Ot)) := by
  have h : Computable fun v : otV => (match v with | .inr (.inr (x)) => some x | _ => none : Option (Calc.Gen.Ot × Calc.Gen.Ot)) := by comp
  exact (h.comp ot_view_comp).of_eq fun t => by cases t <;> rfl
@[rcomb] theorem RC.otCases {t : γ → Calc.Gen.Ot} {f0 : γ → σ} {f1 : γ → Calc.Gen.Desc → Calc.Gen.Ot → σ} {f2 : γ → Calc.Gen.Ot → Calc.Gen.Ot → σ} (h : RC F I R t)
    (h0 : RC F (fun c => I c ∧ t c = .z) R f0)
    (h1 : RC F (fun p : γ × (Calc.Gen.Desc × Calc.Gen.Ot) => I p.1 ∧ t p.1 = .ep p.2.1 p.2.2) (fun p => R p.1) fun p => f1 p.1 p.2.1 p.2.2)
    (h2 : RC F (fun p : γ × (Calc.Gen.Ot × Calc.Gen.Ot) => I p.1 ∧ t p.1 = .pw p.2.1 p.2.2) (fun p => R p.1) fun p => f2 p.1 p.2.1 p.2.2) :
    RC F I R fun c => Calc.Gen.Ot.casesOn (motive:=fun _ => σ) (t c) (f0 c) (f1 c) (f2 c) := by
  refine RC.stepU (o:=fun c => ot_d0 (t c)) ((h.app ot_d0_comp).mono fun c h => h) (h0.mono fun c h => ⟨h.1,by have := h.2; revert this; cases t c <;> simp [ot_d0]⟩) ?_ (fun c _ e => by revert e; cases t c <;> simp [ot_d0])
  refine RC.step (o:=fun c => ot_d1 (t c)) (f:=fun c p => f1 c p.1 p.2) ((h.app ot_d1_comp).mono fun c h => h.1) (h1.mono fun p h => ⟨h.1.1,by obtain ⟨c,p⟩ := p; have := h.2; revert this; (try dsimp only); cases t c <;> simp [ot_d1] <;> rintro rfl <;> simp⟩) ?_ (fun c x _ e => by revert e; (try dsimp only); cases t c <;> simp [ot_d1] <;> rintro rfl <;> rfl)
  refine RC.step (o:=fun c => ot_d2 (t c)) (f:=fun c p => f2 c p.1 p.2) ((h.app ot_d2_comp).mono fun c h => h.1.1) (h2.mono fun p h => ⟨h.1.1.1,by obtain ⟨c,p⟩ := p; have := h.2; revert this; (try dsimp only); cases t c <;> simp [ot_d2] <;> rintro rfl <;> simp⟩) ?_ (fun c x _ e => by revert e; (try dsimp only); cases t c <;> simp [ot_d2] <;> rintro rfl <;> rfl)
  exact RC.absurd fun c h => by revert h; (try dsimp only); cases t c <;> simp [ot_d0,ot_d1,ot_d2]

def otSz : Calc.Gen.Ot → ℕ
  | .z => 1
  | .ep _ r => otSz r+1
  | .pw e r => otSz e+otSz r+1
instance : Sz Calc.Gen.Ot := ⟨otSz⟩
@[simp] theorem otSz_z : tsz (Calc.Gen.Ot.z) = 1 := rfl
@[simp] theorem otSz_ep (D : Calc.Gen.Desc) (r : Calc.Gen.Ot) : tsz (Calc.Gen.Ot.ep D r) = tsz r+1 := rfl
@[simp] theorem otSz_pw (e r : Calc.Gen.Ot) : tsz (Calc.Gen.Ot.pw e r) = tsz e+tsz r+1 := rfl
@[rcomp] theorem c_otSz : Computable fun t : Calc.Gen.Ot => otSz t := by comp_rec fun t => tsz t
@[reducible] noncomputable instance : Primcodable Calc.Gen.Ans := inferInstanceAs (Primcodable (Option (Option Calc.Gen.Ot)))
@[reducible] noncomputable instance : Primcodable Calc.Gen.Ans3 := inferInstanceAs (Primcodable (Option Bool))
end
#auto LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.rstep LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.askB LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.leafK LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.leafC LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.askF LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.Ot.cmp LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.cmpT LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.Count.tapes
