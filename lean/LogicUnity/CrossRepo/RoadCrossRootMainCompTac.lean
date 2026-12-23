import LogicUnity.CrossRepo.RoadCrossRootMainCompCore
/-!
# A tactic for `RC` and `Computable`

`@[rcomp]` marks theorems `Computable fun p => f p.1 p.2.1 …`; they are found by the head constant `f`. `@[rcomb]` marks rules whose conclusion is `RC F I R fun c => h …` for a head constant `h` (case distinctions, `List.map`, …).
`rc [o₁,…]` follows the body of the function: constants, the input, known functions, rules, questions to `o₁, …` (proofs of `Orc`), and otherwise it unfolds a definition. It never guesses: what it cannot do is an error that names the head.
-/
open Lean Meta Elab Tactic
namespace LogicUnity.CrossRepo.RoadCrossRoot.Comp
variable {β γ σ τ ρ : Type} [Primcodable β] [Primcodable γ] [Primcodable σ] [Primcodable τ] [Primcodable ρ] {F : β → τ} {I : γ → Prop} {R : γ → β → Prop}
theorem RC.fst {e : γ → σ × ρ} (h : RC F I R e) : RC F I R fun c => (e c).1 := h.app Computable.fst
theorem RC.snd {e : γ → σ × ρ} (h : RC F I R e) : RC F I R fun c => (e c).2 := h.app Computable.snd
end LogicUnity.CrossRepo.RoadCrossRoot.Comp
namespace LogicUnity.CrossRepo.RoadCrossRoot.Comp.Tac
initialize registerTraceClass `rc

/-- The key of a body: its head constant, and for `decide p` also the head of `p`. -/
partial def keyOf (b : Expr) : Name :=
  let b := b.consumeMData
  if b.isAppOfArity ``Decidable.decide 2 then
    let p := b.appFn!.appArg!.consumeMData
    if p.isForall then (if p.isArrow then `decide.imp else `decide.all) else
    match p.getAppFn with
    | .const n _ => `decide ++ n
    | _ => `decide
  else match b.getAppFn with
    | .const `LogicUnity.CrossRepo.RoadCrossRoot.Calc.Trial.run _ =>
      match b.getAppArgs[1]!.consumeMData.getAppFn with
      | .const n _ => `run ++ n
      | _ => `run
    | .const n _ => n
    | .proj s i _ => s ++ .mkSimple (toString i)
    | _ => .anonymous

/-- The function that is applied: the head, or for `Trial.run e n` the head of `e`. -/
def headOf (b : Expr) : Expr :=
  if b.isAppOfArity `LogicUnity.CrossRepo.RoadCrossRoot.Calc.Trial.run 3 then b.getAppArgs[1]!.consumeMData.getAppFn else b.getAppFn

initialize ruleExt : SimplePersistentEnvExtension (Bool × Name × Name) (NameMap (Array Name) × NameMap (Array Name)) ←
  registerSimplePersistentEnvExtension {
    addEntryFn := fun (a,b) (r,k,t) => if r then (a,b.insert k ((b.find? k |>.getD #[]).push t)) else (a.insert k ((a.find? k |>.getD #[]).push t),b)
    addImportedFn := fun es => es.foldl (fun s e => e.foldl (fun (a,b) (r,k,t) =>
      if r then (a,b.insert k ((b.find? k |>.getD #[]).push t)) else (a.insert k ((a.find? k |>.getD #[]).push t),b)) s) ({},{}) }

/-- Equations `f x y … = e`, by head: `f` is replaced by a form that can be followed. -/
initialize eqExt : SimplePersistentEnvExtension (Name × Name) (NameMap (Array Name)) ←
  registerSimplePersistentEnvExtension {
    addEntryFn := fun a (k,t) => a.insert k ((a.find? k |>.getD #[]).push t)
    addImportedFn := fun es => es.foldl (fun s e => e.foldl (fun a (k,t) => a.insert k ((a.find? k |>.getD #[]).push t)) s) {} }
initialize registerBuiltinAttribute {
  name := `rceq, descr := "an equation for `rc`, used from left to right", applicationTime := .afterTypeChecking
  add := fun n _ _ => do
    let k ← MetaM.run' <| forallTelescope (← getConstInfo n).type fun _ c => do
      let some (_,l,_) := c.eq? | throwError "rceq: no equation"
      return keyOf l
    if k.isAnonymous then throwError "rceq: no head constant"
    modifyEnv fun e => eqExt.addEntry e (k,n) }

/-- The function whose computability is the conclusion of a type. -/
def lastFun (ty : Expr) : MetaM Expr := forallTelescope ty fun _ c => do
  let f := c.appArg!
  let f ← (if f.isLambda then pure f else etaExpand f)
  lambdaBoundedTelescope f 1 fun _ b => return b

initialize registerBuiltinAttribute {
  name := `rcomp, descr := "a computable function for `rc`", applicationTime := .afterTypeChecking
  add := fun n _ _ => do
    let k ← MetaM.run' do return keyOf (← lastFun (← getConstInfo n).type)
    if k.isAnonymous then throwError "rcomp: no head constant"
    modifyEnv fun e => ruleExt.addEntry e (false,k,n) }
initialize registerBuiltinAttribute {
  name := `rcomb, descr := "a rule for `rc`", applicationTime := .afterTypeChecking
  add := fun n _ _ => do
    let k ← MetaM.run' do return keyOf (← lastFun (← getConstInfo n).type)
    if k.isAnonymous then throwError "rcomb: no head constant"
    modifyEnv fun e => ruleExt.addEntry e (true,k,n) }

/-- `p.2.1` as a list of directions, for the bound variable `x`. -/
partial def pathOf? (x : Expr) (e : Expr) : Option (List Bool) :=
  let e := e.consumeMData
  if e == x then some [] else
  if e.isAppOfArity ``Prod.fst 3 then (pathOf? x e.appArg!).map (· ++ [false]) else
  if e.isAppOfArity ``Prod.snd 3 then (pathOf? x e.appArg!).map (· ++ [true]) else none

/-- Projections of pairs, and beta. -/
partial def tidy (e : Expr) : MetaM Expr := do
  let e ← instantiateMVars e
  return e.replace go |>.headBeta
where go (e : Expr) : Option Expr :=
  if e.isAppOfArity ``Prod.fst 3 || e.isAppOfArity ``Prod.snd 3 then
    let a := (e.appArg!.replace go).headBeta
    if a.isAppOfArity ``Prod.mk 4 then some (if e.isAppOf ``Prod.fst then a.appFn!.appArg! else a.appArg!)
    else some (.app e.appFn! a)
  else if e.isHeadBetaTarget then some (e.headBeta.replace go) else none

/-- The tuple with the given entries. -/
partial def build (t : Expr) (pre : List Bool) (ps : List (List Bool × Expr)) (ctx : Option Expr := none) : MetaM (Option Expr) := do
  if let some (_,e) := ps.find? fun q => q.1 == pre then return some e
  -- a part of the input that is not used: the same part of the present input
  if ps.all fun q => !pre.isPrefixOf q.1 then
    let some x := ctx | return none
    let mut e := x
    for _ in [0:60] do
      let te ← whnfR (← inferType e)
      if ← withTransparency .reducible (isDefEq te t) then return some e
      unless te.isAppOfArity ``Prod 2 do return none
      e ← mkAppM ``Prod.fst #[e]
    return none
  let t ← whnfR t
  if t.isAppOfArity ``Prod 2 then
    let some a ← build t.appFn!.appArg! (pre ++ [false]) ps ctx | return none
    let some b ← build t.appArg! (pre ++ [true]) ps ctx | return none
    return some (← mkAppM ``Prod.mk #[a,b])
  return none

/-- Given a known function `fun p => f p.1 p.2.1` and a body `f s t` returns the tuple `(s,t)`. -/
def matchFn (h : Expr) (b : Expr) (inp : Option Expr := none) (ctx : Option Expr := none) : MetaM (Option Expr) := do
  let h ← (if h.isLambda then pure h else etaExpand h)
  let .lam n t hb _ := h | return none
  withLocalDeclD n t fun x => do
    let hb := hb.instantiate1 x |>.consumeMData
    let b := b.consumeMData
    let (hf,fa) := flat hb; let (bf,ba) := flat b
    unless fa.size == ba.size do return none
    unless ← isDefEq hf bf do return none
    let mut ps : List (List Bool × Expr) := []
    let mut later : Array (Expr × Expr) := #[]
    for (a,c) in fa.zip ba do
      if a.containsFVar x.fvarId! then
        match pathOf? x a with
        | some p => ps := (p,c)::ps
        | none =>
          -- a function argument `T p.1`
          if let (.app (.mvar m) q,some y) := (a.consumeMData,inp) then
            if let some p := pathOf? x q then
              unless ← isDefEq (← inferType q) (← inferType y) do return none
              if ← m.isAssigned then later := later.push (a,c) else
              unless ← isDefEq (.mvar m) (← mkLambdaFVars #[y] c) do return none
              ps := (p,y)::ps
              continue
          if let (.app h q,.app h' q') := (a.consumeMData,c.consumeMData) then
            if let some p := pathOf? x q then
              if !h.containsFVar x.fvarId! then
                if ← isDefEq h h' then
                  unless ps.any (·.1 == p) do ps := (p,q')::ps
                  later := later.push (a,c)
                  continue
          later := later.push (a,c)
      else
        let a ← instantiateMVars a
        if (← isInstance a) then later := later.push (a,c) else
        unless ← isDefEq a c do return none
    let some tup ← build (← instantiateMVars t) [] ps ctx | return none
    for (a,c) in later do
      let a' := (← instantiateMVars a).replaceFVar x tup
      unless ← withTransparency .instances (isDefEq a' c) <||> isDefEq a' c do return none
    return some tup
where
  /-- `Trial.run (f a b) n` as `f` with the arguments `a b n`. -/
  flat (e : Expr) : Expr × Array Expr :=
    if e.isAppOfArity `LogicUnity.CrossRepo.RoadCrossRoot.Calc.Trial.run 3 then
      let t := e.getAppArgs[1]!.consumeMData
      (t.getAppFn,t.getAppArgs.push e.appArg!)
    else (e.getAppFn,e.getAppArgs)
  isInstance (a : Expr) : MetaM Bool := do
    if a.isMVar then return false
    return (← isClass? (← inferType a)).isSome

structure Goal where
  args : Array Expr
  fn : Expr
def getGoal (g : MVarId) : MetaM (Option Goal) := do
  let t ← instantiateMVars (← g.getType)
  let t := t.consumeMData
  unless t.isAppOf ``RC do return none
  let a := t.getAppArgs
  let e := a.back!
  let e ← (if e.isLambda then pure e else etaExpand e)
  return some ⟨a.pop,e⟩

/-- Replaces the function of the goal by one that is equal by definition. -/
def setBody (g : MVarId) (G : Goal) (b : Expr) : MetaM MVarId := do
  let .lam n t _ i := G.fn | throwError "rc: no function"
  let t0 ← instantiateMVars (← g.getType)
  let f := Expr.lam n t b i
  let ty := mkApp t0.consumeMData.appFn! f
  let m ← mkFreshExprSyntheticOpaqueMVar ty
  g.assign (← mkExpectedTypeHint m t0)
  return m.mvarId!

/-- The goal for another function in the same context. -/
def sub (G : Goal) (e : Expr) : MetaM Expr := do
  let k := G.args.size
  mkFreshExprSyntheticOpaqueMVar (← mkAppM ``RC #[G.args[k-3]!,G.args[k-2]!,G.args[k-1]!,e])

/-- `h (e c)` for a known `h`, with the new goal for `e`. -/
def applyFn (g : MVarId) (G : Goal) (pf : Expr) (tup : Expr) : MetaM (Option MVarId) := do
  let .lam n t _ i := G.fn | return none
  let gt ← g.getType
  let k ← sub G (.lam n t tup i)
  let p ← mkAppM ``RC.app #[pf,k]
  unless ← isDefEq (← inferType p) gt do return none
  g.assign (← mkExpectedTypeHint p gt)
  return some k.mvarId!

/-- A question to the function `f` of `o : Orc G f j`; the second goal says that the question is allowed. -/
def applyOrc (g : MVarId) (G : Goal) (o : Expr) (tup : Expr) : MetaM (Option (MVarId × MVarId)) := do
  let .lam n t _ i := G.fn | return none
  let gt ← g.getType
  let k ← sub G (.lam n t tup i)
  let p ← mkAppM ``RC.orc #[o,k]
  let .forallE _ rt _ _ ← whnf (← inferType p) | return none
  let r ← mkFreshExprSyntheticOpaqueMVar rt
  let p := mkApp p r
  unless ← isDefEq (← inferType p) gt do return none
  g.assign (← mkExpectedTypeHint p gt)
  return some (k.mvarId!,r.mvarId!)

/-- Unfolds the head once; for `decide p` the head of `p`. -/
partial def unfoldHead (b : Expr) : MetaM (Option Expr) := do
  let b := b.consumeMData
  if b.isAppOfArity ``Decidable.decide 2 then
    let p := b.appFn!.appArg!.consumeMData
    let some p' ← delta p | return none
    return some (mkApp (mkApp b.getAppFn p') b.appArg!)
  delta b
where
  delta (b : Expr) : MetaM (Option Expr) := do
  let .const n us := b.getAppFn | do
    let b' ← whnfCore b
    return if b' == b then none else some b'
  if let some b' ← unfoldProjInst? b then return some b'.headBeta
  if let some pi ← getProjectionFnInfo? n then
    let as := b.getAppArgs
    if h : pi.numParams < as.size then
      let s := as[pi.numParams].consumeMData
      if let .const c _ := s.getAppFn then
        unless (← isConstructorApp s) do
          if isCasesOnRecursor (← getEnv) c then return none
          if let some s' ← delta s then return some (mkAppN b.getAppFn (as.set! pi.numParams s'))
    let b' ← withTransparency .instances (whnfCore b)
    if b' != b then return some b'
    let b' ← withTransparency .instances (whnf b)
    if b' != b then return some b'
  if (← isRecursiveDefinition n) then return none
  let some (.defnInfo d) := (← getEnv).find? n | return none
  return some ((d.value.instantiateLevelParams d.levelParams us).beta b.getAppArgs)

/-- Replaces the body by an equal one: `k x` returns the new body and a proof that the old one equals it. -/
def congrBody (g : MVarId) (G : Goal) (k : Expr → MetaM (Expr × Expr)) : MetaM MVarId := do
  let .lam n t _ i := G.fn | throwError "rc: no function"
  let I := G.args[G.args.size-2]!
  let (e',pf) ← withLocalDeclD n t fun x => do
    let (e,pf) ← k x
    let pf' ← withLocalDeclD `h (mkApp I x).headBeta fun h => do
      mkLambdaFVars #[x,h] (← mkExpectedTypeHint pf (← mkEq (G.fn.beta #[x]) (← instantiateMVars e)))
    return (Expr.lam n t ((← instantiateMVars e).abstract #[x]) i,pf')
  let k ← sub G e'
  let p0 ← mkAppOptM ``RC.congr (Array.replicate 8 (none : Option Expr) ++ #[some G.args[G.args.size-3]!,some I,some G.args[G.args.size-1]!,some G.fn,some e'])
  let p := mkApp2 p0 k pf
  let gt ← g.getType
  unless ← isDefEq (← inferType p) gt do throwError "rc: rewriting fails"
  g.assign (← mkExpectedTypeHint p gt)
  return k.mvarId!

/-- A match with a catch-all as a full case distinction. -/
def full? (b : Expr) : MetaM (Option (Expr × Expr)) := do
  let .const n us := b.getAppFn | return none
  let some info ← getSparseCasesOnInfo n | return none
  let as := b.getAppArgs
  unless as.size ≥ info.arity do return none
  let .inductInfo ind ← getConstInfo info.indName | return none
  let np := ind.numParams
  unless ind.numIndices == 0 do throwError "rc: indexed family"
  let ps := as[0:np].toArray
  let mot := as[np]!
  let maj := as[info.majorPos]!
  let mins := as[info.majorPos+1:info.arity-1].toArray
  let els := as[info.arity-1]!
  let extra := as[info.arity:].toArray
  let idxs ← info.insterestingCtors.mapM fun c => return (← getConstInfoCtor c).cidx
  let alts ← ind.ctors.toArray.mapM fun c => do
    if let some j := info.insterestingCtors.idxOf? c then return mins[j]! else
    let ci ← getConstInfoCtor c
    let ct ← instantiateForall (ci.type.instantiateLevelParams ci.levelParams us.tail!) ps
    forallTelescope ct fun ys _ => do
      mkLambdaFVars ys (mkApp els (← mkHasNotBitProof (mkRawNatLit ci.cidx) idxs)).headBeta
  let co := mkCasesOnName info.indName
  let e' (t : Expr) := mkAppN (.const co us) (ps ++ #[mot,t] ++ alts ++ extra)
  let els ← (if els.isLambda then pure els else etaExpand els)
  let e (t : Expr) : MetaM Expr := do
    let h := mkAppN b.getAppFn (ps ++ #[mot,t] ++ mins)
    let .forallE _ (.forallE _ d _ _) _ _ ← whnfR (← inferType h) | throwError "rc: catch-all"
    return mkAppN (mkApp h (.lam els.bindingName! d els.bindingBody! .default)) extra
  let pf ← withLocalDeclD `t (← inferType maj) fun t => do
    let P ← mkLambdaFVars #[t] (← mkEq (← e t) (e' t))
    let rs ← ind.ctors.toArray.mapM fun c => do
      let ci ← getConstInfoCtor c
      let ct ← instantiateForall (ci.type.instantiateLevelParams ci.levelParams us.tail!) ps
      forallTelescope ct fun ys _ => do
        let v := mkAppN (.const c us.tail!) (ps ++ ys)
        mkLambdaFVars ys (← mkEqRefl (← e v))
    return mkAppN (.const co (.zero::us.tail!)) (ps ++ #[P,maj] ++ rs)
  return some (e' maj,pf)

/-- `C (casesOn t a₁ …)` as `casesOn t (C a₁) …`, for a case distinction under a projection or with more arguments. -/
def push? (b : Expr) : MetaM (Option (Expr × Expr)) := do
  -- the case distinction and its context
  let split (e : Expr) (C : Expr → Expr) : MetaM (Option (Expr × (Expr → Expr))) := do
    let .const n _ := e.getAppFn | return none
    unless isCasesOnRecursor (← getEnv) n do return none
    let .inductInfo ind ← getConstInfo n.getPrefix | return none
    let ar := ind.numParams + 1 + ind.numIndices + 1 + ind.ctors.length
    let as := e.getAppArgs
    if as.size < ar then return none
    return some (mkAppN e.getAppFn as[0:ar],fun x => C (mkAppN x as[ar:]))
  let r ← (do
    match b with
    | .proj s i e => split e.consumeMData fun x => .proj s i x
    | _ =>
      let .const n _ := b.getAppFn | return none
      if let some pi ← getProjectionFnInfo? n then
        let as := b.getAppArgs
        if as.size > pi.numParams then
          return ← split as[pi.numParams]!.consumeMData fun x => mkAppN b.getAppFn (as.set! pi.numParams x)
      let some (e,C) ← split b id | return none
      if e == b then return none
      return some (e,C) : MetaM (Option (Expr × (Expr → Expr))))
  let some (e,C) := r | return none
  let .const n us := e.getAppFn | return none
  let .inductInfo ind ← getConstInfo n.getPrefix | return none
  unless ind.numIndices == 0 do
    return none
  let as := e.getAppArgs
  let np := ind.numParams
  let ps := as[0:np].toArray; let mot := as[np]!; let maj := as[np+1]!; let alts := as[np+2:].toArray
  let ty ← inferType b
  if ty.containsFVar (← mkFreshFVarId) then return none
  let nl := (← getLevel ty)
  let us' := nl::us.tail!
  let mot' ← withLocalDeclD `t (← inferType maj) fun t => mkLambdaFVars #[t] ty
  let fields (a : Expr) (c : Name) (k : Array Expr → Expr → MetaM Expr) : MetaM Expr := do
    let ci ← getConstInfoCtor c
    let ct ← instantiateForall (ci.type.instantiateLevelParams ci.levelParams us.tail!) ps
    forallBoundedTelescope ct ci.numFields fun ys _ => k ys (a.beta ys)
  let alts' ← (ind.ctors.toArray.zip alts).mapM fun (c,a) => fields a c fun ys v => mkLambdaFVars ys (C v)
  let e' (t : Expr) := mkAppN (.const n us') (ps ++ #[mot',t] ++ alts')
  let e0 (t : Expr) := C (mkAppN (.const n us) (ps ++ #[mot,t] ++ alts))
  let pf ← withLocalDeclD `t (← inferType maj) fun t => do
    let P ← mkLambdaFVars #[t] (← mkEq (e0 t) (e' t))
    let rs ← (ind.ctors.toArray.zip alts).mapM fun (c,a) => fields a c fun ys _ => do
      mkLambdaFVars ys (← mkEqRefl (e' (mkAppN (.const c us.tail!) (ps ++ ys))))
    return mkAppN (.const n (.zero::us.tail!)) (ps ++ #[P,maj] ++ rs)
  return some (e' maj,pf)

/-- Pairs `?f c`, `a` of a rule and a body. -/
partial def heads (r a : Expr) : List (MVarId × Expr) :=
  match r with
  | .app (.mvar m) (.bvar 0) => [(m,a)]
  | _ =>
    let rf := r.getAppFn; let af := a.consumeMData.getAppFn
    let ra := r.getAppArgs; let aa := a.consumeMData.getAppArgs
    if ra.size == aa.size && ra.size > 0 && (rf == af || (rf.isConst && af.isConst && rf.constName! == af.constName!)) then
      (ra.zip aa).toList.flatMap fun (x,y) => heads x y
    else []

/-- Applies a rule. The arguments `?f c` of its conclusion are read off first; the unifier alone goes wrong on matches on pairs. -/
def applyRule (g : MVarId) (G : Goal) (b : Expr) (thm : Name) : MetaM (List MVarId) := do
  let .lam n t _ i := G.fn | throwError "rc: no function"
  let pf ← mkConstWithFreshMVarLevels thm
  let (ms,bis,ty) ← forallMetaTelescope (← inferType pf)
  let ta := ty.getAppArgs; let ga := G.args
  for j in [0:ta.size-1] do
    unless ← isDefEq ta[j]! ga[j]! do throwError "rc: argument {j} of the rule"
  let .lam _ _ rb _ := (← instantiateMVars ta.back!) | throwError "rc: rule"
  for (m,a) in heads rb b do
    unless ← m.isAssigned do discard <| isDefEq (.mvar m) (.lam n t a i)
  let gt ← g.getType
  unless ← isDefEq ty gt do throwError "rc: the rule{indentExpr ty}\ndoes not fit"
  for (m,bi) in ms.zip bis do
    if bi.isInstImplicit then unless ← m.mvarId!.isAssigned do m.mvarId!.assign (← synthInstance (← inferType m))
  g.assign (← mkExpectedTypeHint (← instantiateMVars (mkAppN pf ms)) gt)
  let ms ← ms.filterM fun m => return !(← m.mvarId!.isAssigned)
  -- only propositions are goals
  for m in ms do unless ← isProp (← inferType m) do throwError "rc: {thm} leaves {← inferType m} open"
  return ms.toList.map (·.mvarId!)

theorem ofFn_of {α δ : Type} (f : α → δ) (l : List α) : List.ofFn (fun i : Fin l.length => f (l.get i)) = l.map f := by
  apply List.ext_getElem <;> simp
theorem ndrec_const {α : Sort*} {a : α} {σ : Sort*} (m : σ) {b : α} (h : b = a) : @Eq.ndrec_symm α a (fun _ => σ) m b h = m := by cases h; rfl
/-- Casts along equations of numbers, from matches on numerals, in types that do not change. -/
def casts? (b : Expr) : MetaM (Option (Expr × Expr)) := do
  unless (b.find? fun e => e.isConstOf ``Eq.ndrec_symm).isSome do return none
  let thms ← ({} : SimpTheorems).addConst ``ndrec_const
  let ctx ← Simp.mkContext (config := {zeta := false, beta := true}) (simpTheorems := #[thms]) (congrTheorems := ← getSimpCongrTheorems)
  let (r,_) ← simp b ctx
  if r.expr == b then return none
  return some (r.expr,← r.getProof)

/-- A replacement by one of the equations marked `rceq`. -/
def eqs? (k : Name) (b : Expr) : MetaM (Option (Expr × Expr)) := do
  for thm in (eqExt.getState (← getEnv)).find? k |>.getD #[] do
    let s ← saveState
    let pf ← mkConstWithFreshMVarLevels thm
    let (ms,bis,ty) ← forallMetaTelescope (← inferType pf)
    let some (_,l,r) := ty.eq? | continue
    if ← isDefEq l b then
      for (m,bi) in ms.zip bis do
        if bi.isInstImplicit then unless ← m.mvarId!.isAssigned do m.mvarId!.assign (← synthInstance (← inferType m))
      let r ← instantiateMVars r
      if r.hasExprMVar then s.restore; continue
      return some (r.headBeta,← instantiateMVars (mkAppN pf ms))
    s.restore
  return none
/-- A structure projection at the head, written with its function. -/
def proj? (b : Expr) : MetaM (Option Expr) := do
  let .proj s i e := b.getAppFn | return none
  let some f := (getStructureFields (← getEnv) s)[i]? | return none
  return some (mkAppN (← mkProjection e f) b.getAppArgs)

/-- `List.ofFn fun i => g (l.get i)` as `l.map g`. -/
def ofFn? (b : Expr) : MetaM (Option (Expr × Expr)) := do
  unless b.isAppOfArity ``List.ofFn 3 do return none
  let as := b.getAppArgs
  unless as[1]!.isAppOfArity ``List.length 2 do return none
  let l := as[1]!.appArg!
  let σ := as[1]!.appFn!.appArg!
  let .lam _ t f _ := as[2]! | return none
  withLocalDeclD `i t fun i => withLocalDeclD `a σ fun a => do
    let f := f.instantiate1 i
    let f' := f.replace fun e =>
      if e.isAppOfArity ``List.get 3 && e.appArg! == i && e.appFn!.appArg! == l then some a
      else if e.isAppOf ``GetElem.getElem && (e.getAppArgs[5]? == some l) && (e.getAppArgs[6]? == some i) then some a else none
    if f'.containsFVar i.fvarId! then return none
    let g ← mkLambdaFVars #[a] f'
    let r ← mkAppM ``List.map #[g,l]
    let p ← mkAppM ``ofFn_of #[g,l]
    return some (r,← mkExpectedTypeHint p (← mkEq b r))

/-- The loop. `os` are the proofs of `Orc`. -/
partial def go (os : Array Expr) (g : MVarId) (depth : ℕ := 0) : MetaM (Array MVarId) := g.withContext do
  if depth > 400 then throwError "rc: too deep"
  let some G ← getGoal g | return #[g]
  let .lam n t b i := G.fn | throwError "rc: no function"
  let b0 := b
  let b ← tidy b
  let fn := Expr.lam n t b i
  let G := {G with fn}
  let g ← (if b == b0 then pure g else setBody g G b)
  unless b.hasLooseBVars do
    let gs ← g.apply (← mkConstWithFreshMVarLevels ``RC.const)
    return gs.toArray
  if b == .bvar 0 then
    let gs ← g.apply (← mkConstWithFreshMVarLevels ``RC.id)
    return gs.toArray
  if b.isLet then
    let .letE m vt v bd _ := b | unreachable!
    if !v.hasLooseBVars then
      let b := bd.instantiate1 v
      return ← go os (← setBody g G b) (depth+1)
    let _ := m; let _ := vt
    return ← go os (← setBody g G (bd.instantiate1 v)) (depth+1)
  if b.isAppOfArity `LogicUnity.CrossRepo.RoadCrossRoot.Calc.Trial.run 3 then
    if let .letE _ _ v bd _ := b.getAppArgs[1]!.consumeMData then
      return ← go os (← setBody g G (mkAppN b.getAppFn (b.getAppArgs.set! 1 (bd.instantiate1 v)))) (depth+1)
  trace[rc] "{b}"
  if (← isTracingEnabledFor `rc) then IO.println s!"rc {depth}: {(toString (← ppExpr b)).take 300} [{(← IO.getNumHeartbeats)/1000000}]"
  -- everything below works with a real variable for the input
  let r ← withLocalDeclD n t fun x => do
    let bx := b.instantiate1 x
    let close (e : Expr) : MetaM Expr := return (← instantiateMVars e).abstract #[x]
    -- questions
    for o in os do
      let ot ← instantiateMVars (← inferType o)
      let f := ot.getAppArgs[ot.getAppNumArgs-2]!
      if let some tup ← withoutModifyingState' (matchFn f bx (ctx:=some x)) then
        return Sum.inl (some o,Expr.const ``True [],← close tup)
    -- hypotheses
    if (headOf bx).isFVar then
      for d in ← getLCtx do
        if d.isImplementationDetail then continue
        let ot ← instantiateMVars d.type
        if ot.isAppOf ``RC then
          if let some tup ← withoutModifyingState' (matchFn ot.appArg! bx (ctx:=some x)) then
            return Sum.inl (some d.toExpr,Expr.const ``False [],← close tup)
        unless ot.isAppOf ``Computable do continue
        if let some tup ← withoutModifyingState' (matchFn ot.appArg! bx) then
          return Sum.inl (none,d.toExpr,← close tup)
    let k := keyOf bx
    let (fs,_) := ruleExt.getState (← getEnv)
    for thm in fs.find? k |>.getD #[] do
      let pf ← mkConstWithFreshMVarLevels thm
      let (ms,bis,ty) ← forallMetaTelescope (← inferType pf)
      let f := ty.appArg!
      if let some tup ← matchFn f bx (some x) then
        let mut ok := true
        for (m,bi) in ms.zip bis do
          unless ← m.mvarId!.isAssigned do
            if bi.isInstImplicit then
              try m.mvarId!.assign (← synthInstance (← instantiateMVars (← inferType m))) catch _ => ok := false
            else
              let mt ← instantiateMVars (← inferType m)
              if ← isProp mt then
                if !mt.isAppOf ``Computable then
                  try m.mvarId!.assumption catch _ => ok := false
                else
                  try
                    let m' ← mkFreshExprMVar mt
                    let some pf ← side m'.mvarId! | throwError "no"
                    let _ := pf
                    m.mvarId!.assign m'
                  catch _ => ok := false
        if ok then return Sum.inl (none,← instantiateMVars (mkAppN pf ms),← close tup)
    return Sum.inr k
  if (← isTracingEnabledFor `rc) then IO.println s!"  found [{(← IO.getNumHeartbeats)/1000000}]"
  match r with
  | .inl (some o,.const ``False _,tup) =>
    -- a hypothesis about an argument
    let mut o := o
    let F := G.args[G.args.size-3]!
    let oF := (← instantiateMVars (← inferType o)).getAppArgs[(← instantiateMVars (← inferType o)).getAppNumArgs-4]!
    if F.isAppOf ``Two && !oF.isAppOf ``Two then o ← mkAppM ``RC.left #[F.appArg!,o]
    let k ← sub G (.lam n t tup i)
    let p ← mkAppOptM ``RC.sub (Array.replicate 15 (none : Option Expr) ++ #[some G.args[G.args.size-2]!,some G.args[G.args.size-1]!,some o,some k])
    let .forallE _ d1 (.forallE _ d2 _ _) _ ← whnf (← inferType p) | throwError "rc: RC.sub"
    let m1 ← mkFreshExprSyntheticOpaqueMVar d1
    let m2 ← mkFreshExprSyntheticOpaqueMVar d2
    let p := mkApp2 p m1 m2
    let gt ← g.getType
    unless ← isDefEq (← inferType p) gt do throwError "rc: the hypothesis fails for{indentExpr b}"
    g.assign (← mkExpectedTypeHint p gt)
    return (← go os k.mvarId! (depth+1)) ++ #[m1.mvarId!,m2.mvarId!]
  | .inl (some o,_,tup) =>
    let some (k,r) ← applyOrc g G o tup | throwError "rc: question to{indentExpr o}\nfails for{indentExpr b}"
    return (← go os k (depth+1)).push r
  | .inl (none,pf,tup) =>
    let some k ← applyFn g G pf tup | throwError "rc: the theorem{indentExpr pf}\nfails for{indentExpr b}"
    go os k (depth+1)
  | .inr k =>
    if b.isAppOfArity ``Prod.mk 4 then
      let gs ← g.apply (← mkConstWithFreshMVarLevels ``RC.pair)
      return ← gs.toArray.flatMapM fun g => go os g (depth+1)
    if b.isAppOfArity ``Prod.fst 3 || b.isAppOfArity ``Prod.snd 3 then
      let c := if b.isAppOf ``Prod.fst then ``RC.fst else ``RC.snd
      let gs ← g.apply (← mkConstWithFreshMVarLevels c)
      return ← gs.toArray.flatMapM fun g => go os g (depth+1)
    if b.isAppOf ``Decidable.casesOn || b.isAppOf ``dite then
      if (← withLocalDeclD n t fun x => return (← casts? (b.instantiate1 x)).isSome) then
        let g ← congrBody g G fun x => do
          let some r ← casts? (b.instantiate1 x) | throwError "rc: casts in{indentExpr b}"
          return r
        return ← go os g (depth+1)
    if b.getAppFn.isProj then
      if let some b' ← withLocalDeclD n t fun x => do return (← proj? (b.instantiate1 x)).map fun e => e.abstract #[x] then
        return ← go os (← setBody g G b') (depth+1)
    if (← withLocalDeclD n t fun x => return (← ofFn? (b.instantiate1 x)).isSome) then
      let g ← congrBody g G fun x => do
        let some r ← ofFn? (b.instantiate1 x) | throwError "rc: ofFn in{indentExpr b}"
        return r
      return ← go os g (depth+1)
    if (← withLocalDeclD n t fun x => return (← eqs? k (b.instantiate1 x)).isSome) then
      let g ← congrBody g G fun x => do
        let some r ← eqs? k (b.instantiate1 x) | throwError "rc: equation in{indentExpr b}"
        return r
      return ← go os g (depth+1)
    let (_,rs) := ruleExt.getState (← getEnv)
    let mut why : MessageData := m!""
    for thm in rs.find? k |>.getD #[] do
      let s ← saveState
      let r ← try
          let gs ← applyRule g G b thm
          pure (Except.ok gs)
        catch e => do
          let m ← addMessageContextFull e.toMessageData
          s.restore; pure (Except.error m)
      if let .error m := r then why := m!"{why}\n{thm}: {m}"
      if let .ok gs := r then
        return ← gs.toArray.flatMapM fun g => do
          if ← g.isAssigned then return #[] else go os g (depth+1)
    if (← getSparseCasesOnInfo (b.getAppFn.constName?.getD .anonymous)).isSome then
      let g ← congrBody g G fun x => do
        let some r ← full? (b.instantiate1 x) | throwError "rc: match in{indentExpr b}"
        return r
      return ← go os g (depth+1)
    if (← withLocalDeclD n t fun x => return (← push? (b.instantiate1 x)).isSome) then
      let g ← congrBody g G fun x => do
        let some r ← push? (b.instantiate1 x) | throwError "rc: push in{indentExpr b}"
        return r
      return ← go os g (depth+1)
    if isCasesOnRecursor (← getEnv) (b.getAppFn.constName?.getD .anonymous) then
      throwError "rc: no rule applies to{indentExpr b}\n{why}"
    let some b' ← unfoldHead b | throwError "rc: no rule for {k} in{indentExpr b}\n{why}"
    go os (← setBody g G b') (depth+1)
where
  withoutModifyingState' {α : Type} (x : MetaM α) : MetaM α := x
  side (m : MVarId) : MetaM (Option Unit) := do
    let t ← instantiateMVars (← m.getType)
    unless t.isAppOf ``Computable do return none
    let g ← m.apply (← mkConstWithFreshMVarLevels ``RC.plain)
    let gs ← g.toArray.flatMapM fun g => go #[] g
    for g in gs do unless ← g.isAssigned do throwError "side goals"
    return some ()

/-- The functions of a recursion that may be asked. -/
partial def orcs (F : Expr) : MetaM (Array Expr) := do
  let F := F.consumeMData
  unless F.isAppOf ``Two do return #[]
  split (← mkAppM ``orc_right #[F.appFn!.appArg!,F.appArg!])
where split (o : Expr) : MetaM (Array Expr) := do
  let t ← instantiateMVars (← inferType o)
  let f := t.getAppArgs[t.getAppNumArgs-2]!.consumeMData
  unless f.isAppOf ``Jt do return #[o]
  return (← split (← mkAppM ``orc_fst #[o])) ++ (← split (← mkAppM ``orc_snd #[o]))

syntax "rc" (" [" term,* "]")? : tactic
elab_rules : tactic
  | `(tactic| rc $[[$ts,*]]?) => withMainContext do
    let os ← match ts with
      | some ts => ts.getElems.mapM fun t => elabTerm t none
      | none => pure #[]
    let g ← getMainGoal
    let os' ← match ← getGoal g with
      | some G => orcs G.args[G.args.size-3]!
      | none => pure #[]
    let gs ← go (os ++ os') g
    replaceMainGoal gs.toList

/-- `rc` inside `fix_enc`: the only questions are to the function itself. -/
elab "rc_self" : tactic => withMainContext do
  let g ← getMainGoal
  let some G ← getGoal g | throwError "no RC goal"
  let .lam n t b i := (← instantiateMVars G.args[G.args.size-3]!).headBeta | throwError "no function"
  let o ← mkAppM ``Orc.self #[.lam n t b.appArg! i]
  replaceMainGoal (← go #[o] g).toList

/-- `Computable f` for a definition without recursion: unfolds `f` once if needed and runs `rc`. -/
macro "comp" : tactic => `(tactic| (refine RC.plain ?_; rc))

/-- Unfolds the function of the goal `RC F I R f` by its equation. -/
elab "rc_unfold" : tactic => withMainContext do
  let g ← getMainGoal
  let some G ← getGoal g | throwError "no RC goal"
  let .lam n t b i := G.fn | throwError "no function"
  let b ← tidy b
  let run := b.isAppOfArity `LogicUnity.CrossRepo.RoadCrossRoot.Calc.Trial.run 3
  let b0 := b
  let b := if run then b.getAppArgs[1]!.consumeMData else b
  let .const f us := b.getAppFn | throwError "no constant"
  let some eq ← getUnfoldEqnFor? f (nonRec := true) | throwError "no equation"
  let _ := i; let _ := t; let _ := n
  let k ← congrBody g G fun x => do
    let bx := b.instantiate1 x
    let as := bx.getAppArgs
    let ar ← forallTelescope (← getConstInfo eq).type fun xs _ => return xs.size
    let mut p := mkAppN (.const eq us) as[0:ar]
    let ty ← inferType p
    let some (_,_,r) := ty.eq? | throwError "no equation {ty}"
    let mut r := r
    for a in as[ar:] do
      p ← mkCongrFun p a
      r := .app r a
    r := r.headBeta
    if run then
      let b0 := b0.instantiate1 x
      return (mkApp2 b0.appFn!.appFn! r b0.appArg!,← mkCongrFun (← mkCongrArg b0.appFn!.appFn! p) b0.appArg!)
    -- a function with more arguments than its equation
    return (r,p)
  replaceMainGoal [k]

/-- `rc_more hc`: further ways to show that a call goes to a smaller input, for types with their own sizes. -/
syntax "rc_more " ident : tactic
macro_rules | `(tactic| rc_more $_) => `(tactic| fail "rc_more")

/-- A call is allowed: from the case distinctions on the way. -/
macro "rc_guard" : tactic => `(tactic| (intro c hc; (try dsimp only); first | omega | (obtain ⟨_,_⟩ := id hc; simp_all <;> omega; done) | rc_more hc))

/-- `comp_rec μ`: recursion with the measure `μ` of the input. Goals that remain say that the calls have smaller measure. -/
macro "comp_lex " μ:term:max ν:term:max : tactic => `(tactic| (apply fix_lex; (case μ => exact $μ); (case ν => exact $ν); rc_unfold; rc_self <;> try rc_guard))
macro "comp_rec " μ:term : tactic => `(tactic| (apply fix_meas; (case μ => exact $μ); rc_unfold; rc_self <;> try rc_guard))

/-- The first of nested conditions. -/
macro "rc_lead " h:ident : tactic => `(tactic| first | exact $h | trivial | ((repeat (first | exact $h | replace $h := And.left $h)); done))
/-- The goals that `rc` leaves in a recursion relative to a function: a question to an argument is allowed, a question to the function itself goes to a smaller input. -/
macro "rc_side" : tactic => `(tactic| first
  | (intro d b hd hb; exact hb)
  | (intro d b hd hb; cases b <;> first | exact hb | exact hb.elim)
  | (intro d hd; exact hd)
  | (intro d hd; rc_lead hd)
  | (intro c hc; refine ⟨by (first | trivial | exact hc | (rc_lead hc)),?_,fun b h => h⟩; (try simp only [Sum.elim_inl,Sum.elim_inr]); (try dsimp only); clear * - hc; first | omega | (simp_all <;> omega; done) | rc_more hc))
macro "rel" : tactic => `(tactic| (rc <;> rc_side))
macro "rel_rec " μ:term : tactic => `(tactic| (apply fix_relM; (case μ => exact $μ); rc_unfold; rc <;> rc_side))
macro "rel_lex " μ:term:max ν:term:max : tactic => `(tactic| (apply fix_relL; (case μ => exact $μ); (case ν => exact $ν); rc_unfold; rc <;> rc_side))
/-- One function of a mutual recursion, inside `fix_two` or `fix_three`. -/
macro "rel_mut" : tactic => `(tactic| (rc_unfold; rc <;> rc_side))
end LogicUnity.CrossRepo.RoadCrossRoot.Comp.Tac
