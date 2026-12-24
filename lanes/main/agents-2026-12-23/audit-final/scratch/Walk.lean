import RoadWeakBaseMain
/-! The reading list: all constants of the project that the statement of a theorem depends on. Definitions are opened, theorems inside definitions (`X_ex.choose`) count with their statement only. -/
open Lean Meta Elab Command
def proj (env : Environment) (n : Name) : Bool := match env.getModuleIdxFor? n with
  | some i => (`LogicUnity).isPrefixOf env.header.moduleNames[i.toNat]! || env.header.moduleNames[i.toNat]! == `RoadWeakBaseMain
  | none => true
partial def walk (env : Environment) (stop : NameSet) (n : Name) : StateM (NameSet × Array Name) Unit := do
  if (← get).1.contains n || stop.contains n || !proj env n then return
  modify fun s => (s.1.insert n, s.2)
  let some ci := env.find? n | return
  let mut cs := ci.type.getUsedConstants
  match ci with
  | .defnInfo d => cs := cs ++ d.value.getUsedConstants
  | .opaqueInfo d => cs := cs ++ d.value.getUsedConstants
  | .inductInfo d => for c in d.ctors do cs := cs ++ ((env.find? c).map (·.type.getUsedConstants)).getD #[]
  | .ctorInfo d => cs := cs.push d.induct
  | .recInfo d => cs := cs ++ d.all.toArray
  | _ => pure ()
  for c in cs do walk env stop c
  modify fun s => (s.1, s.2.push n)
def report (tag : String) (root : Name) (stop : List Name) : CommandElabM Unit := do
  let env ← getEnv
  let some ci := env.find? root | throwError "no {root}"
  let (_, s) := (ci.type.getUsedConstants.forM (walk env (stop.foldl (·.insert ·) {}))).run ({}, #[])
  for n in s.2 do
    let some ci := env.find? n | continue
    let k := match ci with | .thmInfo _ => "thm" | .defnInfo _ => "def" | .inductInfo _ => "ind" | .ctorInfo _ => "ctor" | .recInfo _ => "rec" | _ => "other"
    let m := match env.getModuleIdxFor? n with | some i => env.header.moduleNames[i.toNat]! | none => `here
    let r ← liftCoreM (findDeclarationRanges? n)
    let isP ← liftTermElabM (do isProp ci.type)
    let (a, b) := match r with | some r => (r.range.pos.line, r.range.endPos.line) | none => (0, 0)
    IO.println s!"{tag}\t{k}\t{isP}\t{m}\t{a}\t{b}\t{n}"
open LogicUnity.CrossRepo.WeakBase in
run_cmd report "M" ``Uni.rca_main [``Uni.ktSent, ``Uni.linSent, ``Uni.codSent]
open LogicUnity.CrossRepo.WeakBase in
run_cmd report "N" ``Std.nat_main [``Tr, ``Emb, ``Cod, ``cLt]
#print axioms LogicUnity.CrossRepo.WeakBase.Uni.rca_main
#print axioms LogicUnity.CrossRepo.WeakBase.Std.nat_main
#print axioms LogicUnity.CrossRepo.WeakBase.Std.nat_true
open LogicUnity.CrossRepo.WeakBase in
run_cmd do
  let env ← getEnv
  let cnt (r : Name) (stop : List Name) : Array Name := match env.find? r with
    | some ci => ((ci.type.getUsedConstants.forM (walk env (stop.foldl (fun s n => s.insert n) {}))).run ({}, #[])).2.2
    | none => #[]
  let cut := [``Uni.ktSent, ``Uni.linSent, ``Uni.codSent]
  let a := cnt ``Uni.rca_main cut
  IO.println s!"COUNT rca_main cut at the three sentences: {a.size}"
  IO.println s!"COUNT rca_main, nothing cut: {(cnt ``Uni.rca_main []).size}"
  for t in [``Uni.tru_codSent, ``Uni.tru_ktSent, ``Uni.tru_linSent] do
    IO.println s!"MORE {t}: {(cnt t cut).filter fun n => !a.contains n && !n.isInternal}"
