import LogicUnity.CrossRepo.RoadWeakBaseKpiFfm
/-! All constants that occur, transitively, in the statement or the proof of the given theorems; those declared in a module with `Gemini` or `Dot` at the beginning of a name component or anywhere in the last component. -/
open Lean

def has (s t : String) : Bool := (s.splitOn t).length > 1

partial def close (env : Environment) (todo : List Name) (seen : NameSet) : NameSet × Nat := Id.run do
  let mut todo := todo; let mut seen := seen; let mut missing := 0
  while true do
    match todo with
    | [] => break
    | c :: r =>
      todo := r
      if seen.contains c then continue
      seen := seen.insert c
      match env.checked.get.find? c with
      | none => missing := missing + 1
      | some i =>
        let mut us := i.type.getUsedConstants
        if let some v := i.value? (allowOpaque := true) then us := us ++ v.getUsedConstants
        match i with
        | .inductInfo v => us := us ++ v.ctors.toArray ++ v.all.toArray
        | .ctorInfo v => us := us.push v.induct
        | .recInfo v => us := us ++ v.all.toArray ++ (v.rules.map (·.ctor)).toArray ++ (v.rules.toArray.flatMap (·.rhs.getUsedConstants))
        | _ => pure ()
        for u in us do unless seen.contains u do todo := u :: todo
  return (seen, missing)

def report (root : Name) : CoreM Unit := do
  let env ← getEnv
  unless env.contains root do throwError "no constant {root}"
  let (s, miss) := close env [root] {}
  let mut mods : NameSet := {}
  let mut bad : Array (Name × Name) := #[]
  let mut own : Nat := 0
  for c in s.toList do
    if let some i := env.getModuleIdxFor? c then
      let m := env.header.moduleNames[i.toNat]!
      if m.getRoot == `LogicUnity || m.getRoot == `Alexander313 then own := own + 1; mods := mods.insert m
      if has m.toString "Gemini" || has m.toString "Dot" then bad := bad.push (c, m)
  logInfo m!"{root}: {s.size} constants, {miss} not found, {own} from {mods.size} project modules; declared in Gemini*/Dot* modules: {bad.size}\n{bad.toList}\nproject modules used: {mods.toList}"

run_cmd Lean.Elab.Command.liftCoreM do
  for r in [`LogicUnity.CrossRepo.WeakBase.Kpi.pi1_kt, `LogicUnity.CrossRepo.WeakBase.Kpi.pi1_cod, `LogicUnity.CrossRepo.WeakBase.Kpi.pi1_cov, `LogicUnity.CrossRepo.WeakBase.Kpi.cov_ffm_aca, `LogicUnity.CrossRepo.WeakBase.Kpi.kt_ffm_aca, `LogicUnity.CrossRepo.WeakBase.Kpi.pi1_ffm, `LogicUnity.CrossRepo.WeakBase.Kpi.cov_flm_aca, `LogicUnity.CrossRepo.WeakBase.Kpi.pi1_flm, `LogicUnity.CrossRepo.WeakBase.Kpi.ffm_of_cov, `LogicUnity.CrossRepo.WeakBase.Kpi.pi1_allKT, `LogicUnity.CrossRepo.WeakBase.Kpi.pi1_nat, `LogicUnity.CrossRepo.WeakBase.Kpi.pi1_iff, `LogicUnity.CrossRepo.WeakBase.Kpi.pi1_aca] do report r
-- control: the script finds such a module when one is used
run_cmd Lean.Elab.Command.liftCoreM do
  let env ← getEnv
  let ms := env.header.moduleNames.filter fun m => has m.toString "Gemini" || has m.toString "Dot"
  logInfo m!"imported Gemini*/Dot* modules: {ms.size}\n{ms.toList}"
  let some c := env.constants.map₁.toList.findSome? (fun (n, i) => match env.getModuleIdxFor? n with
    | some k => if has (env.header.moduleNames[k.toNat]!).toString "GeminiFiniteProof" && (i matches .thmInfo _) then some n else none
    | none => none) | throwError "no control"
  report c
