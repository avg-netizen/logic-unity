import LogicUnity.CrossRepo.RoadWeakBaseKpiNat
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

def lastS : Name → String | .str _ s => s | _ => ""

def report (gem : Std.HashSet String) (root : Name) : CoreM Unit := do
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
      if gem.contains (lastS m) || has m.toString "Gemini" || has m.toString "Dot" then bad := bad.push (c, m)
  logInfo m!"{root}: {s.size} constants, {miss} not found, {own} from {mods.size} project modules; declared in modules of the list or Gemini*/Dot*: {bad.size}, modules {(bad.foldl (fun (s : NameSet) x => s.insert x.2) {}).toList}\nproject modules used: {mods.toList}"

run_cmd Lean.Elab.Command.liftCoreM do
  let gem := (← IO.FS.lines "gem-list.txt").foldl (fun (s : Std.HashSet String) l => s.insert l.trimAscii.toString) {}
  let ms := (← getEnv).header.moduleNames.filter fun m => gem.contains (lastS m)
  logInfo m!"list: {gem.size} names; {ms.size} of them are imported here"
  for s in [`kt_true, `cod_true, `cov_true, `ffm_true, `flm_true, `pi1_kt, `pi1_cod, `pi1_cov, `cov_ffm_aca, `kt_ffm_aca, `pi1_ffm, `cov_flm_aca, `pi1_flm, `pi1_nat, `pi1_iff, `pi1_aca, `ffm_of_cov, `pi1_allKT] do
    report gem (`LogicUnity.CrossRepo.WeakBase.Kpi ++ s)
  -- controls: the older proofs on ℕ
  report gem `LogicUnity.CrossRepo.WeakBase.Fnf.ffmArSent_nat
  report gem `LogicUnity.CrossRepo.WeakBase.Fnl.flmArSent_nat
