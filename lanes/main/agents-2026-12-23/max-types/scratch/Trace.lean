import LogicUnity.CrossRepo.RoadWeakBaseMaxTyTape
open Lean Elab Command
partial def deps (env : Environment) (todo : List Name) (seen : NameSet) : NameSet := match todo with
  | [] => seen
  | c :: t => if seen.contains c then deps env t seen else match env.find? c with
    | none => deps env t (seen.insert c)
    | some i => deps env ((i.type.getUsedConstants ++ (i.value? (allowOpaque := true)).elim #[] (·.getUsedConstants)).toList ++ t) (seen.insert c)
def show1 (n : Name) : CommandElabM Unit := do
  let env ← getEnv
  let m := (deps env [n] {}).toList.filterMap fun c => (env.getModuleIdxFor? c).map fun i => env.header.moduleNames[i.toNat]!
  let l := ((m.eraseDups.filter fun n => (`LogicUnity).isPrefixOf n).map toString).filter fun s => (s.splitOn "RoadWeakBase").length < 2
  logInfo m!"{n}: {l.length} project modules outside RoadWeakBase: {if l.length < 12 then l else l.take 12}"
#eval show CommandElabM Unit from do
  for n in [``LogicUnity.CrossRepo.WeakBase.MaxTy.kt_max, ``LogicUnity.CrossRepo.WeakBase.MaxTy.fu_max, ``LogicUnity.CrossRepo.WeakBase.MaxTy.fo_max, ``LogicUnity.CrossRepo.WeakBase.MaxTy.sw_max, ``LogicUnity.CrossRepo.WeakBase.MaxTy.nt_max, ``LogicUnity.CrossRepo.WeakBase.MaxTy.cod_max, ``LogicUnity.CrossRepo.WeakBase.MaxTy.rec_max, ``LogicUnity.CrossRepo.WeakBase.MaxTy.gf_max, ``LogicUnity.CrossRepo.WeakBase.Std.Mt.mo_type] do show1 n
