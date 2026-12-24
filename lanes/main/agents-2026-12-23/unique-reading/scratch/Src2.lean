import LogicUnity.CrossRepo.RoadWeakBaseUrdCode
open Lean Elab Command
/-- The modules whose declarations the proof of a constant uses. -/
partial def deps (env : Environment) (todo : List Name) (seen : NameSet) : NameSet := match todo with
  | [] => seen
  | c :: t => if seen.contains c then deps env t seen else match env.find? c with
    | none => deps env t (seen.insert c)
    | some i => deps env ((i.type.getUsedConstants ++ (i.value? (allowOpaque := true)).elim #[] (·.getUsedConstants)).toList ++ t) (seen.insert c)
#eval show CommandElabM Unit from do
  let env ← getEnv
  let s := deps env [``LogicUnity.CrossRepo.WeakBase.Urd.cod_print, ``LogicUnity.CrossRepo.WeakBase.Urd.unique_reading] {}
  let m := s.toList.filterMap fun c => (env.getModuleIdxFor? c).map fun i => env.header.moduleNames[i.toNat]!
  let l := (m.eraseDups.filter fun n => (`LogicUnity).isPrefixOf n).map toString
  logInfo m!"{l.length} modules of the project: {l}"
  logInfo m!"constants with 'rank' or 'Ordinal' in the name: {(s.toList.filter fun c => (c.toString.splitOn "ank").length > 1 || (c.toString.splitOn "rdinal").length > 1)}"
