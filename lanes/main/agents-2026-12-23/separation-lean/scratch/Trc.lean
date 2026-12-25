import RoadWeakBaseSepMain
import LogicUnity.CrossRepo.RoadWeakBaseFiniteTerms
/-! Modules (outside `RoadWeakBase*`) of the constants that a proof uses. -/
open Lean
partial def go (env : Environment) (st : List Name) (seen : NameSet) : NameSet := match st with
  | [] => seen
  | n :: r => if seen.contains n then go env r seen else match env.find? n with
    | none => go env r seen
    | some c => go env (c.getUsedConstantsAsSet.toList ++ r) (seen.insert n)
run_cmd do
  let env ← getEnv
  for n in [`LogicUnity.CrossRepo.WeakBase.Uni.nzer_consistent, `LogicUnity.CrossRepo.WeakBase.Sep.sep_all, `LogicUnity.CrossRepo.WeakBase.Sep.next_not] do
    let s := go env [n] {}
    let mut ms : NameSet := {}
    for c in s.toList do
      if let some i := env.getModuleIdxFor? c then
        let m := env.header.moduleNames[i.toNat]!
        if m.getRoot == `LogicUnity && !(m.toString.splitOn "RoadWeakBase").length > 1 then ms := ms.insert m
    Lean.logInfo m!"{n}: {ms.toList}"
