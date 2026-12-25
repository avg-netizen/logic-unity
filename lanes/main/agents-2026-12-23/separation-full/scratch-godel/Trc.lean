import LogicUnity.CrossRepo.RoadWeakBaseSepFGEnd
import LogicUnity.CrossRepo.RoadWeakBaseSepGSep
import LogicUnity.CrossRepo.RoadWeakBaseFiniteTerms
import LogicUnity.CrossRepo.RoadWeakBaseUnprovRest
/-! Modules (outside `RoadWeakBase*`) of the constants that a proof uses. -/
open Lean
partial def go (env : Environment) (st : List Name) (seen : NameSet) : NameSet := match st with
  | [] => seen
  | n :: r => if seen.contains n then go env r seen else match env.find? n with
    | none => go env r seen
    | some c => go env (c.getUsedConstantsAsSet.toList ++ r) (seen.insert n)
run_cmd do
  let env ← getEnv
  for n in [`LogicUnity.CrossRepo.WeakBase.Ftm.ftm_nat, `LogicUnity.CrossRepo.WeakBase.Unprov.between, `LogicUnity.CrossRepo.WeakBase.SepG.sep, `LogicUnity.CrossRepo.WeakBase.Gts.SepFG.full, `LogicUnity.CrossRepo.WeakBase.Gts.SepFG.tco_mo, `LogicUnity.CrossRepo.WeakBase.Gts.SepFG.tco_con, `LogicUnity.CrossRepo.WeakBase.Gts.SepF.con_of_mo] do
    let s := go env [n] {}
    let mut ms : NameSet := {}
    for c in s.toList do
      if let some i := env.getModuleIdxFor? c then
        let m := env.header.moduleNames[i.toNat]!
        if m.getRoot == `LogicUnity && !(m.toString.splitOn "RoadWeakBase").length > 1 then ms := ms.insert m
    Lean.logInfo m!"{n}: {ms.toList}"
