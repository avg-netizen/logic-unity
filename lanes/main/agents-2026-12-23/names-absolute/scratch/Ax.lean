import LogicUnity.CrossRepo.RoadCrossRootMainMeasAbsRefl
import LogicUnity.CrossRepo.RoadCrossRootMainMeasAbsSet
import LogicUnity.CrossRepo.RoadCrossRootMainMeasAbsRank
open Lean in
run_meta do
  let env ← getEnv
  let mods : List Name := [`LogicUnity.CrossRepo.RoadCrossRootMainMeasAbsRefl, `LogicUnity.CrossRepo.RoadCrossRootMainMeasAbsSet, `LogicUnity.CrossRepo.RoadCrossRootMainMeasAbsRank]
  let mut n : Nat := 0
  for m in mods do
    let some i := env.getModuleIdx? m | throwError "no module"
    for c in (env.header.moduleData[i.toNat]!).constNames do
      let ax ← Lean.collectAxioms c
      n := n + 1
      for a in ax do
        unless a == ``propext || a == ``Classical.choice || a == ``Quot.sound do logError m!"{c}: {a}"
  logInfo m!"{n} declarations; an error is shown for any other axiom than propext, Classical.choice, Quot.sound"
open LogicUnity.CrossRepo.MainMeas
#check @Absolute.reflect
#check @no_absolute_below
#check @gap_fails
#check @gap_fails_zero
#check @gap_fails_linear
#check @borel_one_set
#check @absolute_of_glue
#check @absolute_of_point
#check @absolute_of_chain
#check @coded
#check @absolute_iff_code
#check @Canon.add
#check @exists_canon_sq
#check @absolute_of_few_sq
#check @exists_rank_no_function
