import LogicUnity.CrossRepo.RoadCrossRootOpsCountMap
open Lean Elab Command
run_cmd do
  let env ← getEnv
  for m in [`LogicUnity.CrossRepo.RoadCrossRootOpsCountMap] do
    let mut n : Nat := 0
    let some i := env.getModuleIdx? m | throwError "no module"
    for c in env.header.moduleData[i]!.constNames do
      n := n+1
      for a in ← liftCoreM (collectAxioms c) do
        unless a ∈ [``propext,``Classical.choice,``Quot.sound] do logError m!"{c}: {a}"
    logInfo m!"{m}: {n} constants, only the three axioms unless an error is shown"
open LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen
#check @Count.class_map
#check @Count.sep_spec
#check @Count.regions
#check @Count.region_occurs
#check @Count.region_rows
#check @Count.union_c
#check @Count.union_a
#check @Count.tree_least
#check @Count.diff_small
#check @Count.has_inj
#print axioms Count.class_map
#print axioms Count.region_occurs
