import LogicUnity.CrossRepo.RoadCrossRootOpsCountFive
open Lean Elab Command
run_cmd do
  let env ← getEnv
  for m in [`LogicUnity.CrossRepo.RoadCrossRootOpsCountFive] do
    let mut n : Nat := 0
    let some i := env.getModuleIdx? m | throwError "no module"
    for c in env.header.moduleData[i]!.constNames do
      n := n+1
      for a in ← liftCoreM (collectAxioms c) do
        unless a ∈ [``propext,``Classical.choice,``Quot.sound] do logError m!"{c}: {a}"
    logInfo m!"{m}: {n} constants, only the three axioms unless an error is shown"
open LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen
#check @Count.Tr.five
#check @Count.tree_five
#check @Count.gap_iff
#check @Count.blo_five
#check @Count.trans_in
#check @Count.class_closed5
#check @Count.ans5_open
#check @Count.first_limit
#check @Count.safe_all4
#check @Count.safe_step
#check @Count.comp_trans
#print axioms Count.tree_five
#print axioms Count.trans_in
#print axioms Count.class_closed5
#print axioms Count.first_limit
#print axioms Count.safe_all4
#print axioms Count.safe_step
#print axioms Count.comp_trans
