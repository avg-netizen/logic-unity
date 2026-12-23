import LogicUnity.CrossRepo.RoadCrossRootOpsCountClosed
import LogicUnity.CrossRepo.RoadCrossRootOpsCountNine
open Lean Elab Command
run_cmd do
  let env ← getEnv
  for m in [`LogicUnity.CrossRepo.RoadCrossRootOpsCountClosed,`LogicUnity.CrossRepo.RoadCrossRootOpsCountNine] do
    let mut n : Nat := 0
    let some i := env.getModuleIdx? m | throwError "no module"
    for c in env.header.moduleData[i]!.constNames do
      n := n+1
      for a in ← liftCoreM (collectAxioms c) do
        unless a ∈ [``propext,``Classical.choice,``Quot.sound] do logError m!"{c}: {a}"
    logInfo m!"{m}: {n} constants, only the three axioms unless an error is shown"
open LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen
#check @Count.gen_iff
#check @Count.class_closed
#check @Count.call_iff
#check @Count.call_iff_k
#check @Count.cone_parts
#check @Count.parts_in
#check @Count.sum_in
#check @Count.call_out
#check @Count.call_tree
#check @Count.call_mid
#check @Count.safe_largest
#check @Count.safe_iff
#check @Count.safe_all
#check @Count.safe_tree
#check @Count.safe_clear
#check @Count.safe_cone
#check @Count.nine_out
#print axioms Count.class_closed
#print axioms Count.nine_out
#eval [Count.Cla.tree,.ordZ,.ordP,.ordW,.ordK,.ordC,.ordA].map fun c => [Count.Op.del,.succ,.trans,.limit,.first,.comp,.sum,.parts].map (Count.ans c)
#eval Count.nine.map fun H => decide (H ∈ Count.loose6 ++ Count.loose10 ++ Count.loose17)
#eval Count.nine.map fun H => decide (H ∈ Count.three.map (·.1))
#eval (decide Count.nine.Nodup, decide (Count.midP = mixP), Count.treeP.length, Count.treeQ.length, Count.farP.length, Count.farQ.length, Count.midP.length,Count.midQ.length,Count.compP.length)
