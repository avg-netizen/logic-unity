import LogicUnity.CrossRepo.RoadCrossRootMainOrder
open Lean
run_cmd do
  let env ← getEnv
  let mut n : Nat := 0; let mut bad : Array (Name × Name) := #[]
  let some ix := env.getModuleIdx? `LogicUnity.CrossRepo.RoadCrossRootMainOrder | throwError "no module"
  let mut ths : Nat := 0
  for (c,i) in env.constants.toList.filterMap fun (c,i) => if env.getModuleIdxFor? c == some ix then some (c,i) else none do
    n := n+1
    if i matches .thmInfo _ then if !c.isInternal then ths := ths+1
    for a in (← Elab.Command.liftCoreM (collectAxioms c)) do
      unless a ∈ [``propext,``Classical.choice,``Quot.sound] do bad := bad.push (c,a)
  logInfo (toString n ++ " constants, " ++ toString ths ++ " theorems; other axioms: " ++ toString bad)
