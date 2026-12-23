import LogicUnity.CrossRepo.RoadCrossRootMain
import LogicUnity.CrossRepo.RoadCrossRootWqoEgap
import LogicUnity.CrossRepo.RoadCrossRootWqoEex
import LogicUnity.CrossRepo.RoadCrossRootOpsCountLoose
open Lean Elab Command
def ns := `LogicUnity.CrossRepo.RoadCrossRoot.Main
run_cmd do
  let env ← getEnv
  let mut n : Nat := 0
  let mut bad : Array (Name × Name) := #[]
  let mut l := env.constants.map₁.fold (fun a k c => if ns.isPrefixOf k && !k.isInternal then (match c with | .thmInfo _ => a.push k | _ => a) else a) #[]
  l := l.push `LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.fix_between
  for k in l do
    let ax ← liftCoreM (collectAxioms k)
    n := n+1
    for a in ax do unless a ∈ [``propext,``Classical.choice,``Quot.sound] do bad := bad.push (k,a)
  logInfo m!"{n} theorems, others: {bad}"
