import LogicUnity.CrossRepo.RoadCrossRootMainOpen
open Lean Elab Command
def ns := `LogicUnity.CrossRepo.RoadCrossRoot.Open
run_cmd do
  let env ← getEnv
  let mut n : Nat := 0
  let mut bad : Array (Name × Name) := #[]
  let l := env.constants.map₁.fold (fun a k c => if ns.isPrefixOf k && !k.isInternal then (match c with | .thmInfo _ => a.push k | .defnInfo _ => a.push k | _ => a) else a) #[]
  for k in l do
    let ax ← liftCoreM (collectAxioms k)
    n := n+1
    for a in ax do unless a ∈ [``propext,``Classical.choice,``Quot.sound] do bad := bad.push (k,a)
  logInfo m!"{n} declarations, others: {bad}"
