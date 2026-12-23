import LogicUnity.CrossRepo.RoadCrossRootMainComp
import LogicUnity.CrossRepo.RoadCrossRootWqoOpen
open Lean Elab Command
run_cmd do
  let env ← getEnv
  for ns in [`LogicUnity.CrossRepo.RoadCrossRoot.Comp,`LogicUnity.CrossRepo.RoadCrossRoot.Open] do
    let l := env.constants.map₁.fold (fun a k c => if ns.isPrefixOf k && !k.isInternal then (match c with | .thmInfo _ => a.push k | .defnInfo _ => a.push k | _ => a) else a) #[]
    let mut n : Nat := 0
    let mut bad : Array (Name × Name) := #[]
    for k in l do
      let ax ← liftCoreM (collectAxioms k)
      n := n+1
      for a in ax do unless a ∈ [``propext,``Classical.choice,``Quot.sound] do bad := bad.push (k,a)
    logInfo m!"{ns}: {n} declarations, others: {bad}"
open LogicUnity.CrossRepo.RoadCrossRoot
#check @Comp.names_named
#check @Comp.names_ordK
#check @Comp.names_right
#check @Comp.depth_ranked
#print axioms Comp.names_named
#print axioms Comp.names_ordK
#print axioms Comp.depth_ranked
#print axioms Comp.ordC_test
#print axioms Comp.treeBase_computable
#print axioms Comp.runP_partrec
