import LogicUnity.CrossRepo.RoadMixedFastTape
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let mut n : Nat := 0
  let mut bad : Array (Name × Name) := #[]
  for (c, _) in env.constants.map₁.toList do
    if let some i := env.getModuleIdxFor? c then
      let m := toString env.header.moduleNames[i.toNat]!
      if "LogicUnity.CrossRepo.RoadMixedFast".isPrefixOf m then
       if !c.isInternal then
        n := n + 1
        for a in ← liftCoreM (collectAxioms c) do
          unless a ∈ [``propext, ``Classical.choice, ``Quot.sound] do bad := bad.push (c, a)
  logInfo m!"{n} declarations, other axioms: {bad}"
open LogicUnity.CrossRepo.RoadMixedFast
#print axioms eps_base
#print axioms decodeFast_eq
#print axioms decodeFast_cost
#print axioms readF_eq
#print axioms readF_cost
#print axioms exprF_eq
#print axioms exprF_cost
#print axioms tidyF_eq
#print axioms printF_eq
#print axioms rewriteFast_eq
#print axioms rewriteFast_cost
#print axioms compareFast_eq
#print axioms compareFast_cost
#print axioms canonQi_eq
#print axioms canonQi_cost
#print axioms cmpQi_eq
#print axioms cmpQi_cost
#check @decodeFast_eq
#check @decodeFast_cost
#check @exprF_cost
#check @rewriteFast_eq
#check @rewriteFast_cost
#check @compareFast_eq
#check @compareFast_cost
#check @canonQi_cost
#check @cmpQi_cost
/-- The hypotheses are satisfied: the epsilon step, and an accepted tape. -/
example : Base (LogicUnity.CrossRepo.PointerCover.Stack.Mixed.Parse.extendBase (LogicUnity.CrossRepo.BOPath.Above.Product.epsStep 5)) := base_ext eps_base
