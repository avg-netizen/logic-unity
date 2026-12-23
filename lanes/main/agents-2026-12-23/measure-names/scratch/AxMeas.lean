import MainMeasCount
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let mut n : Nat := 0
  let mut bad : Array (Name × Name) := #[]
  for (c, _) in env.constants.map₁.toList do
    if (`LogicUnity.CrossRepo.MainMeas).isPrefixOf c && !c.isInternal then
      n := n + 1
      let ax ← liftCoreM (collectAxioms c)
      for a in ax do
        unless a ∈ [``propext, ``Classical.choice, ``Quot.sound] do bad := bad.push (c, a)
  logInfo m!"{n} declarations, other axioms: {bad}"
open LogicUnity.CrossRepo.MainMeas
#print axioms same_iff
#print axioms predEquiv
#print axioms below_iff
#print axioms no_trace
#print axioms greatest_iff
#print axioms exists_order
#print axioms pointwise_least_iff
#print axioms common_name_card
#print axioms no_absolute_name
#print axioms no_absolute_name_linear
#print axioms rank_le_iff
#print axioms const_le_rank_iff
#print axioms const_le_height_iff
#print axioms rankIso
#print axioms card_pred_le
#print axioms rank_lt
