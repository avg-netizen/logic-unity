import MainMeasExpComp
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let mut n : Nat := 0
  let mut bad : Array (Name × Name) := #[]
  for (c, _) in env.constants.map₁.toList do
    if let some i := env.getModuleIdxFor? c then
      if (`MainMeasExp).isPrefixOf env.header.moduleNames[i.toNat]! || "MainMeasExp".isPrefixOf (toString env.header.moduleNames[i.toNat]!) then
       if !c.isInternal then
        n := n + 1
        for a in ← liftCoreM (collectAxioms c) do
          unless a ∈ [``propext, ``Classical.choice, ``Quot.sound] do bad := bad.push (c, a)
  logInfo m!"{n} declarations, other axioms: {bad}"
open LogicUnity.CrossRepo.MainMeasExp
#print axioms low_pow
#print axioms ind_iff
#print axioms sum_lt
#print axioms sum_eq
#print axioms mul_catch
#print axioms mul_lead
#print axioms mul_min
#print axioms meet
#print axioms least_unique
#print axioms least_full
#print axioms least_mul
#print axioms mul_order_needed
#print axioms order_needed
#print axioms tab_mul
#print axioms same_map
#print axioms alk_ren
#print axioms alk_orders
#print axioms alk_infinite
#print axioms lower
#print axioms lower_nat
#print axioms minimal_finite'
#print axioms exists_first
#print axioms least_agree
#print axioms least_nat
#print axioms plain_nat
#print axioms least_names
#print axioms greedy
#print axioms least_places
#print axioms no_reach
#print axioms patx_code
#print axioms occ_iff
#print axioms occ_infinite
#print axioms occFin_iff
#print axioms minCop_iff
#print axioms leastOf_iff
#print axioms leastOf_full
#print axioms cmpName_iff
#print axioms occ_primrec
#print axioms occFin_primrec
#print axioms minCop_primrec
#print axioms leastOf_primrec
#print axioms cmpName_primrec
#print axioms ty_full
#print axioms in_closed
#print axioms rigid
#print axioms closure_least
#print axioms reach
#print axioms below_closed
#print axioms clo_primrec
#print axioms tyN_primrec
#print axioms tyN_eq
#print axioms tyN_full
#print axioms tyN_least
#print axioms closings_spec
#print axioms closings_primrec
#print axioms isFull_iff
#print axioms isFull_primrec
#print axioms recover_facts
#print axioms bounded_facts
