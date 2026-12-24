import LogicUnity.CrossRepo.RoadCrossRootMainCoitMnyPlainProof
import LogicUnity.CrossRepo.RoadCrossRootMainCoitBndPlain
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let mut n : Nat := 0
  let mut bad : Array (Name × Name) := #[]
  for (c, _) in env.constants.map₁.toList do
    if let some i := env.getModuleIdxFor? c then
      let m := toString env.header.moduleNames[i.toNat]!
      if ("LogicUnity.CrossRepo.RoadCrossRootMainCoitMny".isPrefixOf m) then
       if !c.isInternal then
        n := n + 1
        for a in ← liftCoreM (collectAxioms c) do
          unless a ∈ [``propext, ``Classical.choice, ``Quot.sound] do bad := bad.push (c, a)
  logInfo m!"{n} declarations, other axioms: {bad}"
open LogicUnity.CrossRepo.MainCoitPart.Mny LogicUnity.CrossRepo.PlainMeas
#print axioms disagree_bound
#print axioms fn_mem
#print axioms exists_enum
#print axioms hull_level
#print axioms hull_sol
#print axioms hull_list
#print axioms seq_cover
#print axioms seq_step
#print axioms disagree_plus
#print axioms disagree_card
#print axioms disagree_cof
#print axioms LogicUnity.CrossRepo.MainCoitPart.Mny.disagree_full
#print axioms plus_full
#print axioms family_inj
#print axioms plus_exists
#print axioms disagree_plus_l
#print axioms disagree_kappa
#print axioms relations_enough
#print axioms family_bound
#print axioms LogicUnity.CrossRepo.PlainMeas.disagree_full
#check @disagree_plus
#check @disagree_card
#print axioms plus_same
#print axioms subsets_card
#print axioms LogicUnity.CrossRepo.MainCoitPart.Mny.family_card
#print axioms LogicUnity.CrossRepo.PlainMeas.family_card
