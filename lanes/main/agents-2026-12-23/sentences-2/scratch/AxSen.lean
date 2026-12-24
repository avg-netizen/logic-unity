import LogicUnity.CrossRepo.RoadWeakBaseSenClo
import LogicUnity.CrossRepo.RoadWeakBaseSenNam
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let mut n : Nat := 0
  let mut bad : Array (Name × Name) := #[]
  for (c, _) in env.constants.map₁.toList do
    if let some i := env.getModuleIdxFor? c then
      let m := toString env.header.moduleNames[i.toNat]!
      if ("LogicUnity.CrossRepo.RoadWeakBaseSen".isPrefixOf m) then
       if !c.isInternal then
        n := n + 1
        for a in ← liftCoreM (collectAxioms c) do
          unless a ∈ [``propext, ``Classical.choice, ``Quot.sound] do bad := bad.push (c, a)
  logInfo m!"{n} declarations, other axioms: {bad}"
open LogicUnity.CrossRepo.WeakBase LogicUnity.CrossRepo.WeakBase.Syn
#print axioms few
#print axioms full_prv
#print axioms leastB_class
#print axioms lea_prv
#print axioms cmp_prv
#print axioms mul_prv
#print axioms is2_iff
#print axioms is2_isig
#print axioms lea_prv_bs2
#print axioms bs2_prv_lea
#print axioms isig_prv
#print axioms is2_prv_isig
#print axioms cmp_prv_is2
#print axioms is2_prv_cmp
#print axioms mul_prv_aca
#print axioms aca_prv_mul
