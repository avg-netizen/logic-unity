import MainMeasTwoUlt
import MainMeasTwoAbs
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let mut n : Nat := 0
  let mut bad : Array (Name × Name) := #[]
  for (c, _) in env.constants.map₁.toList do
    if let some i := env.getModuleIdxFor? c then
      if (`MainMeasTwoUlt == env.header.moduleNames[i.toNat]! || `MainMeasTwoRank == env.header.moduleNames[i.toNat]!
          || `MainMeasTwoAbs == env.header.moduleNames[i.toNat]!) && !c.isInternal then
        n := n + 1
        for a in ← liftCoreM (collectAxioms c) do
          unless a ∈ [``propext, ``Classical.choice, ``Quot.sound] do bad := bad.push (c, a)
  logInfo m!"{n} declarations, other axioms: {bad}"
open LogicUnity.CrossRepo.MainMeas
#print axioms class_normal_iff
#print axioms mitchell_iff_mem
#print axioms canon_rank
#print axioms canon_succ
#print axioms absolute_iff_compatible
#print axioms absolute_of_set
#print axioms absolute_iff_rank
#print axioms absolute_of_few
#print axioms no_absolute_of_rank
#print axioms no_absolute_high
