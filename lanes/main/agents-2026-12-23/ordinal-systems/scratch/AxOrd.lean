import LogicUnity.CrossRepo.RoadCrossRootMainOrdSysProg
import LogicUnity.CrossRepo.RoadCrossRootMainOrdSysDefin
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let mut n : Nat := 0
  let mut bad : Array (Name × Name) := #[]
  for (c, _) in env.constants.map₁.toList do
    if let some i := env.getModuleIdxFor? c then
      let m := toString env.header.moduleNames[i.toNat]!
      if ("LogicUnity.CrossRepo.RoadCrossRootMainOrdSys".isPrefixOf m) then
       if !c.isInternal then
        n := n + 1
        for a in ← liftCoreM (collectAxioms c) do
          unless a ∈ [``propext, ``Classical.choice, ``Quot.sound] do bad := bad.push (c, a)
  logInfo m!"{n} declarations, other axioms: {bad}"
open LogicUnity.CrossRepo.OrdSys
#print axioms press
#print axioms cmp_ord
#print axioms ord_mul
#print axioms ord_onto
#print axioms cop_ord
#print axioms solv_calc
#print axioms pull_down
#print axioms minSol_iff
#print axioms below_min
#print axioms solv_iff
#print axioms sols_primrec
#print axioms solv_primrec
#print axioms bound_sharp
#print axioms no_least
#print axioms nat_iff
#print axioms mult_iff
#print axioms mul_def
