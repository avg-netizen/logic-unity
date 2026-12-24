import LogicUnity.CrossRepo.RoadCrossRootMainOrdParMain
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let mut n : Nat := 0
  let mut bad : Array (Name × Name) := #[]
  for (c, _) in env.constants.map₁.toList do
    if let some i := env.getModuleIdxFor? c then
      let m := toString env.header.moduleNames[i.toNat]!
      if ("LogicUnity.CrossRepo.RoadCrossRootMainOrdPar".isPrefixOf m) then
       if !c.isInternal then
        n := n + 1
        for a in ← liftCoreM (collectAxioms c) do
          unless a ∈ [``propext, ``Classical.choice, ``Quot.sound] do bad := bad.push (c, a)
  logInfo m!"{n} declarations, other axioms: {bad}"
open LogicUnity.CrossRepo.OrdPar
#print axioms pressB
#print axioms press_sol
#print axioms pullN
#print axioms ord_num
#print axioms isCpP
#print axioms isMin_ord
#print axioms min_std
#print axioms minP_iff
#print axioms below_minP
#print axioms solvP_iff
#print axioms solvP_same
#print axioms solsP_primrec
#print axioms solvP_primrec
#print axioms pullP_lt
#print axioms good_iff
#print axioms good_max
#print axioms good_club
#print axioms club_form
#print axioms club_max
