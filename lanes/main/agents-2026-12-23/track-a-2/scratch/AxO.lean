import LogicUnity.CrossRepo.RoadCrossRootMainTrackOrdTests
open Lean in
run_cmd do
  let env ← getEnv
  let mut n : Nat := 0
  let mut bad : Array Name := #[]
  for (c,i) in env.constants.map₁.toList do
    if (`LogicUnity.CrossRepo.MainTrack).isPrefixOf c && !c.isInternal then
      n := n+1
      let a ← Elab.Command.liftCoreM (collectAxioms c)
      if a.any (fun x => x != ``propext && x != ``Classical.choice && x != ``Quot.sound) then bad := bad.push c
      let _ := i
  logInfo m!"{n} declarations, with other axioms: {bad}"
open Lean in
run_cmd do
  let env ← getEnv
  let mut n : Nat := 0
  let mut bad : Array Name := #[]
  for m in [`LogicUnity.CrossRepo.RoadCrossRootMainTrackOrd,`LogicUnity.CrossRepo.RoadCrossRootMainTrackOrdForms,
      `LogicUnity.CrossRepo.RoadCrossRootMainTrackOrdTests] do
    let some k := env.getModuleIdx? m | throwError "module missing"
    for c in env.header.moduleData[k.toNat]!.constNames do
      if !c.isInternal then
        n := n+1
        let a ← Elab.Command.liftCoreM (collectAxioms c)
        if a.any (fun x => x != ``propext && x != ``Classical.choice && x != ``Quot.sound) then bad := bad.push c
  logInfo m!"new modules: {n} declarations, with other axioms: {bad}"
