import LogicUnity.CrossRepo.RoadCrossRootMainTrackStatement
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
