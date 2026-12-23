import LogicUnity.CrossRepo.RoadCrossRootMainTrackPairStay
import LogicUnity.CrossRepo.RoadCrossRootMainStageThreePat
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let mods := [`LogicUnity.CrossRepo.RoadCrossRootMainTrackPair,`LogicUnity.CrossRepo.RoadCrossRootMainTrackPairBlock,
    `LogicUnity.CrossRepo.RoadCrossRootMainTrackPairStay,`LogicUnity.CrossRepo.RoadCrossRootMainStageThreePat]
  let mut n : Nat := 0
  let mut bad : Array Name := #[]
  let mut ax : Array Name := #[]
  for (c,_) in env.constants.map₁.toList do
    let some i := env.getModuleIdxFor? c | continue
    if mods.contains env.header.moduleNames[i.toNat]! then
      n := n+1
      for a in ← liftCoreM (collectAxioms c) do
        if !ax.contains a then ax := ax.push a
        if !([`propext,`Classical.choice,`Quot.sound].contains a) then bad := bad.push c
  logInfo m!"{n} declarations, axioms {ax}, others {bad}"
#print axioms LogicUnity.CrossRepo.MainTrack.Chain.rising_action
#print axioms LogicUnity.CrossRepo.MainTrack.Chain.one_mark_least
