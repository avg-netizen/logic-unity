import LogicUnity.Lanes.AstraA7.OrbitGenericTen
import LogicUnity.Lanes.AstraA7.OrbitRootedTwelve
import LogicUnity.Lanes.AstraA7.OrbitRootedRead
import Lean
open LogicUnity.Lanes.AstraA7.Resumption.Frames.Saved.Tower.Nest.Activation.Uniform.Two.Param.Orbit.Anchored
#check rooted_edges
#check reflect_root_stack
#check rooted_interval_world_replay
#check reattach_rooted_interval
#check projected_donor_frame
#check rooted_w12

open Lean in
run_cmd do
  let env ← getEnv
  let wanted : Array String := #[
    "LogicUnity.Lanes.AstraA7.OrbitGenericTen",
    "LogicUnity.Lanes.AstraA7.OrbitRootedStack",
    "LogicUnity.Lanes.AstraA7.OrbitRootStackWorld",
    "LogicUnity.Lanes.AstraA7.OrbitRootedIntervals",
    "LogicUnity.Lanes.AstraA7.OrbitNamedStopTransport",
    "LogicUnity.Lanes.AstraA7.OrbitRootedCapReplay",
    "LogicUnity.Lanes.AstraA7.OrbitRootDonorView",
    "LogicUnity.Lanes.AstraA7.OrbitRootDonor",
    "LogicUnity.Lanes.AstraA7.OrbitRootedRead",
    "LogicUnity.Lanes.AstraA7.OrbitRootedTwelve"]
  let owned := fun n : Name => wanted.contains n.toString
  let modules := env.header.moduleNames.filter owned
  let declarations := env.constants.toList.filter fun (name, _) =>
    match env.getModuleIdxFor? name with
    | some i => owned env.header.moduleNames[i]!
    | none => false
  let allowed : Array Name := #[``propext, ``Classical.choice, ``Quot.sound]
  let mut theorems : Nat := 0
  for (name, info) in declarations do
    if let .thmInfo _ := info then theorems := theorems+1
    let axioms ← collectAxioms name
    for ax in axioms do
      unless allowed.contains ax do
        throwError "Disallowed axiom {ax} in {name}"
    logInfo m!"I1_ROOTED_CAP_AXIOMS {name}: {axioms}"
  unless modules.size == wanted.size && theorems > 0 do
    throwError "Incomplete rooted cap audit"
  logInfo m!"I1_ROOTED_CAP_CHECKED {modules.size} {declarations.length} {theorems}"
