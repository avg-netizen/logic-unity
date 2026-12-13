import LogicUnity.Lanes.AstraA7.OrbitExcessReady
import Lean
open LogicUnity.Lanes.AstraA7.Resumption.Frames.Saved.Tower.Nest.Activation.Uniform.Two.Param.Orbit.Anchored
#check columns_image
#check rooted_column_replay
#check balanced_ribbon_allows
#check prepared_columns
#check excess_ready

open Lean in
run_cmd do
  let env ← getEnv
  let wanted : Array String := #[
    "LogicUnity.Lanes.AstraA7.OrbitRootedTwelve",
    "LogicUnity.Lanes.AstraA7.OrbitRootDonorView",
    "LogicUnity.Lanes.AstraA7.OrbitColumnRibbon",
    "LogicUnity.Lanes.AstraA7.OrbitRootEdgeMap",
    "LogicUnity.Lanes.AstraA7.OrbitColumnReplay",
    "LogicUnity.Lanes.AstraA7.OrbitBalancedRibbon",
    "LogicUnity.Lanes.AstraA7.OrbitPreparedColumns",
    "LogicUnity.Lanes.AstraA7.OrbitExcessBlock",
    "LogicUnity.Lanes.AstraA7.OrbitExcessReady"]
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
    logInfo m!"I1_NATIVE_COLUMNS_AXIOMS {name}: {axioms}"
  unless modules.size == wanted.size && theorems > 0 do
    throwError "Incomplete uniform columns audit"
  logInfo m!"I1_NATIVE_COLUMNS_CHECKED {modules.size} {declarations.length} {theorems}"
