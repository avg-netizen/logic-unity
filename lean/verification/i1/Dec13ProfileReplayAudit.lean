import LogicUnity.Lanes.AstraA8.HistoryProfileTrim
import Lean

open LogicUnity.Lanes.AstraA8.Transform.History.Sparse
#check literal_profile
#check profile_prefix
#check profileTable_length
#check literal_M_trimmed
#check same_completed_suffix
#check trimmed_fixture

open Lean in
run_cmd do
  let env ← getEnv
  let wanted : Array String := #["LogicUnity.Lanes.AstraA8.HistorySparseProfiles",
    "LogicUnity.Lanes.AstraA8.HistoryProfileReplay",
    "LogicUnity.Lanes.AstraA8.HistoryProfileReplayExample",
    "LogicUnity.Lanes.AstraA8.HistoryProfileTrim"]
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
    logInfo m!"I1_PROFILE_REPLAY_AXIOMS {name}: {axioms}"
  unless modules.size == wanted.size && theorems > 0 do
    throwError "Incomplete profile replay audit"
  logInfo m!"I1_PROFILE_REPLAY_CHECKED {modules.size} {declarations.length} {theorems}"
