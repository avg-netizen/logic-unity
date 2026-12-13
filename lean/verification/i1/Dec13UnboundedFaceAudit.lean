import LogicUnity.Lanes.AstraA8.HistoryUnboundedExample
import LogicUnity.Lanes.AstraA8.HistoryProfileFacesExample
import Lean

open LogicUnity.Lanes.AstraA8.Transform.History.Sparse
#check Unbounded.arbitrary_clean_ranked_iff
#check Unbounded.Example.two_fresh
#check literal_old_face
#check strict_old_donor
#check literal_packet_cuts
#check literal_packet_predecessors

open Lean in
run_cmd do
  let env ← getEnv
  let wanted : Array String := #["LogicUnity.Lanes.AstraA8.Terminal",
    "LogicUnity.Lanes.AstraA8.HistoryUnboundedAction",
    "LogicUnity.Lanes.AstraA8.HistoryUnboundedSimple",
    "LogicUnity.Lanes.AstraA8.HistoryUnboundedBudget",
    "LogicUnity.Lanes.AstraA8.HistoryUnboundedDescent",
    "LogicUnity.Lanes.AstraA8.HistoryUnboundedClosure",
    "LogicUnity.Lanes.AstraA8.HistoryUnboundedWide",
    "LogicUnity.Lanes.AstraA8.HistoryUnboundedExample",
    "LogicUnity.Lanes.AstraA8.HistoryProfileFaces",
    "LogicUnity.Lanes.AstraA8.HistoryProfileFacesExample"]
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
    logInfo m!"I1_UNBOUNDED_FACES_AXIOMS {name}: {axioms}"
  unless modules.size == wanted.size && theorems > 0 do
    throwError "Incomplete unbounded-frontier audit"
  logInfo m!"I1_UNBOUNDED_FACES_CHECKED {modules.size} {declarations.length} {theorems}"
