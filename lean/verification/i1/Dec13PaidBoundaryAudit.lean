import LogicUnity.Lanes.AstraA8.HistoryPaidBoundary
import LogicUnity.Lanes.AstraA8.HistoryExamples
import Lean

open LogicUnity.CrossRepo.RawAffineTransient
open LogicUnity.Lanes.AstraA8.Transform.History
#check Obstruction.sequential_iff_world
#check Obstruction.escalate_boundary

namespace LogicUnity.Lanes.AstraA8.Transform.History

/-- The intermediate cut can be required by both the horizon and the
receiving block itself. This is a ranked control, not a bad obstruction. -/
theorem staged_receiver_control :
    SequentialReceivers [4,3] W₆ call ∧
    ¬ReceiverCertificates [4,3] W₆ call ∧ ¬Horizon [6,4,3] call := by
  refine ⟨sequential_of_world ?_,?_,by unfold Horizon;decide⟩
  · change Real [6,5,4,3] W₆
    exact unsaved.2.2.2.2.2.2.1
  intro b
  exact (by
    change ¬Clear [4,3] 6 (W₆.drop (6-1))
    unfold Clear
    decide : ¬Clear [4,3] (receiving call) (W₆.drop (receiving call-1))) b.1.1

#print axioms staged_receiver_control
end LogicUnity.Lanes.AstraA8.Transform.History

open Lean in
run_cmd do
  let env ← getEnv
  let wanted : Array String := #["LogicUnity.Lanes.AstraA8.HistoryAction",
    "LogicUnity.Lanes.AstraA8.HistoryDescent", "LogicUnity.Lanes.AstraA8.HistoryPaidDescent",
    "LogicUnity.Lanes.AstraA8.HistoryReceiverStages", "LogicUnity.Lanes.AstraA8.HistoryPaidBoundary"]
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
    logInfo m!"I1_PAID_BOUNDARY_AXIOMS {name}: {axioms}"
  unless modules.size == wanted.size && theorems > 0 do
    throwError "Incomplete paid-boundary audit"
  logInfo m!"I1_PAID_BOUNDARY_CHECKED {modules.size} {declarations.length} {theorems}"
