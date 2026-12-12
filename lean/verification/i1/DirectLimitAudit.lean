import LogicUnity.CrossRepo.WindowOrderType

/-! Focused audit of the exact I-1 direct-limit rank criterion. -/
open Ordinal LogicUnity.CrossRepo.Window LogicUnity.CrossRepo.Window.Machine

example {D : Machine} {size : ℕ → ℕ} (C : D.Coherent size) (x : Site size) :
    (∃ a, D.Rank (.cut x.1 x.2) a) ↔ Acc D.Before x :=
  C.rank_iff_before x

example {D : Machine} {size : ℕ → ℕ} {v : ℕ → ℕ → Ordinal.{0}}
    (C : D.Coherent size) (L : D.Labels size v) (x : Site size) :
    D.Rank (.cut x.1 x.2) (collapsedLabel v x) :=
  L.rank_collapsed C x

open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  let required := #[
    `LogicUnity.CrossRepo.Window.Machine.Coherent.address_valid,
    `LogicUnity.CrossRepo.Window.Machine.Coherent.address_self,
    `LogicUnity.CrossRepo.Window.Machine.Coherent.address_step,
    `LogicUnity.CrossRepo.Window.Machine.Coherent.address_lt_iff,
    `LogicUnity.CrossRepo.Window.Machine.Coherent.before_iff_at,
    `LogicUnity.CrossRepo.Window.Machine.Coherent.before_trans,
    `LogicUnity.CrossRepo.Window.Machine.Coherent.before_of_jump,
    `LogicUnity.CrossRepo.Window.Machine.Coherent.before_dominated,
    `LogicUnity.CrossRepo.Window.Machine.Coherent.acc_before_of_jump,
    `LogicUnity.CrossRepo.Window.Machine.Coherent.jump_acc_of_before,
    `LogicUnity.CrossRepo.Window.Machine.Coherent.rank_iff_before,
    `LogicUnity.CrossRepo.Window.Machine.Coherent.ranked_iff_before_wf,
    `LogicUnity.CrossRepo.Window.Machine.Coherent.rank_of_measure,
    `LogicUnity.CrossRepo.Window.Machine.Labels.address_agree,
    `LogicUnity.CrossRepo.Window.Machine.Labels.before_iff,
    `LogicUnity.CrossRepo.Window.Machine.Coherent.rank_of_local_order,
    `LogicUnity.CrossRepo.Window.Machine.Labels.before_iff_collapsed,
    `LogicUnity.CrossRepo.Window.Machine.Labels.rank_collapsed,
    `LogicUnity.CrossRepo.Window.Machine.Labels.rank_of_local_cover]
  for name in required do
    match env.find? name with
    | some (.thmInfo _) => pure ()
    | _ => throwError "Missing required theorem: {name}"
  let mut checked : Nat := 0
  for (name, info) in env.constants.toList do
    if (`LogicUnity).isPrefixOf name then
      if let .axiomInfo _ := info then
        throwError "Unexpected axiom declaration: {name}"
      if let .thmInfo _ := info then
        let unexpected := (← collectAxioms name).filter (!allowed.contains ·)
        unless unexpected.isEmpty do
          throwError "Unexpected axioms in {name}: {unexpected}"
        checked := checked + 1
  logInfo m!"Checked {required.size} required theorems and {checked} Unity theorems; only standard axioms"
