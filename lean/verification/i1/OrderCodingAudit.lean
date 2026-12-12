import LogicUnity.CrossRepo.WindowOrderCoding

open Ordinal OriginalProblems.Patterns Proofs.N61 LogicUnity.CrossRepo.Window
open LogicUnity.CrossRepo.Window.Machine LogicUnity.CrossRepo.Window.Enumerated

example {α : Type} [LinearOrder α] (enum : ℕ → α) (sur : Function.Surjective enum) :
    (∃ a, (topAtlas enum).machine.Rank (.cut 0 0) a) ↔ WellFounded (· < · : α → α → Prop) :=
  coded_top_iff enum sur

example {α : Type} [LinearOrder α] [WellFoundedLT α]
    (enum : ℕ → α) (sur : Function.Surjective enum) :
    (topAtlas enum).machine.Rank (.cut 0 0) (Ordinal.type (· < · : α → α → Prop)) :=
  coded_top_exact enum sur

open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  let required := #[
    `LogicUnity.CrossRepo.Window.Machine.powerChart_pos,
    `LogicUnity.CrossRepo.Window.Machine.powerChart_principal,
    `LogicUnity.CrossRepo.Window.Machine.powerChart_strict,
    `LogicUnity.CrossRepo.Window.Machine.powerChart_low,
    `LogicUnity.CrossRepo.Window.Machine.powerChart_closed,
    `LogicUnity.CrossRepo.Window.Machine.powerChart_add,
    `LogicUnity.CrossRepo.Window.Machine.powerChart_minimal,
    `LogicUnity.CrossRepo.Window.Machine.Coherent.power_exact,
    `LogicUnity.CrossRepo.Window.Enumerated.Atlas.code_read_at,
    `LogicUnity.CrossRepo.Window.Enumerated.Atlas.precedes_code,
    `LogicUnity.CrossRepo.Window.Enumerated.Atlas.read_accessible,
    `LogicUnity.CrossRepo.Window.Enumerated.topAtlas_code_onto,
    `LogicUnity.CrossRepo.Window.Enumerated.coded_top_iff,
    `LogicUnity.CrossRepo.Window.Enumerated.coded_top_exact,
    `LogicUnity.CrossRepo.Window.Enumerated.signed_order_encoding]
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
