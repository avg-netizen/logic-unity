import LogicUnity.CrossRepo.WindowCoreSupplier
import LogicUnity.CrossRepo.WindowEnumerationDemo

/-! Focused audit for supplied I-1 windows. -/
open Ordinal OriginalProblems.Patterns
open LogicUnity.CrossRepo.Window LogicUnity.CrossRepo.Window.Enumerated
open scoped Ordinal

example : omegaAtlas.machine.Rank (.cut 0 0) (ω : Ordinal.{0}) :=
  omega_start_rank

example {α : Type*} [LinearOrder α] (A : Atlas α) {B : Atoms α}
    {val : α ↪o Ordinal.{0}} {R : Rows}
    (bits : Faithful B val R) (hR : presents (· ≤ 1) true R)
    (full : A.CoversCore val) (q : Query) :
    ∃ n, ∀ m ≥ n, ∃ i : Fin (A.size m),
      A.run B q m = some (.cut m i) ∧ val (A.read m i) = q.target ∧
        A.machine.Rank (.cut m i) q.target :=
  A.eventual_query_rank bits hR full q

open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  let required := #[
    `LogicUnity.CrossRepo.Window.Enumerated.accumulated_nested,
    `LogicUnity.CrossRepo.Window.Enumerated.mem_ever,
    `LogicUnity.CrossRepo.Window.Enumerated.Atlas.read_range,
    `LogicUnity.CrossRepo.Window.Enumerated.Atlas.read_slot,
    `LogicUnity.CrossRepo.Window.Enumerated.Atlas.read_mem,
    `LogicUnity.CrossRepo.Window.Enumerated.Atlas.slot_val_congr,
    `LogicUnity.CrossRepo.Window.Enumerated.Atlas.read_embed,
    `LogicUnity.CrossRepo.Window.Enumerated.Atlas.embed_strict,
    `LogicUnity.CrossRepo.Window.Enumerated.Atlas.lift_eq,
    `LogicUnity.CrossRepo.Window.Enumerated.Atlas.coherent,
    `LogicUnity.CrossRepo.Window.Enumerated.Atlas.labels_spec,
    `LogicUnity.CrossRepo.Window.Enumerated.Atlas.rank_of_cover,
    `LogicUnity.CrossRepo.Window.Enumerated.Atlas.rank_of_enum_cover,
    `LogicUnity.CrossRepo.Window.Enumerated.Atlas.table_row_embed,
    `LogicUnity.CrossRepo.Window.Enumerated.Atlas.table_zero_embed,
    `LogicUnity.CrossRepo.Window.Enumerated.Atlas.table_add_embed,
    `LogicUnity.CrossRepo.Window.Enumerated.Atlas.table_exact,
    `LogicUnity.CrossRepo.Window.Enumerated.Atlas.exists_read_of_earlier,
    `LogicUnity.CrossRepo.Window.Enumerated.Atlas.finite_available,
    `LogicUnity.CrossRepo.Window.Enumerated.Atlas.read_range_mono,
    `LogicUnity.CrossRepo.Window.Enumerated.Atlas.long_rank,
    `LogicUnity.CrossRepo.Window.Enumerated.Atlas.howard_rank,
    `LogicUnity.CrossRepo.Window.Enumerated.Atlas.pool_eventually,
    `LogicUnity.CrossRepo.Window.Enumerated.Atlas.eventual_query_rank,
    `LogicUnity.CrossRepo.Window.Enumerated.Atlas.rank_inside_core,
    `LogicUnity.CrossRepo.Window.Enumerated.Atlas.confirmed_rank,
    `LogicUnity.CrossRepo.Window.Enumerated.Atlas.eventual_confirmation,
    `LogicUnity.CrossRepo.Window.Enumerated.Atlas.enumeration_coversCore,
    `LogicUnity.CrossRepo.Window.Enumerated.omega_read0,
    `LogicUnity.CrossRepo.Window.Enumerated.omega_start_rank]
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
