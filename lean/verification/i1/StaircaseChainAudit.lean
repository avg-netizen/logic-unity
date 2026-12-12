import LogicUnity.CrossRepo.StaircaseChain

open Ordinal Order OriginalProblems.Patterns Proofs.N61 Proofs.Dec8 LogicUnity.CrossRepo

example {R : Rows} (hR : presents (· ≤ 1) true R) (x : StairPoint) :
    RowOneExactCap R (x.value R hR) (x.last R hR) :=
  StairPoint.last_exact R hR x

open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  let required := #[
    `LogicUnity.CrossRepo.epsilonZero_exact_double,
    `LogicUnity.CrossRepo.earlierNext_mono_le,
    `LogicUnity.CrossRepo.earlierStaircase_chain_base_le,
    `LogicUnity.CrossRepo.earlierStaircase_chain_le,
    `LogicUnity.CrossRepo.decomposable_rowOne_diag,
    `LogicUnity.CrossRepo.StairPoint.last_exact,
    `LogicUnity.CrossRepo.StairPoint.rowOne_iff,
    `LogicUnity.CrossRepo.StairPoint.seed_order,
    `LogicUnity.CrossRepo.StairPoint.stage_order]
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
