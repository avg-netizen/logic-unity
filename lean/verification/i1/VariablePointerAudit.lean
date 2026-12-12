import LogicUnity.CrossRepo.VariablePointer

open Ordinal LogicUnity.CrossRepo LogicUnity.CrossRepo.SmallPointer

example {β : Ordinal.{0}} {δ : ℕ → Ordinal.{0}}
    (b : β < longMinimum 1) (p : ∀ n, 0 < δ n) :
    (⨆ n, totals β δ n) = longMinimum 1 ↔
      (∀ n, δ n < longMinimum 1) ∧ (⨆ n, δ n) = longMinimum 1 :=
  sup_totals_at_first_long_positive b p

open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  let required := #[
    `LogicUnity.CrossRepo.SmallPointer.totals_mono,
    `LogicUnity.CrossRepo.SmallPointer.dyadic_sup,
    `LogicUnity.CrossRepo.SmallPointer.rank_variable_suffix,
    `LogicUnity.CrossRepo.SmallPointer.totals_uniform_bound,
    `LogicUnity.CrossRepo.SmallPointer.sup_totals_bounded_below_long,
    `LogicUnity.CrossRepo.SmallPointer.totals_below_first_long,
    `LogicUnity.CrossRepo.SmallPointer.sup_totals_at_first_long,
    `LogicUnity.CrossRepo.SmallPointer.sup_totals_at_first_long_positive,
    `LogicUnity.CrossRepo.SmallPointer.principal_staircase_totals]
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
