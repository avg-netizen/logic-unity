import LogicUnity.CrossRepo.EarlierPartner

open Ordinal Order OriginalProblems.Patterns Proofs.N61 Proofs.Dec8 LogicUnity.CrossRepo
open scoped Ordinal

example {R : Rows} (hR : presents (· ≤ 1) true R) (n : ℕ) :
    let p : Ordinal.{0} := earlierStaircase R hR epsilonStart n
    let a : Ordinal.{0} := earlierStaircase R hR epsilonStart (n+1)
    let b := a^p
    let c := b+(a+p)
    EarlierPartner R p a b ∧ RowOneExactCap R a c ∧ RowOneExactCap R b c :=
  earlierStaircase_caps R hR epsilonStart n

open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  let required := #[
    `LogicUnity.CrossRepo.earlierPartner_power,
    `LogicUnity.CrossRepo.earlierPartner_bound,
    `LogicUnity.CrossRepo.earlierPartner_realize,
    `LogicUnity.CrossRepo.earlierPartner_iff,
    `LogicUnity.CrossRepo.earlierPartner_pull,
    `LogicUnity.CrossRepo.earlierPartner_least_caps,
    `LogicUnity.CrossRepo.earlierPartner_reflect_exponent,
    `LogicUnity.CrossRepo.earlierPartner_below_first_long,
    `LogicUnity.CrossRepo.earlierPartner_has_least,
    `LogicUnity.CrossRepo.earlierNext_spec,
    `LogicUnity.CrossRepo.earlierNext_strict,
    `LogicUnity.CrossRepo.earlierStaircase_strict,
    `LogicUnity.CrossRepo.earlierStaircase_caps,
    `LogicUnity.CrossRepo.rowOne_cap_conservation_below_core,
    `LogicUnity.CrossRepo.earlierStaircase_caps_higher,
    `LogicUnity.CrossRepo.earlierPartner_endpoint_small,
    `LogicUnity.CrossRepo.earlierStaircase_endpoint_next]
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
