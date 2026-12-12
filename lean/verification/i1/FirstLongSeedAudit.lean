import LogicUnity.CrossRepo.WindowFirstLongSeed

open Ordinal OriginalProblems.Patterns Proofs.N61 LogicUnity.CrossRepo.Window

example {R : Rows} (hR : presents (· ≤ 1) true R) :
    search (.long 0) (signedDiagram R 1 true firstLongSeed) = some 1 :=
  firstLongSeed_search hR

open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  let required := #[``seed_caps, ``firstLongPartner_term, ``firstLongSeed_strict,
    ``firstLongSeed_row, ``firstLongSeed_search]
  for name in required do
    match env.find? name with
    | some (.thmInfo _) =>
      let unexpected := (← collectAxioms name).filter (!allowed.contains ·)
      unless unexpected.isEmpty do
        throwError "Unexpected axioms in {name}: {unexpected}"
    | _ => throwError "Missing required theorem: {name}"
  logInfo m!"Checked {required.size} required seed theorems; only standard axioms"
