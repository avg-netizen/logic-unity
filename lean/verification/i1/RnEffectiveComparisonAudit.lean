import LogicUnity.CrossRepo.RnEffectivePairTailAudit

/-! Independent enforced transitive-axiom gate for every task declaration. -/

open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  let prefixes := #[`LogicUnity.CrossRepo.RnEffectivePairTail]
  let required := #[
    `LogicUnity.CrossRepo.RnEffectivePairTail.pairTail_valueIs_pure,
    `LogicUnity.CrossRepo.RnEffectivePairTail.pairTail_canonical,
    `LogicUnity.CrossRepo.RnEffectivePairTail.pairTailCodeTest_spec,
    `LogicUnity.CrossRepo.RnEffectivePairTail.primrec_pairTailCodeTest,
    `LogicUnity.CrossRepo.RnEffectivePairTail.pairTailLE_spec,
    `LogicUnity.CrossRepo.RnEffectivePairTail.primrec_pairTailLE,
    `LogicUnity.CrossRepo.RnEffectivePairTail.pairTailEQ_spec,
    `LogicUnity.CrossRepo.RnEffectivePairTail.primrec_pairTailEQ,
    `LogicUnity.CrossRepo.RnEffectivePairTail.pairTailLT_spec,
    `LogicUnity.CrossRepo.RnEffectivePairTail.primrec_pairTailLT,
    `LogicUnity.CrossRepo.RnEffectivePairTail.pattern_encodePairTail,
    `LogicUnity.CrossRepo.RnEffectivePairTail.shape_encodePairTail,
    `LogicUnity.CrossRepo.RnEffectivePairTail.canonical_encodePairTail,
    `LogicUnity.CrossRepo.RnEffectivePairTail.pairTail_value_range,
    `LogicUnity.CrossRepo.RnEffectivePairTail.pairTailValueOrderIso,
    `LogicUnity.CrossRepo.RnEffectivePairTail.pairTail_comparison_contract,
    `LogicUnity.CrossRepo.RnEffectivePairTail.candidatePairTail_calibration,
    `LogicUnity.CrossRepo.RnEffectivePairTail.candidatePairTail_compare,
    `LogicUnity.CrossRepo.RnEffectivePairTail.candidatePairTail_test,
    `LogicUnity.CrossRepo.RnEffectivePairTail.canonical_pairTail_normalize,
    `LogicUnity.CrossRepo.RnEffectivePairTail.canonical_encodePairTail_succ]
  for name in required do
    match env.find? name with
    | some (.thmInfo _) | some (.defnInfo _) =>
      let unexpected := (← collectAxioms name).filter (!allowed.contains ·)
      unless unexpected.isEmpty do
        throwError "Unexpected axioms in required theorem {name}: {unexpected}"
    | _ => throwError "Required theorem is missing or is not a theorem or definition: {name}"
  let mut checked : Nat := 0
  for taskPrefix in prefixes do
    let mut namespaceCount : Nat := 0
    for (name, info) in env.constants.toList do
      if taskPrefix.isPrefixOf name then
        if let .axiomInfo _ := info then
          throwError "Unexpected axiom declaration: {name}"
        if info.isTheorem || info.isDefinition then
          let unexpected := (← collectAxioms name).filter (!allowed.contains ·)
          unless unexpected.isEmpty do
            throwError "Unexpected axioms in {name}: {unexpected}"
          namespaceCount := namespaceCount + 1
    if namespaceCount = 0 then
      throwError "No declarations found in required task namespace {taskPrefix}"
    logInfo m!"R_n effective-comparison audit: {namespaceCount} declarations in {taskPrefix}"
    checked := checked + namespaceCount
  if checked < required.size then
    throwError "The R_n effective-comparison audit found fewer declarations than required"
  logInfo m!"R_n effective-comparison axiom audit passed for {checked} declarations, including {required.size} required interfaces; allowed axioms: propext, Classical.choice, Quot.sound"


