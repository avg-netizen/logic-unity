import LogicUnity.CrossRepo.DeepTermSuccessorStemCompare

/-! Acceptance gate for the successor-stem closure and extended original-term reader.
Every declaration in both new namespaces is audited transitively. -/

open LogicUnity.CrossRepo
open DeepTermSuccessorStemCompare
open DeepTermCompare (root)

/-- info: true -/
#guard_msgs in
#eval InS DeepTermCompare7.u₁
/-- info: false -/
#guard_msgs in
#eval DeepTermCompare7.InW DeepTermCompare7.u₁
/-- info: true -/
#guard_msgs in
#eval InS (root DeepTermCompare7.u₁)
/-- info: Ordering.lt -/
#guard_msgs in
#eval cmpS (root DeepTermCompare7.u₁) (root DeepTermCompare7.u₀)

example : ∃ t : DeepItems.Roots, InS t = true ∧ DeepTermCompare7.InW t = false :=
  strict_extension

open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  let prefixes := #[
    `LogicUnity.CrossRepo.DeepTermSuccessorStem,
    `LogicUnity.CrossRepo.DeepTermSuccessorStemCompare]
  let required := #[
    `LogicUnity.CrossRepo.DeepTermSuccessorStem.epsilonBase_sec,
    `LogicUnity.CrossRepo.DeepTermSuccessorStem.sec_base,
    `LogicUnity.CrossRepo.DeepTermSuccessorStem.deriv_D_nonlimit,
    `LogicUnity.CrossRepo.DeepTermSuccessorStem.Lv_D_base,
    `LogicUnity.CrossRepo.DeepTermSuccessorStem.deriv_Lv_D_succ,
    `LogicUnity.CrossRepo.DeepTermSuccessorStem.base_cal_lit,
    `LogicUnity.CrossRepo.DeepTermSuccessorStem.iter_lit_E,
    `LogicUnity.CrossRepo.DeepTermSuccessorStem.block,
    `LogicUnity.CrossRepo.DeepTermSuccessorStem.block_limit,
    `LogicUnity.CrossRepo.DeepTermSuccessorStem.block_limit_stem,
    `LogicUnity.CrossRepo.DeepTermSuccessorStem.sec_base_infinite,
    `LogicUnity.CrossRepo.DeepTermSuccessorStem.unit_succ,
    `LogicUnity.CrossRepo.DeepTermSuccessorStem.unit_limit,
    `LogicUnity.CrossRepo.DeepTermSuccessorStemCompare.successorK_ok,
    `LogicUnity.CrossRepo.DeepTermSuccessorStemCompare.successorK_val,
    `LogicUnity.CrossRepo.DeepTermSuccessorStemCompare.repeatCode_spec,
    `LogicUnity.CrossRepo.DeepTermSuccessorStemCompare.readTail_spec,
    `LogicUnity.CrossRepo.DeepTermSuccessorStemCompare.nfS_spec,
    `LogicUnity.CrossRepo.DeepTermSuccessorStemCompare.nfS_of_nfW,
    `LogicUnity.CrossRepo.DeepTermSuccessorStemCompare.inW_inS,
    `LogicUnity.CrossRepo.DeepTermSuccessorStemCompare.nfSc_spec,
    `LogicUnity.CrossRepo.DeepTermSuccessorStemCompare.cmpS_spec,
    `LogicUnity.CrossRepo.DeepTermSuccessorStemCompare.cmpS_rank,
    `LogicUnity.CrossRepo.DeepTermSuccessorStemCompare.value_lt_L1,
    `LogicUnity.CrossRepo.DeepTermSuccessorStemCompare.rank_lt_L1,
    `LogicUnity.CrossRepo.DeepTermSuccessorStemCompare.tail_inS,
    `LogicUnity.CrossRepo.DeepTermSuccessorStemCompare.node_inS,
    `LogicUnity.CrossRepo.DeepTermSuccessorStemCompare.u₁_inS,
    `LogicUnity.CrossRepo.DeepTermSuccessorStemCompare.root_u₁_inS,
    `LogicUnity.CrossRepo.DeepTermSuccessorStemCompare.strict_extension]
  for name in required do
    match env.find? name with
    | some (.thmInfo _) =>
      let unexpected := (← collectAxioms name).filter (!allowed.contains ·)
      unless unexpected.isEmpty do
        throwError "Unexpected axioms in required theorem {name}: {unexpected}"
    | _ => throwError "Required theorem is missing or is not a theorem: {name}"
  let mut checked : Nat := 0
  let mut theoremChecked : Nat := 0
  for taskPrefix in prefixes do
    let mut namespaceCount : Nat := 0
    for (name, info) in env.constants.toList do
      if taskPrefix.isPrefixOf (privateToUserName name) then
        if let .axiomInfo _ := info then
          throwError "Unexpected axiom declaration: {name}"
        if info.isTheorem then
          theoremChecked := theoremChecked + 1
        if info.isTheorem || info.isDefinition then
          let unexpected := (← collectAxioms name).filter (!allowed.contains ·)
          unless unexpected.isEmpty do
            throwError "Unexpected axioms in {name}: {unexpected}"
          namespaceCount := namespaceCount + 1
    if namespaceCount = 0 then
      throwError "No declarations found in task namespace {taskPrefix}"
    logInfo m!"Successor-stem audit: {namespaceCount} declarations in {taskPrefix}"
    checked := checked + namespaceCount
  if checked < required.size then
    throwError "Fewer declarations than required interfaces"
  logInfo m!"Successor-stem audit passed: {checked} declarations, {theoremChecked} theorems, {required.size} required interfaces; allowed propext, Classical.choice, Quot.sound"
