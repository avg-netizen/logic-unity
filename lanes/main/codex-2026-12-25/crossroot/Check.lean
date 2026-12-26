import LogicUnity.CrossRepo.CodexCrossRootCoverage

open LogicUnity.CrossRepo.CodexCrossRoot
#check jumpTab
#check startTab
#check namesC
#check namesA
#check namesB
#check namesJ
#check namesE
#check namesG
#check comparesC
#check comparesA
#check comparesB
#check comparesJ
#check comparesE
#check comparesG
#check mulPow
#check nextP
#check jumpP
#check epsP
#check arbitrary_jump
#check epsilon_inverse
#check succAll
#check basesBelow
#check fixedBelow
#check nextZeta
#check fixedAll
#check core_fixed
#check main_iff_outside_step
#check main_iff_residual
#check main_iff_bare_rule
#check Words.bare_cut
#check weak_substitute
#check weak_raise
#check WeakWords.right_words
#check WeakWords.names_words
#check WeakWords.compares_words
#check WeakWords.of_derivative
#check WeakWords.strict_words
#check WeakWords.main_iff_remaining
#check WeakWords.cone_stand_in
#check WeakWords.main_iff_stand_in

#print axioms Tall.fixed_iff
#print axioms hit_below
#print axioms advance_below
#print axioms advance_test
#print axioms lowTable_ok
#print axioms lowTable_all
#print axioms fullTable_spec
#print axioms jumpTab
#print axioms namesC
#print axioms namesA
#print axioms namesB
#print axioms namesJ
#print axioms nextP
#print axioms mulPow
#print axioms comparesC
#print axioms comparesA
#print axioms start_below
#print axioms startTab
#print axioms namesE
#print axioms jumpP
#print axioms namesG
#print axioms comparesG
#print axioms comparesE
#print axioms comparesJ
#print axioms comparesB
#print axioms main_iff_finds
#print axioms main_iff_outside_step
#print axioms prime_of
#print axioms sub_induction
#print axioms runCode_self
#print axioms main_iff_prime_rule
#print axioms main_iff_prime_step
#print axioms main_iff_prime_names
#print axioms framed_below
#print axioms Paired.zeta
#print axioms Paired.strict
#print axioms framed_iff
#print axioms index_reports
#print axioms graph_low
#print axioms higher_ok
#print axioms evalCmds_sound
#print axioms graph_high
#print axioms graph_full
#print axioms epsP
#print axioms ix_program
#print axioms arbitrary_jump
#print axioms epsilon_inverse
#print axioms fromAny_adv
#print axioms substitute_rank
#print axioms op_insert
#print axioms digit_right
#print axioms names_extended
#print axioms compares_extended
#print axioms proper_on_prime
#print axioms c_readTree
#print axioms treeTest_iff
#print axioms names_tree
#print axioms main_iff_residual
#print axioms residual_strict
#print axioms succAll
#print axioms pair_fixed
#print axioms next_zet_core
#print axioms paired_hit
#print axioms Paired.fixed_shape
#print axioms no_double_pair
#print axioms free_closed
#print axioms basesBelow
#print axioms fixedBelow
#print axioms Windows.all_above
#print axioms Windows.derivative_window
#print axioms zetaStep_rank
#print axioms zetaStep_exists
#print axioms zetaPair_all
#print axioms zeta_bracket
#print axioms nextZeta
#print axioms fixedAll
#print axioms core_fixed
#print axioms fromAny_sup
#print axioms raise_rank
#print axioms op_raise
#print axioms derivative_right
#print axioms names_derivative
#print axioms compares_derivative
#print axioms extended_derivative
#print axioms main_iff_residual_rule
#print axioms weak_omega
#print axioms weak_jump
#print axioms WeakAdvances.index
#print axioms weak_fromAny
#print axioms weak_substitute
#print axioms weak_raise
#print axioms pre_prefix
#print axioms weak_prefix
#print axioms layer_call
#print axioms layer_right_ranked
#print axioms first_strict
#print axioms flat_sum
#print axioms flat_layer
#print axioms before_below
#print axioms before_induction
#print axioms main_iff_earlier
#print axioms split_parts
#print axioms findSplit_iff
#print axioms result_program
#print axioms split_rule
#print axioms main_iff_unsplit_rule
#print axioms main_iff_unsplit
#print axioms cutPrime_rank
#print axioms cutPrime_out
#print axioms unsplit_strict
#print axioms Words.c_plan
#print axioms Words.plan_reads
#print axioms Words.ReadsW.plan_yes
#print axioms Words.atTime_good
#print axioms Words.execute_computable
#print axioms Words.ReadsW.brief
#print axioms Words.findWord_iff
#print axioms Words.ask_computable
#print axioms Words.word_rule
#print axioms main_iff_bare_rule
#print axioms main_iff_bare
#print axioms Words.open_read
#print axioms Words.bare_cut
#print axioms WeakWords.right_G
#print axioms WeakWords.op_join
#print axioms WeakWords.op_apply
#print axioms WeakWords.op_cap
#print axioms WeakWords.op_lap
#print axioms WeakWords.right_build
#print axioms WeakWords.right_produced
#print axioms WeakWords.right_tapes
#print axioms WeakWords.right_words
#print axioms WeakWords.names_words
#print axioms WeakWords.compares_words
#print axioms WeakWords.of_G
#print axioms WeakWords.of_derivative
#print axioms WeakWords.of_tree
#print axioms WeakWords.produced_low
#print axioms WeakWords.prime_extra
#print axioms WeakWords.strict_words
#print axioms WeakWords.word_trace
#print axioms WeakWords.bare_excludes
#print axioms WeakWords.bare_iff
#print axioms WeakWords.main_iff_remaining
#print axioms WeakWords.cone_stand_in
#print axioms WeakWords.main_iff_stand_in

open Lean Elab Command in
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
run_cmd do
  let env ← getEnv
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let targets : Array Name := #[
    `LogicUnity.CrossRepo.CodexCrossRootAdvance,
    `LogicUnity.CrossRepo.CodexCrossRootAlgebra,
    `LogicUnity.CrossRepo.CodexCrossRootAllFixed,
    `LogicUnity.CrossRepo.CodexCrossRootBoundary,
    `LogicUnity.CrossRepo.CodexCrossRootCoverage,
    `LogicUnity.CrossRepo.CodexCrossRootDerivative,
    `LogicUnity.CrossRepo.CodexCrossRootDigits,
    `LogicUnity.CrossRepo.CodexCrossRootEpsilon,
    `LogicUnity.CrossRepo.CodexCrossRootFixed,
    `LogicUnity.CrossRepo.CodexCrossRootFlat,
    `LogicUnity.CrossRepo.CodexCrossRootFree,
    `LogicUnity.CrossRepo.CodexCrossRootFreeNames,
    `LogicUnity.CrossRepo.CodexCrossRootGenerators,
    `LogicUnity.CrossRepo.CodexCrossRootHarness,
    `LogicUnity.CrossRepo.CodexCrossRootHighCode,
    `LogicUnity.CrossRepo.CodexCrossRootHighGraph,
    `LogicUnity.CrossRepo.CodexCrossRootHigher,
    `LogicUnity.CrossRepo.CodexCrossRootIncludes,
    `LogicUnity.CrossRepo.CodexCrossRootIndex,
    `LogicUnity.CrossRepo.CodexCrossRootInsertion,
    `LogicUnity.CrossRepo.CodexCrossRootLowGraph,
    `LogicUnity.CrossRepo.CodexCrossRootObstruction,
    `LogicUnity.CrossRepo.CodexCrossRootOutside,
    `LogicUnity.CrossRepo.CodexCrossRootPrime,
    `LogicUnity.CrossRepo.CodexCrossRootRows,
    `LogicUnity.CrossRepo.CodexCrossRootRule,
    `LogicUnity.CrossRepo.CodexCrossRootSplit,
    `LogicUnity.CrossRepo.CodexCrossRootSplitWitness,
    `LogicUnity.CrossRepo.CodexCrossRootStarts,
    `LogicUnity.CrossRepo.CodexCrossRootSuccessors,
    `LogicUnity.CrossRepo.CodexCrossRootTable,
    `LogicUnity.CrossRepo.CodexCrossRootTrace,
    `LogicUnity.CrossRepo.CodexCrossRootUnsplit,
    `LogicUnity.CrossRepo.CodexCrossRootWeakFactors,
    `LogicUnity.CrossRepo.CodexCrossRootWeakIndex,
    `LogicUnity.CrossRepo.CodexCrossRootWindows,
    `LogicUnity.CrossRepo.CodexCrossRootWordAct,
    `LogicUnity.CrossRepo.CodexCrossRootWordCode,
    `LogicUnity.CrossRepo.CodexCrossRootWordCrossing,
    `LogicUnity.CrossRepo.CodexCrossRootWordRule,
    `LogicUnity.CrossRepo.CodexCrossRootWords,
    `LogicUnity.CrossRepo.CodexCrossRootZeta]
  let mut total : Nat := 0
  let mut thms : Nat := 0
  for mod in targets do
    let some idx := env.getModuleIdx? mod | throwError "Missing {mod}"
    let m := env.header.moduleData[idx.toNat]!
    let mut n : Nat := 0
    let mut t : Nat := 0
    for ci in m.constants do
      if let .axiomInfo _ := ci then throwError "Unexpected axiom {ci.name}"
      if ci.isTheorem || ci.isDefinition then
        let extra := (← collectAxioms ci.name).filter (!allowed.contains ·)
        unless extra.isEmpty do throwError "Unexpected dependency in {ci.name} {extra}"
        if ci.isTheorem then t := t+1
        n := n+1
    unless n > 0 do throwError "Empty check in {mod}"
    logInfo m!"{mod} checked {n} declarations including {t} theorems"
    total := total+n
    thms := thms+t
  logInfo m!"Passed {targets.size} modules and {total} declarations including {thms} theorems"
