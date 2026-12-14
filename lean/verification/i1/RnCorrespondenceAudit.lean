import LogicUnity.CrossRepo.RnFiniteDiagramCap
import LogicUnity.CrossRepo.RnExtentSuccessor
import LogicUnity.CrossRepo.RnExtentGap
import LogicUnity.CrossRepo.RnExtentContinuity

/-!
Focused R_n continuation gate. Rebuild the four imported modules before this file.
Checks the intended interfaces and every theorem in their namespaces, collecting
axioms transitively. Semantic literature suppliers remain theorem hypotheses.
-/

open OriginalProblems.Patterns Ordinal
open LogicUnity.CrossRepo.RnCorrespondenceCap

example {rows : Rows} {P : Pat2} (d : Fin P.n) (hd : ∀ i, i ≤ d)
    (hne : ∃ f, Cov rows P f) :
    leastVal rows (LogicUnity.CrossRepo.RnExtentSuccessor.appendIsolated P) (Fin.last P.n) =
      leastVal rows P d + 1 :=
  LogicUnity.CrossRepo.RnExtentSuccessor.leastVal_append_top d hd hne

example {rows : Rows} {C T : Ord} {P : Pat2}
    (hord : ∀ a b, rows 2 a b → a ≤ b) (hT : PairTargetsAbove rows T)
    (hlow : LogicUnity.CrossRepo.RnExtentGap.LowWithoutSecond rows C)
    (hne : ∃ f, Cov rows P f) (d : Fin P.n) (hd : ∀ i, i ≤ d) :
    leastVal rows P d < C ∨ T ≤ leastVal rows P d :=
  LogicUnity.CrossRepo.RnExtentGap.leastExtent_gap hord hT hlow hne d hd

example {rows : Rows} {allowed : ℕ → Prop} {additive : Bool}
    (hR : presents allowed additive rows) {r k : ℕ} (hr : 0 < r)
    (har : allowed r) (hak : allowed k) {a b : Ord} (hab : rows r a b) (n : ℕ) :
    LogicUnity.CrossRepo.RnFiniteDiagramCap.ChainBelow rows k n a ↔
      LogicUnity.CrossRepo.RnFiniteDiagramCap.ChainBelow rows k n b :=
  LogicUnity.CrossRepo.RnFiniteDiagramCap.chain_cap_iff hR hr har hak hab n

open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  let prefixes := #[
    `LogicUnity.CrossRepo.RnFiniteDiagramCap,
    `LogicUnity.CrossRepo.RnExtentSuccessor,
    `LogicUnity.CrossRepo.RnExtentGap,
    `LogicUnity.CrossRepo.RnExtentContinuity]
  let required := #[
    `LogicUnity.CrossRepo.RnFiniteDiagramCap.finite_diagram_iff,
    `LogicUnity.CrossRepo.RnFiniteDiagramCap.threshold_cap,
    `LogicUnity.CrossRepo.RnFiniteDiagramCap.chain_cap_iff,
    `LogicUnity.CrossRepo.RnFiniteDiagramCap.chain_threshold_cap,
    `LogicUnity.CrossRepo.RnFiniteDiagramCap.no_reach_across_chain,
    `LogicUnity.CrossRepo.RnExtentSuccessor.leastVal_attained,
    `LogicUnity.CrossRepo.RnExtentSuccessor.leastVal_isLeast_extent,
    `LogicUnity.CrossRepo.RnExtentSuccessor.leastVal_append_old,
    `LogicUnity.CrossRepo.RnExtentSuccessor.leastVal_append_top,
    `LogicUnity.CrossRepo.RnExtentSuccessor.raw_root_successor,
    `LogicUnity.CrossRepo.RnExtentSuccessor.root_append_calibration,
    `LogicUnity.CrossRepo.RnExtentGap.lowWithoutSecond_of_chains,
    `LogicUnity.CrossRepo.RnExtentGap.leastExtent_gap,
    `LogicUnity.CrossRepo.RnExtentGap.leastExtent_ne_of_mem_gap,
    `LogicUnity.CrossRepo.RnExtentGap.epsilon_extent_gap,
    `LogicUnity.CrossRepo.RnExtentGap.epsilon_probe_extents_excluded,
    `LogicUnity.CrossRepo.RnExtentContinuity.iSup_principalSum_eq_epsilon,
    `LogicUnity.CrossRepo.RnExtentContinuity.forestExtent_eq_greedy,
    `LogicUnity.CrossRepo.RnExtentContinuity.iSup_forestExtent_PhiW_fund,
    `LogicUnity.CrossRepo.RnExtentContinuity.strict_unit_extent_jump,
    `LogicUnity.CrossRepo.RnExtentContinuity.no_epsilon_extent_limit]
  for name in required do
    match env.find? name with
    | some (.thmInfo _) =>
      let unexpected := (← collectAxioms name).filter (!allowed.contains ·)
      unless unexpected.isEmpty do
        throwError "Unexpected axioms in required theorem {name}: {unexpected}"
    | _ => throwError "Required theorem is missing or is not a theorem: {name}"
  let mut checked : Nat := 0
  for (name, info) in env.constants.toList do
    if prefixes.any (·.isPrefixOf name) then
      if let .axiomInfo _ := info then
        throwError "Unexpected axiom declaration: {name}"
      if let .thmInfo _ := info then
        let unexpected := (← collectAxioms name).filter (!allowed.contains ·)
        unless unexpected.isEmpty do
          throwError "Unexpected axioms in {name}: {unexpected}"
        checked := checked + 1
  if checked < required.size then
    throwError "The R_n audit found fewer theorems than required"
  logInfo m!"R_n axiom audit passed for {checked} theorems, including {required.size} required interfaces; allowed axioms: propext, Classical.choice, Quot.sound"
