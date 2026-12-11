import LogicUnity.CrossRepo.SignedCoreTransfer
import LogicUnity.CrossRepo.NestedCore
import LogicUnity.CrossRepo.NestedOperation
import LogicUnity.CrossRepo.HigherBracketClosure
import LogicUnity.CrossRepo.TripleOmegaSuccessorLowerBand
import LogicUnity.Lanes.AstraA6.PacketReturnInvariant
import LogicUnity.Lanes.AstraC4.ResidualStructure
import Lean.Util.CollectAxioms

/-! Check the types at the interfaces as well as the axiom dependencies. -/
open Ordinal Order OriginalProblems.Patterns Proofs.N27 Proofs.N61 Proofs.Dec8
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA6
open LogicUnity.Lanes.AstraA2.Operators LogicUnity.Lanes.AstraA3 LogicUnity.Lanes.OpusA4
open LogicUnity.CrossRepo
open scoped Ordinal Classical

private abbrev AuditOrdinal := Ordinal.{0}
variable {R S : Rows} {n m : ℕ} {A : ℕ → Prop}

example (hR : presents (· ≤ 2) true R)
    {a b : AuditOrdinal} (ab : a < b) (edge : R 2 a b) : epsilonIntersectionMin < a :=
  ii6_strict_source_above_intersection hR ab edge

example (hR : presents A true R) (h0 : A 0) (h1 : A 1)
    {a : AuditOrdinal} {d m x : ℕ} {b : Fin (d+1) → AuditOrdinal} (g : NestedGadgetAt (R 1) d m x a b) :
    finiteNestedRank d m x 0 ≤ a :=
  higher_nested_positive_bound hR h0 h1 g

example (hR : presents (· ≤ n) true R) (hn : 1 ≤ n)
    (hS : presents (· ≤ 1) true S) (word : List ℕ) {f : Fin m → AuditOrdinal}
    (bf : ∀ i, f i ≤ levelWalk hS word) :
    SignedMinimal R n true (signedDiagram R n true f) f ↔
    SignedMinimal S 1 true (signedDiagram S 1 true f) f :=
  signed_minimal_transfer hR hn hS word bf

example (hR : presents (· ≤ 1) true R) (d m : ℕ) :
    let k := 2^(m+1)
    let child := (atUnit .nil .nil (markerSeq (d+1) k .nil)).rows
    Raw.E (openRowsD d [1]) (m+1) = some child ∧
      HasRankRaw child (openMarkerValue d k) ∧
      IsLeast {a : AuditOrdinal | (ω : AuditOrdinal)^a = a ∧
        R 1 a (nestedPower a d * ((k-1:ℕ):AuditOrdinal) + a^((d+1:ℕ):AuditOrdinal) * ω)} (openMarkerValue d k) :=
  original_nested_fundamental_exact hR d m

example {α : AuditOrdinal} (hα : α < smallVeblenOrdinal) :
    ∃ d m : ℕ, ∃ child β, Raw.E (openRowsD d [1]) (m+1) = some child ∧
      HasRankRaw child β ∧ β ∈ canonicalCore 2 true ∧ α < β ∧ β < smallVeblenOrdinal :=
  ii6_child_ranks_cofinal hα

example (hR : presents (·≤1) true R)
    {n : ℕ} {a u : AuditOrdinal} {F : Finset AuditOrdinal} (hF : ∀ x∈F,x<nextEpsLevel hR a n)
    {k : ℕ} (hu : u∈level R k) :
    (priorBracketSources hR n a F u).card ≤ n ∧
    (crossingBracketSources hR n a F u).card ≤ n-(k+1) :=
  higher_bracket_source_bounds hR hF hu

open LogicUnity.Lanes.AstraA2 LogicUnity.Lanes.OpusA6 BlockAmplification in
example {d n : ℕ} :
    WellFounded (fun t s : EscapeSite d n => EntriesBounded s.pre ∧ ∃ g, s.PacketPop g t) :=
  EscapeSite.packetPop_wf

open LogicUnity.TrackC LogicUnity.Lanes.AstraC2 LogicUnity.Lanes.AstraC3 LogicUnity.Lanes.AstraC4 Matrix in
example (I : MatrixInterp 4)
    (singletons : ∀ i j, InClass I i j → i = j)
    (hw : I.WeaklyOrients) (h00 : ∀ a, 1 ≤ I.mat a 0 0)
    (p : Fin 4) (different : leading I .t p p ≠ leading I .f p p)
    (isolated : ∀ i, i ≠ p → leading I .t i i = leading I .f i i)
    (positive : ∀ i, LeadingSupportCover I i p → 0 < leading I .f i i ∧ 0 < leading I .d1 i i)
    (smaller : ∀ i, LeadingSupportCover I i p →
      leading I .f i i < max (leading I .f p p) (leading I .t p p)) :
    ∀ r, ¬ I.StrictlyOrients r :=
  no_strict_of_isolated_unequal_binary_dominance I singletons hw h00 p different isolated positive smaller

open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  let prefixes := #[`LogicUnity]
  let required := #[
    `LogicUnity.CrossRepo.incoming_all_levels,
    `LogicUnity.CrossRepo.first_higher_incoming,
    `LogicUnity.CrossRepo.iv6_lt_higher_source,
    `LogicUnity.CrossRepo.iv6_epsilon_conservation,
    `LogicUnity.CrossRepo.ii6_strict_source_above_intersection,
    `LogicUnity.CrossRepo.finite_nested_le_intersection,
    `LogicUnity.CrossRepo.higher_canonical_nested,
    `LogicUnity.CrossRepo.higher_signed_nested_iff,
    `LogicUnity.CrossRepo.higher_signed_nested_bridge,
    `LogicUnity.CrossRepo.higher_nested_positive_bound,
    `LogicUnity.CrossRepo.levelWalk_lt_higher_source,
    `LogicUnity.CrossRepo.signed_diagram_transfer,
    `LogicUnity.CrossRepo.signed_minimal_transfer,
    `LogicUnity.CrossRepo.finiteCoefficientMinimum_mono,
    `LogicUnity.CrossRepo.original_finite_coefficient_minimum,
    `LogicUnity.CrossRepo.original_dyadic_coefficient_intersection,
    `LogicUnity.CrossRepo.original_omega_coefficient_minimum,
    `LogicUnity.CrossRepo.openMarkerValue_bounds,
    `LogicUnity.CrossRepo.original_open_marker_minimum,
    `LogicUnity.CrossRepo.original_nested_fundamental_step,
    `LogicUnity.CrossRepo.original_nested_fundamental_exact,
    `LogicUnity.CrossRepo.original_nested_fundamental_sup,
    `LogicUnity.CrossRepo.nested_core_certificate,
    `LogicUnity.CrossRepo.ii6_nested_core,
    `LogicUnity.CrossRepo.ii6_nested_fundamental_core,
    `LogicUnity.CrossRepo.ii6_child_ranks_cofinal,
    `LogicUnity.CrossRepo.interior_reach_chain_card,
    `LogicUnity.CrossRepo.higher_bracket_source_bounds,
    `LogicUnity.CrossRepo.selected_assignment_iff_higher_trials,
    `LogicUnity.CrossRepo.selected_assignment_of_higher_bracket_supply,
    `LogicUnity.CrossRepo.level_succ_closed_at_of_higher_bracket_supply,
    `LogicUnity.CrossRepo.higher_trial_iff_compressed,
    `LogicUnity.CrossRepo.free_level_three_trial,
    `LogicUnity.CrossRepo.ordered_assignment_of_stage_extension,
    `LogicUnity.CrossRepo.higher_bracket_supply_of_no_block,
    `LogicUnity.CrossRepo.level_three_failure_requires_blocked_trial,
    `LogicUnity.CrossRepo.level_three_failure_fixed_stage_cofinally,
    `LogicUnity.CrossRepo.triple_omega_successor_plus_lower_iff,
    `LogicUnity.CrossRepo.tripleOmegaSuccessorLowerMinimum_least,
    `LogicUnity.CrossRepo.tripleOmegaSuccessorMinimum_lt_lower,
    `LogicUnity.CrossRepo.tripleOmegaSuccessorLowerMinimum_le_of_iv6,
    `LogicUnity.CrossRepo.cofinal_triple_successor_to_lower_brackets,
    `LogicUnity.Lanes.AstraA6.FossilPacketMode.push_h,
    `LogicUnity.Lanes.AstraA6.FossilPacketMode.push_v,
    `LogicUnity.Lanes.AstraA6.FossilPacketMode.push_bound,
    `LogicUnity.Lanes.AstraA6.FossilPacketMode.front_shift_owner,
    `LogicUnity.Lanes.AstraA6.FossilPacketMode.framed_copy,
    `LogicUnity.Lanes.AstraA6.EscapeSite.BareExit.preserves_controlled,
    `LogicUnity.Lanes.AstraA6.EscapeSite.BareExit.preserves,
    `LogicUnity.Lanes.AstraA6.EscapeSite.anchor_continuation_rank_iff_bareExit,
    `LogicUnity.Lanes.AstraA6.EscapeSite.PacketPop.base,
    `LogicUnity.Lanes.AstraA6.EscapeSite.PacketPop.span,
    `LogicUnity.Lanes.AstraA6.EscapeSite.packetPop_wf,
    `LogicUnity.Lanes.AstraA6.FossilPacketMode.push_rank_iff,
    `LogicUnity.Lanes.AstraA6.FossilPacketMode.pushRun_h,
    `LogicUnity.Lanes.AstraA6.FossilPacketMode.pushRun_v,
    `LogicUnity.Lanes.AstraA6.FossilPacketMode.pushRun_bound,
    `LogicUnity.Lanes.AstraA6.FossilPacketMode.cap_copy_run,
    `LogicUnity.Lanes.AstraA6.FossilPacketMode.cap_rank_iff_runs,
    `LogicUnity.Lanes.AstraA6.FossilPacketMode.pureSuffix_copy,
    `LogicUnity.Lanes.AstraA6.FossilPacketMode.pushRun_suffix,
    `LogicUnity.Lanes.AstraA6.FossilPacketMode.peel_span,
    `LogicUnity.Lanes.AstraA6.FossilPacketMode.pushRun_endpoint,
    `LogicUnity.Lanes.AstraA6.FossilPacketMode.ranked_split,
    `LogicUnity.Lanes.AstraA6.FossilPacketMode.pure_suffix_rank_iff,
    `LogicUnity.Lanes.AstraA6.FossilPacketMode.cap_rank_iff_remainders,
    `LogicUnity.Lanes.AstraA6.FossilPacketMode.anchor_cap_rank_iff,
    `LogicUnity.Lanes.AstraC4.singleton_cover_binary_bounds,
    `LogicUnity.Lanes.AstraC4.strict_singleton_unequal_has_cover,
    `LogicUnity.Lanes.AstraC4.strict_isolated_unequal_binary_bounds,
    `LogicUnity.Lanes.AstraC4.no_strict_of_isolated_unequal_binary_dominance]
  for name in required do
    match env.find? name with
    | some (.thmInfo _) =>
      let unexpected := (← collectAxioms name).filter (!allowed.contains ·)
      unless unexpected.isEmpty do
        throwError "Unexpected axioms in required theorem {name}: {unexpected}"
    | _ => throwError "Required theorem is missing or is not a theorem declaration: {name}"
  let mut checked : Nat := 0
  for (name, info) in env.constants.toList do
    if prefixes.any (·.isPrefixOf name) then
      if let .axiomInfo _ := info then
        throwError "Unexpected axiom declaration in the formalization: {name}"
      if let .thmInfo _ := info then
        let axioms ← collectAxioms name
        let unexpected := axioms.filter (!allowed.contains ·)
        unless unexpected.isEmpty do
          throwError "Unexpected axioms in {name}: {unexpected}"
        checked := checked + 1
  if checked == 0 then
    throwError "The formalization audit did not find any target theorems"
  logInfo m!"Axiom audit passed for {checked} theorems; allowed axioms: propext, Classical.choice, Quot.sound"
