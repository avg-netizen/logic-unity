import LogicUnity.CrossRepo.RnLowChains
import LogicUnity.CrossRepo.RnInitialReduct
import LogicUnity.CrossRepo.RnSemanticPresentation
import LogicUnity.CrossRepo.RnUnitWrapping
import LogicUnity.CrossRepo.RnGapReduction

/-!
Second R_n correspondence gate: initial reducts, semantic presentation,
finite low chains, the reduced extent gap, and the unit-wrapping family.
Rebuild the imported modules before this file. The checks below state the
intended interfaces explicitly, then audit every theorem in the task namespaces
for transitive axiom dependencies. Only standard Lean axioms are permitted.
-/

open OriginalProblems.Patterns Ordinal
open LogicUnity.CrossRepo.RnCorrespondenceCap
open LogicUnity.CrossRepo.RnExtentGap

/-- The low-chain construction is unconditional in semantic pure R₁. -/
example (n : ℕ) :
    ∃ f : Fin n → Ord, StrictMono f ∧ (∀ i, f i < ε₀) ∧
      ∀ i j, i ≤ j → R1Calculator.PureR1.R1 (f i) (f j) :=
  LogicUnity.CrossRepo.RnLowChains.pureR1_low_chains n

/-- The calculator and presenting pure-R₁ systems agree globally, with no
ordinal or finite-pattern semantic supplier. -/
example {rows : Rows} (hR : presents (· ≤ 1) false rows) :
    rows 1 = R1Calculator.PureR1.R1 :=
  LogicUnity.CrossRepo.RnSemanticPresentation.first_eq_pureR1 hR

/-- Initial reduct agreement includes the endpoint T, whose own row-2
target is excluded from the prefix structure on T. -/
example {R S : Rows} {T : Ord}
    (hR : presents (· ≤ 2) false R) (hS : presents (· ≤ 1) false S)
    (hT : PairTargetsAbove R T) (b : Ord) (hb : b ≤ T) (a : Ord) :
    R 1 a b ↔ S 1 a b :=
  LogicUnity.CrossRepo.RnInitialReduct.first_agreement_of_pairTargets hR hS hT b hb a

/-- Low realizations need only the explicitly displayed forward reduct
transfer; order and reflexivity come from the ambient presentation. -/
example {rows : Rows} {allowed : ℕ → Prop} {additive : Bool}
    (hR : presents allowed additive rows) (h1 : allowed 1) (h2 : allowed 2)
    (htransfer : ∀ a b, b < (ε₀ : Ord) →
      R1Calculator.PureR1.R1 a b → rows 1 a b) :
    LowWithoutSecond rows ε₀ :=
  LogicUnity.CrossRepo.RnLowChains.lowWithoutSecond_of_pureR1 hR h1 h2 htransfer

/-- Wrapping invariance is uniform in the source term and fixed value. -/
example (n : ℕ) {x : LogicUnity.TrackA.U} {α : Ord}
    (hx : LogicUnity.TrackA.U.t x = α) (hfix : (ω : Ord) ^ α = α) :
    LogicUnity.TrackA.U.t (LogicUnity.CrossRepo.RnUnitWrapping.wrap n x) = α :=
  LogicUnity.CrossRepo.RnUnitWrapping.t_wrap_fixed n hx hfix

/-- Least-top exactness retains the pair existence and ancestor supply
hypotheses; neither is silently inferred from a lower bound. -/
example {rows : Rows} {c b : Ord}
    (hT : PairTargetsAbove rows b) (hcb : c < b) (hpair : rows 2 c b)
    (hs : LogicUnity.CrossRepo.RnUnitWrapping.AncestorSupply rows c b) (n : ℕ) :
    leastVal rows (LogicUnity.CrossRepo.RnUnitWrapping.pairWithRoots n)
      (LogicUnity.CrossRepo.RnUnitWrapping.pairTop n) = b :=
  LogicUnity.CrossRepo.RnUnitWrapping.pairWithRoots_leastTop hT hcb hpair hs n

/-- The concrete unit-wrapping statement joins ranks, syntax and least tops
under precisely its stated semantic supplier. -/
example {rows : Rows}
    (hL : LogicUnity.CrossRepo.RnTopPoint.LeastPair rows)
    (hpair : rows 2 LogicUnity.CrossRepo.RnTopPoint.w
      (LogicUnity.CrossRepo.RnTopPoint.w + LogicUnity.CrossRepo.RnTopPoint.e))
    (hs : LogicUnity.CrossRepo.RnUnitWrapping.AncestorSupply rows
      LogicUnity.CrossRepo.RnTopPoint.w
      (LogicUnity.CrossRepo.RnTopPoint.w + LogicUnity.CrossRepo.RnTopPoint.e))
    (n : ℕ) :
    LogicUnity.TrackA.HasRankU
      (LogicUnity.CrossRepo.RnUnitWrapping.wrap n LogicUnity.TrackA.pEp) ε₀ ∧
    LogicUnity.CrossRepo.RnUnitWrapping.NoEmptyUnit
      (LogicUnity.CrossRepo.RnUnitWrapping.wrap n LogicUnity.TrackA.pEp) ∧
    leastVal rows (LogicUnity.CrossRepo.RnUnitWrapping.pairWithRoots (n + 1))
      (LogicUnity.CrossRepo.RnUnitWrapping.pairTop (n + 1)) =
      LogicUnity.CrossRepo.RnTopPoint.w + LogicUnity.CrossRepo.RnTopPoint.e :=
  LogicUnity.CrossRepo.RnUnitWrapping.unit_wrapping_consistent hL hpair hs n

/-- The semantic agreement used by the low-chain supplier is proved up
to the closed threshold; it is not an extra transfer hypothesis. -/
example {rows : Rows} {T : Ord}
    (hR : presents (· ≤ 2) false rows) (hT : PairTargetsAbove rows T)
    (b : Ord) (hb : b ≤ T) (a : Ord) :
    rows 1 a b ↔ R1Calculator.PureR1.R1 a b :=
  LogicUnity.CrossRepo.RnGapReduction.first_iff_pureR1_upto hR hT b hb a

/-- An attained first strict row-2 target is a sharp row-1 cutoff for
every source at or below that target. -/
example {rows : Rows} {T c a b : Ord}
    (hR : presents (· ≤ 2) false rows) (hT : PairTargetsAbove rows T)
    (hc : c < T) (hpair : rows 2 c T) (ha : a ≤ T) :
    rows 1 a b ↔ b ≤ T ∧ R1Calculator.PureR1.R1 a b :=
  LogicUnity.CrossRepo.RnGapReduction.first_iff_cutoff hR hT hc hpair ha

/-- The arbitrary-diagram low-realization supplier has been discharged. -/
example {rows : Rows} {T : Ord}
    (hR : presents (· ≤ 2) false rows) (hT : PairTargetsAbove rows T)
    (he : (ε₀ : Ord) ≤ T) : LowWithoutSecond rows ε₀ :=
  LogicUnity.CrossRepo.RnGapReduction.lowWithoutSecond_of_pairTargets hR hT he

/-- Both exact gap classifications retain coverability and a greatest
coordinate, and require no independent low-chain or agreement supplier. -/
example {rows : Rows} {T : Ord} {P : Pat2}
    (hR : presents (· ≤ 2) false rows) (hT : PairTargetsAbove rows T)
    (he : (ε₀ : Ord) ≤ T)
    (hP : ∃ f, Cov rows P f) (d : Fin P.n) (hd : ∀ i, i ≤ d) :
    (leastVal rows P d < ε₀ ↔ DiagonalSecond P) ∧
    (T ≤ leastVal rows P d ↔ ∃ i j, i < j ∧ P.rel 2 i j) :=
  ⟨LogicUnity.CrossRepo.RnGapReduction.low_extent_iff_diagonalSecond hR hT he hP d hd,
   LogicUnity.CrossRepo.RnGapReduction.high_extent_iff_strictSecond hR hT he hP d hd⟩

/-- The numerical gap keeps the first strict row-2 target bound explicit. -/
example {rows : Rows} {P : Pat2}
    (hR : presents (· ≤ 2) false rows)
    (hT : PairTargetsAbove rows (ε₀ * (ω + 1)))
    (hP : ∃ f, Cov rows P f) (d : Fin P.n) (hd : ∀ i, i ≤ d) :
    leastVal rows P d < ε₀ ∨ ε₀ * (ω + 1) ≤ leastVal rows P d :=
  LogicUnity.CrossRepo.RnGapReduction.epsilon_gap_of_pairTargets hR hT hP d hd

/-- Both positive probe ranks are excluded as untransformed least maxima. -/
example {rows : Rows} {P : Pat2}
    (hR : presents (· ≤ 2) false rows)
    (hT : PairTargetsAbove rows (ε₀ * (ω + 1)))
    (hP : ∃ f, Cov rows P f) (d : Fin P.n) (hd : ∀ i, i ≤ d) :
    leastVal rows P d ≠ ε₀ + 1 ∧ leastVal rows P d ≠ ε₀ * ω :=
  LogicUnity.CrossRepo.RnGapReduction.epsilon_probe_extents_excluded_of_pairTargets
    hR hT hP d hd

/-- The ε₀ forest-extent limit obstruction has the same single numerical
supplier as the gap theorem. -/
example {rows : Rows} {P : Pat2}
    (hR : presents (· ≤ 2) false rows)
    (hT : PairTargetsAbove rows (ε₀ * (ω + 1)))
    (hP : ∃ f, Cov rows P f) (d : Fin P.n) (hd : ∀ i, i ≤ d) :
    leastVal rows P d ≠
      ⨆ m, LogicUnity.CrossRepo.RnExtentContinuity.forestExtent
        (LogicUnity.TrackA.PhiW (2 ^ (m + 1) - 1)) :=
  LogicUnity.CrossRepo.RnGapReduction.no_epsilon_extent_limit_of_pairTargets
    hR hT hP d hd

/-- Exact induced row signatures attain the same least top as positive
covers, under explicit first-source, first-target, and ancestor suppliers. -/
example {rows : Rows} {allowed : ℕ → Prop} {additive : Bool}
    (hR : presents allowed additive rows) (h1 : allowed 1) (h2 : allowed 2)
    {c b : Ord}
    (hS : LogicUnity.CrossRepo.RnUnitWrapping.PairSourcesAbove rows c)
    (hT : PairTargetsAbove rows b) (hcb : c < b) (hpair : rows 2 c b)
    (hs : LogicUnity.CrossRepo.RnUnitWrapping.AncestorSupply rows c b) (n : ℕ) :
    IsLeast {x | ∃ g, LogicUnity.CrossRepo.RnUnitWrapping.ExactWrapped rows n g ∧
      g (LogicUnity.CrossRepo.RnUnitWrapping.pairTop n) = x} b :=
  LogicUnity.CrossRepo.RnUnitWrapping.exactWrapped_isLeast_top
    hR h1 h2 hS hT hcb hpair hs n

open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  let prefixes := #[
    `LogicUnity.CrossRepo.RnLowChains,
    `LogicUnity.CrossRepo.RnInitialReduct,
    `LogicUnity.CrossRepo.RnSemanticPresentation,
    `LogicUnity.CrossRepo.RnUnitWrapping,
    `LogicUnity.CrossRepo.RnGapReduction]
  let required := #[
    `LogicUnity.CrossRepo.RnLowChains.note_repr_lt_epsilon,
    `LogicUnity.CrossRepo.RnLowChains.chainForest_size,
    `LogicUnity.CrossRepo.RnLowChains.realizes_chainForest,
    `LogicUnity.CrossRepo.RnLowChains.pureR1_low_chains,
    `LogicUnity.CrossRepo.RnLowChains.lowFirstChains_of_pureR1,
    `LogicUnity.CrossRepo.RnLowChains.lowFirstChains_of_agreement,
    `LogicUnity.CrossRepo.RnLowChains.lowWithoutSecond_of_pureR1,
    `LogicUnity.CrossRepo.RnLowChains.epsilon_gap_of_pureR1_transfer,
    `LogicUnity.CrossRepo.RnInitialReduct.eraseSecond_scope,
    `LogicUnity.CrossRepo.RnInitialReduct.maskSecond_scope,
    `LogicUnity.CrossRepo.RnInitialReduct.eraseSecond_eval,
    `LogicUnity.CrossRepo.RnInitialReduct.maskSecond_eval,
    `LogicUnity.CrossRepo.RnInitialReduct.sigma_translate,
    `LogicUnity.CrossRepo.RnInitialReduct.first_agreement_of_diagonal,
    `LogicUnity.CrossRepo.RnInitialReduct.second_diagonal_of_pairTargets,
    `LogicUnity.CrossRepo.RnInitialReduct.first_agreement_of_pairTargets,
    `LogicUnity.CrossRepo.RnInitialReduct.first_agreement_canon,
    `LogicUnity.CrossRepo.RnSemanticPresentation.toTyped_eval,
    `LogicUnity.CrossRepo.RnSemanticPresentation.toRaw_scope,
    `LogicUnity.CrossRepo.RnSemanticPresentation.toRaw_eval,
    `LogicUnity.CrossRepo.RnSemanticPresentation.rawSlot_lt,
    `LogicUnity.CrossRepo.RnSemanticPresentation.prepend_rawSlot,
    `LogicUnity.CrossRepo.RnSemanticPresentation.sigma_toRaw,
    `LogicUnity.CrossRepo.RnSemanticPresentation.append_typedSlot,
    `LogicUnity.CrossRepo.RnSemanticPresentation.sigma_toTyped,
    `LogicUnity.CrossRepo.RnSemanticPresentation.oneElementary_iff,
    `LogicUnity.CrossRepo.RnSemanticPresentation.first_eq_pureR1,
    `LogicUnity.CrossRepo.RnSemanticPresentation.first_iff_pureR1,
    `LogicUnity.CrossRepo.RnSemanticPresentation.canonical_first_iff,
    `LogicUnity.CrossRepo.RnUnitWrapping.t_wrap_fixed,
    `LogicUnity.CrossRepo.RnUnitWrapping.noEmptyUnit_wrap,
    `LogicUnity.CrossRepo.RnUnitWrapping.noEmptyUnit_pEp,
    `LogicUnity.CrossRepo.RnUnitWrapping.wrap_pEp_rank,
    `LogicUnity.CrossRepo.RnUnitWrapping.empty_unit_value,
    `LogicUnity.CrossRepo.RnUnitWrapping.pairWithRoots_one,
    `LogicUnity.CrossRepo.RnUnitWrapping.pairLabel_ancestor,
    `LogicUnity.CrossRepo.RnUnitWrapping.pairLabel_source,
    `LogicUnity.CrossRepo.RnUnitWrapping.pairLabel_top,
    `LogicUnity.CrossRepo.RnUnitWrapping.pairLabel_strictMono,
    `LogicUnity.CrossRepo.RnUnitWrapping.pairLabel_cov,
    `LogicUnity.CrossRepo.RnUnitWrapping.pairWithRoots_attains,
    `LogicUnity.CrossRepo.RnUnitWrapping.pairWithRoots_leastTop,
    `LogicUnity.CrossRepo.RnUnitWrapping.ancestorSupply_of_multiples,
    `LogicUnity.CrossRepo.RnUnitWrapping.unit_wrapping_consistent,
    `LogicUnity.CrossRepo.RnUnitWrapping.ancestorSupply_transfer,
    `LogicUnity.CrossRepo.RnUnitWrapping.first_of_second,
    `LogicUnity.CrossRepo.RnUnitWrapping.pairWithRoots_first_exact,
    `LogicUnity.CrossRepo.RnUnitWrapping.pairWithRoots_second_exact,
    `LogicUnity.CrossRepo.RnUnitWrapping.exists_exactWrapped,
    `LogicUnity.CrossRepo.RnUnitWrapping.exactWrapped_isLeast_top,
    `LogicUnity.CrossRepo.RnGapReduction.first_iff_pureR1_upto,
    `LogicUnity.CrossRepo.RnGapReduction.first_iff_cutoff,
    `LogicUnity.CrossRepo.RnGapReduction.lowWithoutSecond_of_pairTargets,
    `LogicUnity.CrossRepo.RnGapReduction.leastExtent_gap_of_pairTargets,
    `LogicUnity.CrossRepo.RnGapReduction.low_extent_iff_diagonalSecond,
    `LogicUnity.CrossRepo.RnGapReduction.high_extent_iff_strictSecond,
    `LogicUnity.CrossRepo.RnGapReduction.epsilon_gap_of_pairTargets,
    `LogicUnity.CrossRepo.RnGapReduction.epsilon_probe_extents_excluded_of_pairTargets,
    `LogicUnity.CrossRepo.RnGapReduction.no_epsilon_extent_limit_of_pairTargets]
  for name in required do
    match env.find? name with
    | some (.thmInfo _) =>
      let unexpected := (← collectAxioms name).filter (!allowed.contains ·)
      unless unexpected.isEmpty do
        throwError "Unexpected axioms in required theorem {name}: {unexpected}"
    | _ => throwError "Required theorem is missing or is not a theorem: {name}"
  let mut checked : Nat := 0
  for taskPrefix in prefixes do
    let mut namespaceCount : Nat := 0
    for (name, info) in env.constants.toList do
      if taskPrefix.isPrefixOf name then
        if let .axiomInfo _ := info then
          throwError "Unexpected axiom declaration: {name}"
        if let .thmInfo _ := info then
          let unexpected := (← collectAxioms name).filter (!allowed.contains ·)
          unless unexpected.isEmpty do
            throwError "Unexpected axioms in {name}: {unexpected}"
          namespaceCount := namespaceCount + 1
    if namespaceCount = 0 then
      throwError "No theorems found in required task namespace {taskPrefix}"
    logInfo m!"R_n reduct audit: {namespaceCount} theorems in {taskPrefix}"
    checked := checked + namespaceCount
  if checked < required.size then
    throwError "The R_n reduct audit found fewer theorems than required"
  logInfo m!"R_n reduct axiom audit passed for {checked} theorems, including {required.size} required interfaces; allowed axioms: propext, Classical.choice, Quot.sound"
