import LogicUnity.CrossRepo.RnAncestorSupply
import LogicUnity.CrossRepo.RnFirstPairMinima
import LogicUnity.CrossRepo.RnEpsilonLowerBound
import LogicUnity.CrossRepo.RnWrappingMinima

/-!
Third R_n correspondence gate: supplied ancestors, simultaneous first-pair
and wrapper minima, and the supplier-free epsilon barrier. The numeric interfaces below
retain the proved weaker threshold and do not assert Wilken's full pair.

Rebuild the imported task modules before this file. Every theorem declaration
in the listed namespaces is checked for transitive axiom dependencies, and
the required public APIs are additionally checked for presence and theorem
status. Only standard Lean axioms are permitted.
-/

open OriginalProblems.Patterns Ordinal
open LogicUnity.TrackA LogicUnity.CrossRepo
open RnCorrespondenceCap RnExtentGap RnUnitWrapping RnFirstPairMinima

/-- Finite ancestors follow from any proper admitted higher pair, with
no numerical classification or independent ancestor supply. -/
example {rows : Rows} {allowed : ℕ → Prop} {additive : Bool}
    (hR : presents allowed additive rows) (h1 : allowed 1)
    {j : ℕ} (hj : 2 ≤ j) (hJ : allowed j)
    {c b : Ord} (hcb : c < b) (hpair : rows j c b) :
    AncestorSupply rows c b :=
  RnAncestorSupply.ancestorSupply_of_higher hR h1 hj hJ hcb hpair

/-- Mere existence of a proper pair suffices for simultaneous attainment
of the globally least source and target. -/
example {rows : Rows} {allowed : ℕ → Prop} {additive : Bool}
    (hR : presents allowed additive rows) (h1 : allowed 1) (h2 : allowed 2)
    (hne : HasStrictSecond rows) :
    FirstPair rows (firstSource rows) (firstTarget rows) :=
  firstPair_minima hR h1 h2 hne

/-- The asserted minimum is the product-order minimum of actual strict
pairs, not just separate infima without joint attainment. -/
example {rows : Rows} {allowed : ℕ → Prop} {additive : Bool}
    (hR : presents allowed additive rows) (h1 : allowed 1) (h2 : allowed 2)
    (hne : HasStrictSecond rows) :
    IsLeast {p : Ord × Ord | p.1 < p.2 ∧ rows 2 p.1 p.2}
      (firstSource rows, firstTarget rows) :=
  firstPair_isLeast (firstPair_minima hR h1 h2 hne)

/-- Exact finite signatures attain the symbolic first target without
a separate ancestor or numerical first-pair assumption. -/
example {rows : Rows} {allowed : ℕ → Prop} {additive : Bool}
    (hR : presents allowed additive rows) (h1 : allowed 1) (h2 : allowed 2)
    (hne : HasStrictSecond rows) (n : ℕ) :
    IsLeast {x | ∃ g, ExactWrapped rows n g ∧ g (pairTop n) = x}
      (firstTarget rows) :=
  wrapped_exact_isLeast hR h1 h2 hne n

/-- The complete ordinary-wrapping family has constant source rank and
symbolic least target extent under the stated existence premise. -/
example {rows : Rows} {allowed : ℕ → Prop} {additive : Bool}
    (hR : presents allowed additive rows) (h1 : allowed 1) (h2 : allowed 2)
    (hne : HasStrictSecond rows) (n : ℕ) :
    HasRankU (wrap n pEp) ε₀ ∧ NoEmptyUnit (wrap n pEp) ∧
      leastVal rows (pairWithRoots (n + 1)) (pairTop (n + 1)) = firstTarget rows :=
  unit_wrapping_at_firstTarget hR h1 h2 hne n

/-- The semantic CNF obstruction requires no row presentation supplier. -/
example {c : Ord} (h0 : 0 < c) (hc : c ≤ ε₀) :
    ¬ ∀ p < c, ∃ x < c, p < x ∧ R1Calculator.PureR1.R1 x c :=
  RnEpsilonLowerBound.no_cofinal_pureR1_predecessors_of_le_epsilon h0 hc

/-- These are the proved unconditional numeric source/target bounds;
the full ε₀·ω and ε₀·(ω+1) bounds are deliberately absent. -/
example {rows : Rows} (hR : presents (· ≤ 2) false rows)
    {a b : Ord} (hab : a < b) (h : rows 2 a b) :
    (ε₀ : Ord) < a ∧ ε₀ + ω ≤ a ∧ ε₀ + ω + 1 ≤ b :=
  ⟨RnEpsilonLowerBound.epsilon_lt_second_source hR hab h,
    RnEpsilonLowerBound.second_source_ge_epsilon_add_omega hR hab h,
    RnEpsilonLowerBound.second_target_ge_epsilon_add_omega_add_one hR hab h⟩

example {rows : Rows} (hR : presents (· ≤ 2) false rows) :
    PairTargetsAbove rows (ε₀ + ω + 1) :=
  RnEpsilonLowerBound.pairTargets_epsilon_add_omega_add_one hR

/-- Low positive realizations now follow from the presentation alone. -/
example {rows : Rows} (hR : presents (· ≤ 2) false rows) :
    LowWithoutSecond rows ε₀ :=
  RnEpsilonLowerBound.lowWithoutSecond_of_presents hR

/-- No numerical, agreement, or low-realization supplier occurs in this
weaker finite-positive extent gap. -/
example {rows : Rows} {P : Pat2}
    (hR : presents (· ≤ 2) false rows)
    (hP : ∃ f, Cov rows P f) (d : Fin P.n) (hd : ∀ i, i ≤ d) :
    leastVal rows P d < ε₀ ∨ ε₀ + ω + 1 ≤ leastVal rows P d :=
  RnEpsilonLowerBound.epsilon_gap_of_presents hR hP d hd

/-- Both classifications retain coverability and a greatest coordinate. -/
example {rows : Rows} {P : Pat2}
    (hR : presents (· ≤ 2) false rows)
    (hP : ∃ f, Cov rows P f) (d : Fin P.n) (hd : ∀ i, i ≤ d) :
    (leastVal rows P d < ε₀ ↔ DiagonalSecond P) ∧
    (ε₀ + ω + 1 ≤ leastVal rows P d ↔ ∃ i j, i < j ∧ P.rel 2 i j) :=
  ⟨RnEpsilonLowerBound.low_extent_iff_diagonalSecond_of_presents hR hP d hd,
    RnEpsilonLowerBound.high_extent_iff_strictSecond_of_presents hR hP d hd⟩

example {rows : Rows} {P : Pat2}
    (hR : presents (· ≤ 2) false rows)
    (hP : ∃ f, Cov rows P f) (d : Fin P.n) (hd : ∀ i, i ≤ d) :
    leastVal rows P d ≠ ε₀ ∧ leastVal rows P d ≠ ε₀ + 1 :=
  RnEpsilonLowerBound.epsilon_and_successor_extents_excluded hR hP d hd

example {rows : Rows} {P : Pat2}
    (hR : presents (· ≤ 2) false rows)
    (hP : ∃ f, Cov rows P f) (d : Fin P.n) (hd : ∀ i, i ≤ d) :
    leastVal rows P d ≠
      ⨆ m, RnExtentContinuity.forestExtent (PhiW (2 ^ (m + 1) - 1)) :=
  RnEpsilonLowerBound.no_epsilon_extent_limit_of_presents hR hP d hd

/-- Separate coordinate minima are strictly increasing for every
coverable positive diagram; no general preservation claim is assumed. -/
example {rows : Rows} {P : Pat2} (hne : ∃ f, Cov rows P f) :
    StrictMono (RnWrappingMinima.minimumMap rows P) :=
  RnWrappingMinima.minimumMap_strictMono hne

/-- The wrapper minimum vector has the simultaneous global first-pair
source and target as its last two coordinates. -/
example {rows : Rows} {allowed : ℕ → Prop} {additive : Bool}
    (hR : presents allowed additive rows) (h1 : allowed 1) (h2 : allowed 2)
    (hne : HasStrictSecond rows) (n : ℕ) :
    RnWrappingMinima.minimumMap rows (pairWithRoots n) (pairSource n) = firstSource rows ∧
    RnWrappingMinima.minimumMap rows (pairWithRoots n) (pairTop n) = firstTarget rows :=
  ⟨RnWrappingMinima.wrapped_minimum_source_of_firstPair hR h1 h2
      (firstPair_minima hR h1 h2 hne) n,
    RnWrappingMinima.wrapped_minimum_top_of_firstPair hR h1 h2
      (firstPair_minima hR h1 h2 hne) n⟩

/-- Pointwise leastness is in the function order, with membership in
the positive-cover class included in the IsLeast conclusion. -/
example {rows : Rows} {allowed : ℕ → Prop} {additive : Bool}
    (hR : presents allowed additive rows) (h1 : allowed 1) (h2 : allowed 2)
    (hne : HasStrictSecond rows) (n : ℕ) :
    IsLeast {f | Cov rows (pairWithRoots n) f}
      (RnWrappingMinima.minimumMap rows (pairWithRoots n)) :=
  RnWrappingMinima.wrapped_isLeast_positive hR h1 h2 hne n

/-- The same pointwise least vector realizes the exact two-row signature.
There is no additional numerical or ancestor premise. -/
example {rows : Rows} {allowed : ℕ → Prop} {additive : Bool}
    (hR : presents allowed additive rows) (h1 : allowed 1) (h2 : allowed 2)
    (hne : HasStrictSecond rows) (n : ℕ) :
    IsLeast {f | ExactWrapped rows n f}
      (RnWrappingMinima.minimumMap rows (pairWithRoots n)) :=
  RnWrappingMinima.wrapped_isLeast_exact hR h1 h2 hne n

example {rows : Rows} {allowed : ℕ → Prop} {additive : Bool}
    (hR : presents allowed additive rows) (h1 : allowed 1) (h2 : allowed 2)
    (hne : HasStrictSecond rows) (n : ℕ)
    {g : Fin (pairWithRoots n).n → Ord}
    (hg : IsLeast {f | Cov rows (pairWithRoots n) f} g) :
    g = RnWrappingMinima.minimumMap rows (pairWithRoots n) :=
  RnWrappingMinima.wrapped_unique_positive hR h1 h2 hne n hg

example {rows : Rows} {allowed : ℕ → Prop} {additive : Bool}
    (hR : presents allowed additive rows) (h1 : allowed 1) (h2 : allowed 2)
    (hne : HasStrictSecond rows) (n : ℕ)
    {g : Fin (pairWithRoots n).n → Ord}
    (hg : IsLeast {f | ExactWrapped rows n f} g) :
    g = RnWrappingMinima.minimumMap rows (pairWithRoots n) :=
  RnWrappingMinima.wrapped_unique_exact hR h1 h2 hne n hg

open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  let prefixes := #[
    `LogicUnity.CrossRepo.RnAncestorSupply,
    `LogicUnity.CrossRepo.RnFirstPairMinima,
    `LogicUnity.CrossRepo.RnEpsilonLowerBound,
    `LogicUnity.CrossRepo.RnWrappingMinima]
  let required := #[
    `LogicUnity.CrossRepo.RnAncestorSupply.higher_predecessors_reach_target,
    `LogicUnity.CrossRepo.RnAncestorSupply.increasing_ancestor_sequence,
    `LogicUnity.CrossRepo.RnAncestorSupply.ancestorSupply_of_cofinal,
    `LogicUnity.CrossRepo.RnAncestorSupply.ancestorSupply_of_higher,
    `LogicUnity.CrossRepo.RnAncestorSupply.ancestorSupply_of_second,
    `LogicUnity.CrossRepo.RnAncestorSupply.pairWithRoots_attains_of_second,
    `LogicUnity.CrossRepo.RnAncestorSupply.pairWithRoots_leastTop_of_second,
    `LogicUnity.CrossRepo.RnAncestorSupply.exists_exactWrapped_of_second,
    `LogicUnity.CrossRepo.RnAncestorSupply.exactWrapped_isLeast_top_of_second,
    `LogicUnity.CrossRepo.RnAncestorSupply.unit_wrapping_consistent_of_presents,
    `LogicUnity.CrossRepo.RnAncestorSupply.unit_wrapping_exact_top_of_presents,
    `LogicUnity.CrossRepo.RnFirstPairMinima.pair_cov_of_edge,
    `LogicUnity.CrossRepo.RnFirstPairMinima.strict_second_iff_pair_cover,
    `LogicUnity.CrossRepo.RnFirstPairMinima.firstSource_le,
    `LogicUnity.CrossRepo.RnFirstPairMinima.firstTarget_le,
    `LogicUnity.CrossRepo.RnFirstPairMinima.firstPair_minima,
    `LogicUnity.CrossRepo.RnFirstPairMinima.firstPair_unique,
    `LogicUnity.CrossRepo.RnFirstPairMinima.firstPair_isLeast,
    `LogicUnity.CrossRepo.RnFirstPairMinima.pair_target_eq_of_source_le,
    `LogicUnity.CrossRepo.RnFirstPairMinima.wrapped_leastTop,
    `LogicUnity.CrossRepo.RnFirstPairMinima.wrapped_exact_isLeast,
    `LogicUnity.CrossRepo.RnFirstPairMinima.unit_wrapping_at_firstTarget,
    `LogicUnity.CrossRepo.RnEpsilonLowerBound.exists_note_of_lt_epsilon,
    `LogicUnity.CrossRepo.RnEpsilonLowerBound.lastExponent_lt_of_strict_pureR1,
    `LogicUnity.CrossRepo.RnEpsilonLowerBound.no_cofinal_pureR1_predecessors_of_lt_epsilon,
    `LogicUnity.CrossRepo.RnEpsilonLowerBound.no_pureR1_predecessor_epsilon,
    `LogicUnity.CrossRepo.RnEpsilonLowerBound.no_cofinal_pureR1_predecessors_of_le_epsilon,
    `LogicUnity.CrossRepo.RnEpsilonLowerBound.epsilon_lt_second_source,
    `LogicUnity.CrossRepo.RnEpsilonLowerBound.second_source_ge_epsilon_add_omega,
    `LogicUnity.CrossRepo.RnEpsilonLowerBound.second_target_ge_epsilon_add_omega_add_one,
    `LogicUnity.CrossRepo.RnEpsilonLowerBound.pairTargets_epsilon_add_omega_add_one,
    `LogicUnity.CrossRepo.RnEpsilonLowerBound.lowWithoutSecond_of_presents,
    `LogicUnity.CrossRepo.RnEpsilonLowerBound.epsilon_gap_of_presents,
    `LogicUnity.CrossRepo.RnEpsilonLowerBound.low_extent_iff_diagonalSecond_of_presents,
    `LogicUnity.CrossRepo.RnEpsilonLowerBound.high_extent_iff_strictSecond_of_presents,
    `LogicUnity.CrossRepo.RnEpsilonLowerBound.epsilon_and_successor_extents_excluded,
    `LogicUnity.CrossRepo.RnEpsilonLowerBound.no_epsilon_extent_limit_of_presents,
    `LogicUnity.CrossRepo.RnWrappingMinima.minimumMap_le,
    `LogicUnity.CrossRepo.RnWrappingMinima.minimumMap_strictMono,
    `LogicUnity.CrossRepo.RnWrappingMinima.minimumMap_isLeast_of_cov,
    `LogicUnity.CrossRepo.RnWrappingMinima.cov_of_exactWrapped,
    `LogicUnity.CrossRepo.RnWrappingMinima.wrapped_cover_at_firstPair,
    `LogicUnity.CrossRepo.RnWrappingMinima.wrapped_minimum_source_of_firstPair,
    `LogicUnity.CrossRepo.RnWrappingMinima.wrapped_minimum_top_of_firstPair,
    `LogicUnity.CrossRepo.RnWrappingMinima.wrapped_minimum_cov_of_firstPair,
    `LogicUnity.CrossRepo.RnWrappingMinima.wrapped_minimum_exact_of_firstPair,
    `LogicUnity.CrossRepo.RnWrappingMinima.wrapped_isLeast_positive_of_firstPair,
    `LogicUnity.CrossRepo.RnWrappingMinima.wrapped_isLeast_exact_of_firstPair,
    `LogicUnity.CrossRepo.RnWrappingMinima.wrapped_isLeast_positive,
    `LogicUnity.CrossRepo.RnWrappingMinima.wrapped_isLeast_exact,
    `LogicUnity.CrossRepo.RnWrappingMinima.wrapped_unique_positive,
    `LogicUnity.CrossRepo.RnWrappingMinima.wrapped_unique_exact]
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
    logInfo m!"R_n first-pair audit: {namespaceCount} theorems in {taskPrefix}"
    checked := checked + namespaceCount
  if checked < required.size then
    throwError "The R_n first-pair audit found fewer theorems than required"
  logInfo m!"R_n first-pair axiom audit passed for {checked} theorems, including {required.size} required interfaces; allowed axioms: propext, Classical.choice, Quot.sound"
