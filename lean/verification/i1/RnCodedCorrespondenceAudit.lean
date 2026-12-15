import LogicUnity.CrossRepo.RnTopTargetMinima
import LogicUnity.CrossRepo.RnSuccessorMinima
import LogicUnity.CrossRepo.RnCodedMinima

/-!
Fourth R_n correspondence gate. The examples retain the actual hypotheses
for positive-diagram minima, finite isolated-tail closure, original finite
pattern codes. The namespace audit rejects
every nonstandard transitive axiom dependency in all three task modules.
Rebuild all three imported modules before running this gate.
-/

open OriginalProblems.Patterns Ordinal
open LogicUnity.TrackA LogicUnity.CrossRepo
open RnCorrespondenceCap RnWrappingMinima RnTopTargetMinima RnSuccessorMinima
open RnUnitWrapping RnFirstPairMinima RnExtentGap

/-- The cap is uniform in every admitted positive reflection level. -/
example {rows : Rows} {allowed : ℕ → Prop} {additive : Bool}
    (hR : presents allowed additive rows) (h1 : allowed 1) (h2 : allowed 2)
    {k : ℕ} (hk : 0 < k) (hK : allowed k) {P : Pat2}
    (hne : ∃ f, Cov rows P f) (d : Fin P.n) (hd : ∀ j, j ≤ d)
    (i : Fin P.n) {b : Ord} (h : rows k (minimumMap rows P i) b) :
    b ≤ minimumMap rows P d :=
  minimumMap_row_cap hR h1 h2 hk hK hne d hd i h

/-- Every positive row-one edge survives coordinate minimization. -/
example {rows : Rows} {allowed : ℕ → Prop} {additive : Bool}
    (hR : presents allowed additive rows) (h1 : allowed 1)
    {P : Pat2} (hne : ∃ f, Cov rows P f) {i j : Fin P.n} (hij : P.rel 1 i j) :
    rows 1 (minimumMap rows P i) (minimumMap rows P j) :=
  minimumMap_preserves_first hR h1 hne hij

/-- All proper second-row targets may share a greatest point; row one is unrestricted. -/
example {rows : Rows} {allowed : ℕ → Prop} {additive : Bool}
    (hR : presents allowed additive rows) (h1 : allowed 1) (h2 : allowed 2)
    {P : Pat2} (hne : ∃ f, Cov rows P f)
    (d : Fin P.n) (hd : ∀ i, i ≤ d) (ht : SecondTargetsTop P d) :
    IsLeast {f | Cov rows P f} (minimumMap rows P) :=
  isLeast_of_secondTargetsTop hR h1 h2 hne d hd ht

/-- The first-only instance needs a pure-R1 presentation, not admission of row two. -/
example {rows : Rows} (hR : presents (· ≤ 1) false rows)
    {P : Pat2} (hne : ∃ f, Cov rows P f) (hfirst : FirstOnly P) :
    IsLeast {f | Cov rows P f} (minimumMap rows P) :=
  isLeast_of_firstOnly hR le_rfl hne hfirst

/-- Diagonal row-two constraints also permit arbitrary row-one constraints. -/
example {rows : Rows} (hR : presents (· ≤ 2) false rows)
    {P : Pat2} (hne : ∃ f, Cov rows P f) (hdiag : DiagonalSecond P) :
    Cov rows P (minimumMap rows P) :=
  minimumMap_cov_of_diagonalSecond hR (by decide) le_rfl hne hdiag

/-- This equivalence includes realizability and requires no separate cover hypothesis. -/
example {rows : Rows} {P : Pat2} :
    (∃ f, IsLeast {g | Cov rows P g} f) ↔ Cov rows P (minimumMap rows P) :=
  exists_isLeast_iff_minimum_cov

/-- Isolated successor extension preserves the full minimum map. -/
example {rows : Rows} {P : Pat2} (d : Fin P.n) (hd : ∀ i, i ≤ d)
    (hne : ∃ f, Cov rows P f) :
    minimumMap rows (RnExtentSuccessor.appendIsolated P) =
      RnExtentSuccessor.appendMap (minimumMap rows P) (minimumMap rows P d + 1) :=
  minimumMap_append_eq d hd hne

/-- A finite free tail can neither create nor destroy pointwise leastness. -/
example {rows : Rows} {P : Pat2} (d : Fin P.n) (hd : ∀ i, i ≤ d) (n : ℕ) :
    (∃ f, IsLeast {g | Cov rows (appendTail P n) g} f) ↔
      ∃ f, IsLeast {g | Cov rows P g} f :=
  exists_isLeast_tail_iff d hd n

/-- Integration: the common-top class is closed under arbitrary finite free tails. -/
example {rows : Rows} {allowed : ℕ → Prop} {additive : Bool}
    (hR : presents allowed additive rows) (h1 : allowed 1) (h2 : allowed 2)
    {P : Pat2} (hne : ∃ f, Cov rows P f)
    (d : Fin P.n) (hd : ∀ i, i ≤ d) (ht : SecondTargetsTop P d) (n : ℕ) :
    IsLeast {f | Cov rows (appendTail P n) f}
      (minimumMap rows (appendTail P n)) :=
  tail_isLeast d hd (minimumMap_cov_of_secondTargetsTop hR h1 h2 hne d hd ht) n

/-- The least maximum of the free-tail extension is ordinal addition by n. -/
example {rows : Rows} {P : Pat2} (d : Fin P.n) (hd : ∀ i, i ≤ d)
    (hne : ∃ f, Cov rows P f) (n : ℕ) :
    minimumMap rows (appendTail P n) (tailTop P d n) =
      minimumMap rows P d + (n : Ord) :=
  minimumMap_tail_top d hd hne n

/-- Existing canonical wrappers remain included, without numerical pair suppliers. -/
example {rows : Rows} {allowed : ℕ → Prop} {additive : Bool}
    (hR : presents allowed additive rows) (h1 : allowed 1) (h2 : allowed 2)
    (hne : HasStrictSecond rows) (m n : ℕ) :
    IsLeast {f | Cov rows (appendTail (pairWithRoots m) n) f}
      (minimumMap rows (appendTail (pairWithRoots m) n)) ∧
    minimumMap rows (appendTail (pairWithRoots m) n)
      (tailTop (pairWithRoots m) (pairTop m) n) = firstTarget rows + (n : Ord) :=
  ⟨wrapped_tail_isLeast hR h1 h2 hne m n, wrapped_tail_top hR h1 h2 hne m n⟩

/-- Original positive covers and Pat2 covers agree, including ordinary row zero. -/
example {rows : Rows} (hzero : ∀ a b, rows 0 a b ↔ a ≤ b) (c : ℕ)
    (f : Fin (size c) → Ord) :
    Cov rows (RnCodedMinima.codePat c) f ↔ covers rows 2 c f :=
  RnCodedMinima.cov_codePat_iff hzero c f

/-- The fragment recognizer is primitive recursive; this is not ordinal comparison. -/
example : Primrec RnCodedMinima.topTargetTest :=
  RnCodedMinima.primrec_topTargetTest

/-- Valid original codes need no extra realization supplier in pure R2. -/
example {rows : Rows} (hR : presents (· ≤ 2) false rows)
    {c : ℕ} (hc : pattern 2 c) (ht : RnCodedMinima.topTargetTest c = true) :
    IsLeast {f | covers rows 2 c f} (RnCodedMinima.codeMinimum rows c) :=
  RnCodedMinima.coded_isLeast_of_test hR hc ht

/-- Scalar attainment and agreement with canonicalValue apply to every valid code. -/
example {rows : Rows} (hR : presents (· ≤ 2) false rows)
    {c : ℕ} (hc : pattern 2 c) :
    valueIs rows 2 c (RnCodedMinima.codeValue rows c) ∧
      RnCodedMinima.codeValue rows c = Proofs.N61.canonicalValue 2 c :=
  ⟨RnCodedMinima.codeValue_valueIs hR hc, RnCodedMinima.codeValue_eq_canonical hR hc⟩

/-- In the recognized fragment the whole minimum vector attains that unmarked maximum. -/
example {rows : Rows} (hR : presents (· ≤ 2) false rows)
    {c : ℕ} (hc : pattern 2 c) (ht : RnCodedMinima.TopTargetCode c) :
    covers rows 2 c (RnCodedMinima.codeMinimum rows c) ∧
      IsGreatest (Set.range (RnCodedMinima.codeMinimum rows c))
        (Proofs.N61.canonicalValue 2 c) :=
  RnCodedMinima.coded_minimum_attains_canonical hR hc ht

open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  let prefixes := #[
    `LogicUnity.CrossRepo.RnTopTargetMinima,
    `LogicUnity.CrossRepo.RnSuccessorMinima,
    `LogicUnity.CrossRepo.RnCodedMinima]
  let required := #[
    `LogicUnity.CrossRepo.RnTopTargetMinima.cover_reflect_below,
    `LogicUnity.CrossRepo.RnTopTargetMinima.first_index_le,
    `LogicUnity.CrossRepo.RnTopTargetMinima.second_index_le,
    `LogicUnity.CrossRepo.RnTopTargetMinima.minimumMap_preserves_first,
    `LogicUnity.CrossRepo.RnTopTargetMinima.minimumMap_row_cap,
    `LogicUnity.CrossRepo.RnTopTargetMinima.minimumMap_first_cap,
    `LogicUnity.CrossRepo.RnTopTargetMinima.minimizing_source_attains_top,
    `LogicUnity.CrossRepo.RnTopTargetMinima.minimumMap_cov_of_secondTargetsTop,
    `LogicUnity.CrossRepo.RnTopTargetMinima.isLeast_of_secondTargetsTop,
    `LogicUnity.CrossRepo.RnTopTargetMinima.unique_of_secondTargetsTop,
    `LogicUnity.CrossRepo.RnTopTargetMinima.minimumMap_cov_of_diagonalSecond,
    `LogicUnity.CrossRepo.RnTopTargetMinima.isLeast_of_diagonalSecond,
    `LogicUnity.CrossRepo.RnTopTargetMinima.minimumMap_cov_of_firstOnly,
    `LogicUnity.CrossRepo.RnTopTargetMinima.isLeast_of_firstOnly,
    `LogicUnity.CrossRepo.RnTopTargetMinima.pairWithRoots_secondTargetsTop,
    `LogicUnity.CrossRepo.RnSuccessorMinima.isLeast_eq_minimumMap,
    `LogicUnity.CrossRepo.RnSuccessorMinima.exists_isLeast_iff_minimum_cov,
    `LogicUnity.CrossRepo.RnSuccessorMinima.minimumMap_append_old,
    `LogicUnity.CrossRepo.RnSuccessorMinima.minimumMap_append_top,
    `LogicUnity.CrossRepo.RnSuccessorMinima.minimumMap_append_eq,
    `LogicUnity.CrossRepo.RnSuccessorMinima.minimumMap_append_cov_iff,
    `LogicUnity.CrossRepo.RnSuccessorMinima.exists_isLeast_append_iff,
    `LogicUnity.CrossRepo.RnSuccessorMinima.tailTop_greatest,
    `LogicUnity.CrossRepo.RnSuccessorMinima.appendTail_has_cover,
    `LogicUnity.CrossRepo.RnSuccessorMinima.minimumMap_tail_old,
    `LogicUnity.CrossRepo.RnSuccessorMinima.minimumMap_tail_top,
    `LogicUnity.CrossRepo.RnSuccessorMinima.minimumMap_tail_cov_iff,
    `LogicUnity.CrossRepo.RnSuccessorMinima.exists_isLeast_tail_iff,
    `LogicUnity.CrossRepo.RnSuccessorMinima.tail_isLeast,
    `LogicUnity.CrossRepo.RnSuccessorMinima.wrapped_tail_isLeast,
    `LogicUnity.CrossRepo.RnSuccessorMinima.wrapped_tail_top,
    `LogicUnity.CrossRepo.RnCodedMinima.cov_codePat_iff,
    `LogicUnity.CrossRepo.RnCodedMinima.codeTop_greatest,
    `LogicUnity.CrossRepo.RnCodedMinima.topTargetTest_spec,
    `LogicUnity.CrossRepo.RnCodedMinima.primrec_topTargetTest,
    `LogicUnity.CrossRepo.RnCodedMinima.computable_topTargetTest,
    `LogicUnity.CrossRepo.RnCodedMinima.topTargetCode_iff,
    `LogicUnity.CrossRepo.RnCodedMinima.coded_isLeast_of_coverable,
    `LogicUnity.CrossRepo.RnCodedMinima.codeValue_valueIs_of_coverable,
    `LogicUnity.CrossRepo.RnCodedMinima.code_coverable_of_pattern,
    `LogicUnity.CrossRepo.RnCodedMinima.codeValue_valueIs,
    `LogicUnity.CrossRepo.RnCodedMinima.codeValue_eq_canonical,
    `LogicUnity.CrossRepo.RnCodedMinima.coded_isLeast,
    `LogicUnity.CrossRepo.RnCodedMinima.coded_isLeast_of_test,
    `LogicUnity.CrossRepo.RnCodedMinima.coded_minimum_attains_canonical,
    `LogicUnity.CrossRepo.RnCodedMinima.coded_unique]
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
    logInfo m!"R_n coded-correspondence audit: {namespaceCount} theorems in {taskPrefix}"
    checked := checked + namespaceCount
  if checked < required.size then
    throwError "The R_n coded-correspondence audit found fewer theorems than required"
  logInfo m!"R_n coded-correspondence axiom audit passed for {checked} theorems, including {required.size} required interfaces; allowed axioms: propext, Classical.choice, Quot.sound"
