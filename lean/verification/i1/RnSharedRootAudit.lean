import LogicUnity.CrossRepo.RnRootedCodes
import LogicUnity.CrossRepo.RnSharedRootBoundary

/-!
Acceptance gate for recursively rooted positive minima and the compatible
shared-root correspondence. Private and generated declarations are audited.
The fixed executable cases pin the actual original matrix bits; ordinal
comparison and minimum attainment have independent typed contracts.
-/

open OriginalProblems.Patterns Ordinal
open Proofs.N61
open LogicUnity.TrackA LogicUnity.CrossRepo
open RnCorrespondenceCap RnWrappingMinima RnSerialMinima RnCodedMinima
open RnRootedMinima

local instance originalRelDecidable (c r i j : ℕ) : Decidable (rel c r i j) := by
  unfold rel
  infer_instance

example {rows : Rows} {allowed : ℕ → Prop} {additive : Bool}
    (hR : presents allowed additive rows) (h1 : allowed 1) (h2 : allowed 2)
    {P : Pat2} (hP : Rooted P) (hne : ∃ f, Cov rows P f) :
    IsLeast {f | Cov rows P f} (minimumMap rows P) :=
  rooted_minimumMap_isLeast hR h1 h2 hP hne

example {rows : Rows} (hR : presents (fun _ => True) true rows)
    {P : Pat2} (hP : Rooted P) (hne : ∃ f, Cov rows P f) :
    IsLeast {f | Cov rows P f} (minimumMap rows P) :=
  rooted_minimumMap_isLeast hR trivial trivial hP hne

example {rows : Rows} {allowed : ℕ → Prop} {additive : Bool}
    (hR : presents allowed additive rows) (h1 : allowed 1) (h2 : allowed 2)
    {P : Pat2} (hP : Rooted P) {a : Ord} (hne : ∃ f, CovAbove rows P a f) :
    IsLeast {f | CovAbove rows P a f} (minimumAbove rows P a) :=
  rooted_minimumAbove_isLeast hR h1 h2 hP hne

example {P Q : Pat2} (hP : Rooted P) (hQ : Rooted Q) :
    Rooted (rootPat (sumPat (rootPat P) Q)) :=
  .root (.sum (.root hP) hQ)

example {P : Pat2} (hP : Serial P) : Rooted P := rooted_of_serial hP

example {rows : Rows} {allowed : ℕ → Prop} {additive : Bool}
    (hR : presents allowed additive rows) (h1 : allowed 1) (h2 : allowed 2)
    {P : Pat2} (hP : Rooted P) (hne : ∃ f, Cov rows (rootPat P) f) :
    minimumMap rows (rootPat P) =
      rootMap (minimumMap rows (rootPat P) 0)
        (minimumAbove rows P (minimumMap rows (rootPat P) 0)) :=
  RnRootedCodes.rooted_minimumMap_root hR h1 h2 hP hne

example {rows : Rows} (hR : presents (· ≤ 2) false rows)
    {c : ℕ} (hc : pattern 2 c) {P : Pat2} (hP : Rooted P)
    (e : Fin P.n ≃ Fin (size c))
    (hcov : ∀ f, Cov rows P (f ∘ e) ↔ covers rows 2 c f) :
    IsLeast {f | covers rows 2 c f} (codeMinimum rows c) :=
  RnRootedCodes.coded_isLeast_of_equivalent hR hc hP e hcov

example (k n : ℕ) : pattern 2 (RnSharedRootCode.sharedCode k n) :=
  RnSharedRootCode.sharedCode_pattern k n

example {rows : Rows} (hR : presents (· ≤ 2) false rows) (k n : ℕ) :
    ∃ f, covers rows 2 (RnSharedRootCode.sharedCode k n) f :=
  RnSharedRootCode.sharedCode_coverable hR k n

example {rows : Rows} (hR : presents (· ≤ 2) false rows) {k : ℕ}
    (hk : 0<k) (n : ℕ) :
    IsLeast {f | covers rows 2 (RnSharedRootCode.sharedCode k n) f}
      (codeMinimum rows (RnSharedRootCode.sharedCode k n)) :=
  RnSharedRootMinima.codeMinimum_isLeast hR hk n

example {rows : Rows} (hR : presents (· ≤ 2) false rows) {k : ℕ}
    (hk : 0<k) (n : ℕ) :
    covers rows 2 (RnSharedRootCode.sharedCode k n)
      (codeMinimum rows (RnSharedRootCode.sharedCode k n)) ∧
    IsGreatest (Set.range (codeMinimum rows (RnSharedRootCode.sharedCode k n)))
      (canonicalValue 2 (RnSharedRootCode.sharedCode k n)) :=
  RnSharedRootMinima.codeMinimum_attains_value hR hk n

example {rows : Rows} (hR : presents (· ≤ 2) false rows) {k l : ℕ}
    (hk : 0<k) (hl : 0<l) (n m : ℕ) :
    RnSharedRootCode.value k n < RnSharedRootCode.value l m ↔
      k<l ∨ k=l ∧ n<m :=
  RnSharedRootComparison.value_lt_iff hR hk hl n m

example {rows : Rows} (hR : presents (· ≤ 2) false rows) {k l : ℕ}
    (hk : 0<k) (hl : 0<l) (n m : ℕ) :
    RnSharedRootCode.value k n = RnSharedRootCode.value l m ↔ k=l ∧ n=m :=
  RnSharedRootComparison.value_eq_iff hR hk hl n m

example {rows : Rows} (hR : presents (· ≤ 2) false rows) {k : ℕ}
    (hk : 0<k) (n : ℕ) :
    RnSharedRootCode.value k n = RnSharedRootCode.value k 0+(n : Ord) :=
  RnSharedRootComparison.value_tail_eq hR hk n

example {rows : Rows} (hR : presents (· ≤ 2) false rows) (n : ℕ) :
    RnSharedRootCode.value 1 n = ε₀*(ω+1)+(n : Ord) :=
  RnSharedRootSource.value_one_number hR n

example {rows : Rows} (hR : presents (· ≤ 2) false rows) {k : ℕ}
    (hk : 2≤k) (n l m : ℕ) (hl : 0<l) :
    RnCompositionalCode.value l m < RnSharedRootCode.value k n :=
  RnSharedRootJump.old_value_lt_value hR hk n l m hl

example {rows : Rows} (hR : presents (· ≤ 2) false rows) {k : ℕ}
    (hk : 0<k) (n : ℕ) :
    RnSharedRootCode.value k n < RnLimitRowCode.value 1 :=
  RnSharedRootJump.value_lt_first_sibling hR hk n

example {rows : Rows} (hR : presents (· ≤ 2) false rows)
    {ms ns : List ℕ} (hms : ms≠[]) (hns : ns≠[]) (n m : ℕ) :
    U.t (RnCrossBlockSource.rootedSource ms n) <
      U.t (RnCrossBlockSource.rootedSource ns m) ↔
    canonicalValue 2 (RnSharedRootSource.encode ms n) <
      canonicalValue 2 (RnSharedRootSource.encode ns m) :=
  RnSharedRootSource.rooted_rank_value_lt_iff hR hms hns n m

example {rows : Rows} (hR : presents (· ≤ 2) false rows)
    {ms ns : List ℕ} (hms : ms≠[]) (hns : ns≠[]) (n m : ℕ) :
    U.t (RnCompositionalSource.source ms n) =
      U.t (RnCrossBlockSource.rootedSource ns m) ↔
    canonicalValue 2 (RnCompositionalComparison.encode ms n) =
      canonicalValue 2 (RnSharedRootSource.encode ns m) :=
  RnSharedRootSource.serial_rooted_rank_eq_iff hR hms hns n m

example (p : RnSharedRootBoundary.Key) : pattern 2 (RnSharedRootBoundary.code p) :=
  RnSharedRootBoundary.code_pattern p

example (p : RnSharedRootBoundary.Key) :
    HasRankU (RnSharedRootBoundary.source p) (RnSharedRootBoundary.rank p) :=
  RnSharedRootBoundary.source_rank p

example {rows : Rows} (hR : presents (· ≤ 2) false rows)
    (p q : RnSharedRootBoundary.Key) :
    U.t (RnSharedRootBoundary.source p) < U.t (RnSharedRootBoundary.source q) ↔
    canonicalValue 2 (RnSharedRootBoundary.code p) <
      canonicalValue 2 (RnSharedRootBoundary.code q) :=
  RnSharedRootBoundary.source_code_lt_iff hR p q

example {rows : Rows} (hR : presents (· ≤ 2) false rows)
    (p q : RnSharedRootBoundary.Key) :
    U.t (RnSharedRootBoundary.source p) = U.t (RnSharedRootBoundary.source q) ↔
    canonicalValue 2 (RnSharedRootBoundary.code p) =
      canonicalValue 2 (RnSharedRootBoundary.code q) :=
  RnSharedRootBoundary.source_code_eq_iff hR p q

example {rows : Rows} (hR : presents (· ≤ 2) false rows)
    (p q : RnSharedRootBoundary.Key) :
    U.t (RnSharedRootBoundary.source p) ≤ U.t (RnSharedRootBoundary.source q) ↔
    canonicalValue 2 (RnSharedRootBoundary.code p) ≤
      canonicalValue 2 (RnSharedRootBoundary.code q) :=
  RnSharedRootBoundary.source_code_le_iff hR p q

example {rows : Rows} (hR : presents (· ≤ 2) false rows)
    (p : RnSharedRootBoundary.Key) :
    RnSharedRootBoundary.value p < RnLimitIterationCode.iterationSup :=
  RnSharedRootBoundary.value_lt_iterationSup hR p

/-- info: true -/
#guard_msgs in
#eval decide (rel (RnSharedRootCode.sharedCode 2 0) 1 0 6)
/-- info: false -/
#guard_msgs in
#eval decide (rel (RnSharedRootCode.sharedCode 2 0) 1 2 5)
/-- info: true -/
#guard_msgs in
#eval decide (rel (RnSharedRootCode.sharedCode 2 0) 2 2 3)
/-- info: false -/
#guard_msgs in
#eval decide (rel (RnSharedRootCode.sharedCode 2 0) 2 3 4)
/-- info: false -/
#guard_msgs in
#eval decide (rel (RnSharedRootCode.sharedCode 2 1) 1 0 7)
/-- info: true -/
#guard_msgs in
#eval decide (rel (RnSharedRootCode.sharedCode 2 1) 1 7 7)

open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  let prefixes := #[
    `LogicUnity.CrossRepo.RnRootedMinima,
    `LogicUnity.CrossRepo.RnRootedCodes,
    `LogicUnity.CrossRepo.RnSharedRootCode,
    `LogicUnity.CrossRepo.RnSharedRootComparison,
    `LogicUnity.CrossRepo.RnSharedRootMinima,
    `LogicUnity.CrossRepo.RnSharedRootJump,
    `LogicUnity.CrossRepo.RnSharedRootSource,
    `LogicUnity.CrossRepo.RnSharedRootBoundary]
  let required := #[
    `LogicUnity.CrossRepo.RnRootedMinima.rootPat,
    `LogicUnity.CrossRepo.RnRootedMinima.rootMap,
    `LogicUnity.CrossRepo.RnRootedMinima.rootMap_zero,
    `LogicUnity.CrossRepo.RnRootedMinima.rootMap_succ,
    `LogicUnity.CrossRepo.RnRootedMinima.cov_root_tail,
    `LogicUnity.CrossRepo.RnRootedMinima.cov_root_reach,
    `LogicUnity.CrossRepo.RnRootedMinima.cov_rootMap,
    `LogicUnity.CrossRepo.RnRootedMinima.rootMap_le,
    `LogicUnity.CrossRepo.RnRootedMinima.isLeast_root,
    `LogicUnity.CrossRepo.RnRootedMinima.isLeastAbove_root,
    `LogicUnity.CrossRepo.RnRootedMinima.minimumMap_of_isLeast,
    `LogicUnity.CrossRepo.RnRootedMinima.minimumAbove_of_isLeast,
    `LogicUnity.CrossRepo.RnRootedMinima.minimumMap_root,
    `LogicUnity.CrossRepo.RnRootedMinima.minimumAbove_root,
    `LogicUnity.CrossRepo.RnRootedMinima.Rooted.nonempty,
    `LogicUnity.CrossRepo.RnRootedMinima.Rooted.greatest,
    `LogicUnity.CrossRepo.RnRootedMinima.rooted_exists_isLeastAbove,
    `LogicUnity.CrossRepo.RnRootedMinima.rooted_minimumAbove_isLeast,
    `LogicUnity.CrossRepo.RnRootedMinima.rooted_exists_isLeast,
    `LogicUnity.CrossRepo.RnRootedMinima.rooted_minimumMap_isLeast,
    `LogicUnity.CrossRepo.RnRootedMinima.rooted_of_reachSerial,
    `LogicUnity.CrossRepo.RnRootedMinima.rooted_of_serial,
    `LogicUnity.CrossRepo.RnRootedCodes.coded_isLeast_of_coverable,
    `LogicUnity.CrossRepo.RnRootedCodes.coded_isLeast,
    `LogicUnity.CrossRepo.RnRootedCodes.coded_minimum_attains_canonical,
    `LogicUnity.CrossRepo.RnRootedCodes.coded_unique,
    `LogicUnity.CrossRepo.RnRootedCodes.rooted_minimumMap_root,
    `LogicUnity.CrossRepo.RnRootedCodes.rooted_minimumAbove_root,
    `LogicUnity.CrossRepo.RnRootedCodes.coded_isLeast_of_equivalent_coverable,
    `LogicUnity.CrossRepo.RnRootedCodes.coded_isLeast_of_equivalent,
    `LogicUnity.CrossRepo.RnSharedRootCode.first,
    `LogicUnity.CrossRepo.RnSharedRootCode.second,
    `LogicUnity.CrossRepo.RnSharedRootCode.sharedCode,
    `LogicUnity.CrossRepo.RnSharedRootCode.sharedCode_size,
    `LogicUnity.CrossRepo.RnSharedRootCode.sharedCode_first,
    `LogicUnity.CrossRepo.RnSharedRootCode.sharedCode_second,
    `LogicUnity.CrossRepo.RnSharedRootCode.sharedCode_pattern,
    `LogicUnity.CrossRepo.RnSharedRootCode.sharedCode_coverable,
    `LogicUnity.CrossRepo.RnSharedRootCode.value,
    `LogicUnity.CrossRepo.RnSharedRootCode.value_spec,
    `LogicUnity.CrossRepo.RnSharedRootComparison.Realizes,
    `LogicUnity.CrossRepo.RnSharedRootComparison.top,
    `LogicUnity.CrossRepo.RnSharedRootComparison.top_greatest,
    `LogicUnity.CrossRepo.RnSharedRootComparison.toCodeIndex,
    `LogicUnity.CrossRepo.RnSharedRootComparison.fromCodeIndex,
    `LogicUnity.CrossRepo.RnSharedRootComparison.realizes_of_covers,
    `LogicUnity.CrossRepo.RnSharedRootComparison.covers_of_realizes,
    `LogicUnity.CrossRepo.RnSharedRootComparison.value_attained,
    `LogicUnity.CrossRepo.RnSharedRootComparison.value_le,
    `LogicUnity.CrossRepo.RnSharedRootComparison.prefixIndex,
    `LogicUnity.CrossRepo.RnSharedRootComparison.realizes_prefix,
    `LogicUnity.CrossRepo.RnSharedRootComparison.value_tail_strict,
    `LogicUnity.CrossRepo.RnSharedRootComparison.tailLabel,
    `LogicUnity.CrossRepo.RnSharedRootComparison.tailLabel_realizes,
    `LogicUnity.CrossRepo.RnSharedRootComparison.tailLabel_top,
    `LogicUnity.CrossRepo.RnSharedRootComparison.value_le_tail,
    `LogicUnity.CrossRepo.RnSharedRootComparison.value_count_strict,
    `LogicUnity.CrossRepo.RnSharedRootComparison.value_lt_iff,
    `LogicUnity.CrossRepo.RnSharedRootComparison.cmp_value_lt,
    `LogicUnity.CrossRepo.RnSharedRootComparison.value_eq_iff,
    `LogicUnity.CrossRepo.RnSharedRootComparison.value_le_iff,
    `LogicUnity.CrossRepo.RnSharedRootComparison.cmp_value_eq,
    `LogicUnity.CrossRepo.RnSharedRootComparison.cmp_value_gt,
    `LogicUnity.CrossRepo.RnSharedRootComparison.value_tail_eq,
    `LogicUnity.CrossRepo.RnSharedRootMinima.baseDiagram,
    `LogicUnity.CrossRepo.RnSharedRootMinima.baseDiagram_size,
    `LogicUnity.CrossRepo.RnSharedRootMinima.fromFlat,
    `LogicUnity.CrossRepo.RnSharedRootMinima.toFlat,
    `LogicUnity.CrossRepo.RnSharedRootMinima.toFlat_fromFlat,
    `LogicUnity.CrossRepo.RnSharedRootMinima.fromFlat_toFlat,
    `LogicUnity.CrossRepo.RnSharedRootMinima.base_cov_iff,
    `LogicUnity.CrossRepo.RnSharedRootMinima.baseDiagram_rooted,
    `LogicUnity.CrossRepo.RnSharedRootMinima.baseDiagram_coverable,
    `LogicUnity.CrossRepo.RnSharedRootMinima.base_exists_isLeast,
    `LogicUnity.CrossRepo.RnSharedRootMinima.baseMinimum,
    `LogicUnity.CrossRepo.RnSharedRootMinima.baseMinimum_isLeast,
    `LogicUnity.CrossRepo.RnSharedRootMinima.tailLabel_isLeast,
    `LogicUnity.CrossRepo.RnSharedRootMinima.leastLabels,
    `LogicUnity.CrossRepo.RnSharedRootMinima.leastLabels_isLeast,
    `LogicUnity.CrossRepo.RnSharedRootMinima.leastCodeLabels,
    `LogicUnity.CrossRepo.RnSharedRootMinima.leastCodeLabels_isLeast,
    `LogicUnity.CrossRepo.RnSharedRootMinima.codeMinimum_eq_leastCodeLabels,
    `LogicUnity.CrossRepo.RnSharedRootMinima.codeMinimum_isLeast,
    `LogicUnity.CrossRepo.RnSharedRootMinima.codeMinimum_attains_value,
    `LogicUnity.CrossRepo.RnSharedRootJump.rootIndex,
    `LogicUnity.CrossRepo.RnSharedRootJump.roofIndex,
    `LogicUnity.CrossRepo.RnSharedRootJump.unitIndex,
    `LogicUnity.CrossRepo.RnSharedRootJump.unit_prefix_cov,
    `LogicUnity.CrossRepo.RnSharedRootJump.old_value_lt_root,
    `LogicUnity.CrossRepo.RnSharedRootJump.old_value_lt_value,
    `LogicUnity.CrossRepo.RnSharedRootJump.unit_above_anchor_of_pair,
    `LogicUnity.CrossRepo.RnSharedRootJump.units_cofinal_of_pair_crossing,
    `LogicUnity.CrossRepo.RnSharedRootJump.unitStackAbove_below_of_cofinal,
    `LogicUnity.CrossRepo.RnSharedRootJump.value_lt_crossing_pair_source,
    `LogicUnity.CrossRepo.RnSharedRootJump.value_lt_first_sibling,
    `LogicUnity.CrossRepo.RnSharedRootSource.one_pairTail,
    `LogicUnity.CrossRepo.RnSharedRootSource.value_one_number,
    `LogicUnity.CrossRepo.RnSharedRootSource.value_one,
    `LogicUnity.CrossRepo.RnSharedRootSource.encode,
    `LogicUnity.CrossRepo.RnSharedRootSource.encode_pattern,
    `LogicUnity.CrossRepo.RnSharedRootSource.rooted_rank_value_lt_iff,
    `LogicUnity.CrossRepo.RnSharedRootSource.rooted_rank_value_eq_iff,
    `LogicUnity.CrossRepo.RnSharedRootSource.rooted_rank_value_le_iff,
    `LogicUnity.CrossRepo.RnSharedRootSource.cmp_rooted_source_lt,
    `LogicUnity.CrossRepo.RnSharedRootSource.rootedSource_leaf,
    `LogicUnity.CrossRepo.RnSharedRootSource.encode_cons,
    `LogicUnity.CrossRepo.RnSharedRootSource.encode_leaf_value,
    `LogicUnity.CrossRepo.RnSharedRootSource.serial_rooted_rank_lt_iff,
    `LogicUnity.CrossRepo.RnSharedRootSource.serial_rooted_rank_eq_iff,
    `LogicUnity.CrossRepo.RnSharedRootSource.serial_rooted_rank_le_iff,
    `LogicUnity.CrossRepo.RnSharedRootSource.rooted_value_lt_first_sibling,
    `LogicUnity.CrossRepo.RnSharedRootBoundary.source,
    `LogicUnity.CrossRepo.RnSharedRootBoundary.code,
    `LogicUnity.CrossRepo.RnSharedRootBoundary.rank,
    `LogicUnity.CrossRepo.RnSharedRootBoundary.value,
    `LogicUnity.CrossRepo.RnSharedRootBoundary.source_value,
    `LogicUnity.CrossRepo.RnSharedRootBoundary.source_rank,
    `LogicUnity.CrossRepo.RnSharedRootBoundary.code_pattern,
    `LogicUnity.CrossRepo.RnSharedRootBoundary.value_spec,
    `LogicUnity.CrossRepo.RnSharedRootBoundary.serial_rank_lt_rooted,
    `LogicUnity.CrossRepo.RnSharedRootBoundary.rooted_rank_lt_iteration,
    `LogicUnity.CrossRepo.RnSharedRootBoundary.serial_rank_lt_iteration,
    `LogicUnity.CrossRepo.RnSharedRootBoundary.serial_value_lt_rooted,
    `LogicUnity.CrossRepo.RnSharedRootBoundary.rooted_value_lt_iteration,
    `LogicUnity.CrossRepo.RnSharedRootBoundary.serial_value_lt_iteration,
    `LogicUnity.CrossRepo.RnSharedRootBoundary.rank_value_lt_iff,
    `LogicUnity.CrossRepo.RnSharedRootBoundary.rank_value_le_iff,
    `LogicUnity.CrossRepo.RnSharedRootBoundary.rank_value_eq_iff,
    `LogicUnity.CrossRepo.RnSharedRootBoundary.source_code_lt_iff,
    `LogicUnity.CrossRepo.RnSharedRootBoundary.source_code_eq_iff,
    `LogicUnity.CrossRepo.RnSharedRootBoundary.source_code_le_iff,
    `LogicUnity.CrossRepo.RnSharedRootBoundary.value_lt_iterationSup]
  for name in required do
    match env.find? name with
    | some (.thmInfo _) | some (.defnInfo _) =>
      let unexpected := (← collectAxioms name).filter (!allowed.contains ·)
      unless unexpected.isEmpty do
        throwError "Unexpected axioms in required interface {name}: {unexpected}"
    | _ => throwError "Required interface missing or wrong kind: {name}"
  let mut checked : Nat := 0
  let mut theoremChecked : Nat := 0
  let mut privateChecked : Nat := 0
  for taskPrefix in prefixes do
    let mut namespaceCount : Nat := 0
    let mut namespacePrivateCount : Nat := 0
    for (name, info) in env.constants.toList do
      if taskPrefix.isPrefixOf (privateToUserName name) then
        if let .axiomInfo _ := info then
          throwError "Unexpected axiom declaration: {name}"
        if info.isTheorem then
          theoremChecked := theoremChecked+1
        if info.isTheorem || info.isDefinition then
          let unexpected := (← collectAxioms name).filter (!allowed.contains ·)
          unless unexpected.isEmpty do
            throwError "Unexpected axioms in {name}: {unexpected}"
          namespaceCount := namespaceCount+1
          if isPrivateName name then
            namespacePrivateCount := namespacePrivateCount+1
    if namespaceCount = 0 then
      throwError "No declarations in required namespace {taskPrefix}"
    logInfo m!"Shared-root audit: {namespaceCount} declarations ({namespacePrivateCount} private) in {taskPrefix}"
    checked := checked+namespaceCount
    privateChecked := privateChecked+namespacePrivateCount
  if checked < required.size then
    throwError "Audit found fewer declarations than required interfaces"
  logInfo m!"Shared-root audit passed: {checked} declarations, {theoremChecked} theorems, {privateChecked} private, {required.size} required; allowed propext, Classical.choice, Quot.sound"

