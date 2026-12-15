import LogicUnity.CrossRepo.RnLimitIterationAlgorithm
import Lean

/-! Enforced acceptance for literal unit iterations and the target limit gap. -/

namespace LogicUnity.CrossRepo.RnLimitIterationAudit

open OriginalProblems.Patterns Ordinal Order
open Proofs.N61
open LogicUnity.TrackA
open LogicUnity.CrossRepo
open RnCorrespondenceCap RnWrappingMinima RnTopTargetMinima
open RnLimitRowCode RnLimitIterationSource RnLimitIterationCode
open RnLimitIterationAlgorithm

example (k : ℕ) : repeated k 0 = source k := repeated_zero k

example (n : ℕ) : HasRankU (repeated 0 n) (ε_ (n : Ord)) :=
  first_repeated_rank n

example (k : ℕ) : U.t (source (k+1)) = ε_ ((ω : Ord)^((k+1 : ℕ) : Ord)) :=
  limitRow_value_succ k

example (k n m : ℕ) :
    U.E m (repeated k n) =
      enclose (U.repUnit (2^m) (U.repUnit n .nil (leaves (k+1))) (leaves k)) :=
  repeated_E k n m

example (m : ℕ) : U.E m (source 1) = repeated 0 (2^m-1) :=
  limitRow_E 0 m

example (m : ℕ) : HasRankU (U.E m (source 1)) (ε_ ((2^m-1 : ℕ) : Ord)) :=
  first_limitRow_E_rank m

example : (⨆ m : ℕ, U.t (repeated 0 (2^(m+1)-1))) = ε_ (ω : Ord) :=
  first_repeated_cofinal

example (k n l m : ℕ) :
    U.t (repeated k n) < U.t (repeated l m) ↔ k<l ∨ k=l ∧ n<m :=
  repeated_lt_iff k n l m

example {rows : Rows} (hR : presents (·≤2) false rows) (n m : ℕ) :
    U.t (repeated 0 n) < U.t (repeated 0 m) ↔
      canonicalValue 2 (encode n)<canonicalValue 2 (encode m) :=
  RnLimitIterationCode.rank_lt_iff_value_lt hR n m

example {rows : Rows} (hR : presents (·≤2) false rows) (n m : ℕ) :
    U.t (repeated 0 n) ≤ U.t (repeated 0 m) ↔
      canonicalValue 2 (encode n)≤canonicalValue 2 (encode m) :=
  RnLimitIterationCode.rank_le_iff_value_le hR n m

example {rows : Rows} (hR : presents (·≤2) false rows) (n m : ℕ) :
    U.t (repeated 0 n) = U.t (repeated 0 m) ↔
      canonicalValue 2 (encode n)=canonicalValue 2 (encode m) :=
  RnLimitIterationCode.rank_eq_iff_value_eq hR n m

example {rows : Rows} (hR : presents (fun _ => True) true rows)
    {r c b d : Ord} (hrc : r<c) (hcb : c<b) (hbd : b<d) (hd : IsSuccLimit d)
    (hrd : rows 1 r d) (hcd : rows 1 c d) (hpair : rows 2 c b) (n : ℕ) :
    Cov rows (diagram n) (spanLabels r c b n) :=
  cov_of_pair_reaching_limit hR trivial trivial hrc hcb hbd hd hrd hcd hpair n

example {rows : Rows} (hR : presents (·≤2) false rows) {k n : ℕ} (hk : 2≤k)
    {f : Fin (3*k+n) → Ord} (hf : RnCrossBlockComparison.Realizes rows k n f) (l : ℕ) :
    minimumMap rows (diagram l) (unitSource l) ≤ f ⟨1,by omega⟩ :=
  sibling_source_le_chain_first_source hR hk hf l

example {rows : Rows} (hR : presents (·≤2) false rows) {k n : ℕ} (hk : 2≤k)
    {f : Fin (3*k+n) → Ord} (hf : RnCrossBlockComparison.Realizes rows k n f)
    (l m : ℕ) : value l+(m : Ord)<f ⟨1,by omega⟩ :=
  sibling_value_add_nat_lt_chain_first_source hR hk hf l m

example {rows : Rows} (hR : presents (·≤2) false rows) {k : ℕ} (hk : 2≤k)
    (n : ℕ) : iterationSup<RnCrossBlockCode.value k n :=
  iterationSup_lt_chain_value hR hk n

example {rows : Rows} (hR : presents (·≤2) false rows) (n : ℕ) :
    value n < iterationSup := value_lt_iterationSup hR n

example {rows : Rows} (hR : presents (·≤2) false rows) :
    (⨆ m : ℕ, value (2^(m+1)-1)) = iterationSup := E_value_iSup hR

example {rows : Rows} (hR : presents (·≤2) false rows) (k : ℕ) :
    ¬ ∃ H : Ord → Ord, Monotone H ∧
      (∀ n, H (U.t (repeated 0 n))=value n) ∧ H (U.t (source 1))=value k :=
  no_finite_sibling_limit hR k

example {rows : Rows} (hR : presents (·≤2) false rows) :
    ¬ ∃ H : Ord → Ord,
      (∀ n, H (U.t (repeated 0 n))=value n) ∧
      H (U.t (source 1))=(⨆ m : ℕ, H (U.t (U.E (m+1) (source 1)))) ∧
      H (U.t (source 1))=RnCrossBlockCode.value 2 0 :=
  no_full_chain_E_limit hR (by decide) 0

example (u : U) (n : ℕ) : read u=some n ↔ u=repeated 0 n := read_iff u n

example {u : U} {c : ℕ} (h : encodeSource u=some c) : pattern 2 c :=
  encoded_pattern h

example {u v : U} {n m : ℕ} (hu : read u=some n) (hv : read v=some m) :
    compareSource u v=some .lt ↔ U.t u<U.t v :=
  compareSource_lt_rank hu hv

example {rows : Rows} (hR : presents (·≤2) false rows)
    {u v : U} {n m : ℕ} (hu : read u=some n) (hv : read v=some m) :
    compareSource u v=some .eq ↔
      canonicalValue 2 (encode n)=canonicalValue 2 (encode m) :=
  compareSource_eq_value hR hu hv

example (n m : ℕ) : read (U.E m (repeated 0 n))=none :=
  read_repeated_E_none n m

example (ζ : Ord) (k n : ℕ) :
    (ε_ ζ)^(k : Ord)+(n : Ord) < ε_ (ζ+1) :=
  epsilon_nat_power_add_lt_succ ζ k n

example {j : ℕ} (hj : 0<j) (k n : ℕ) :
    ε₀^(k : Ord)+(n : Ord) < U.t (repeated 0 j) :=
  finite_root_lt_repeated hj k n

/-- info: true -/
#guard_msgs in
#eval decide (read (repeated 0 3) = some 3)

/-- info: true -/
#guard_msgs in
#eval decide (read (U.E 3 (source 1)) = some 7)

/-- info: false -/
#guard_msgs in
#eval (read (source 1)).isSome

/-- info: false -/
#guard_msgs in
#eval (read (.child .nil (RnCompositionalSource.units [0,0]))).isSome

/-- info: false -/
#guard_msgs in
#eval (read (U.E 1 (repeated 0 1))).isSome

/-- info: true -/
#guard_msgs in
#eval decide (encodeSource (U.E 2 (source 1)) = some (siblingCode 3))

/-- info: true -/
#guard_msgs in
#eval decide (compareSource (repeated 0 1) (repeated 0 3) = some .lt)

/-- info: true -/
#guard_msgs in
#eval decide (compareSource (repeated 0 3) (repeated 0 1) = some .gt)

/-- info: true -/
#guard_msgs in
#eval decide (compareSource (repeated 0 2) (repeated 0 2) = some .eq)

end LogicUnity.CrossRepo.RnLimitIterationAudit

open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let prefixes : Array Name := #[`LogicUnity.CrossRepo.RnLimitIterationSource, `LogicUnity.CrossRepo.RnLimitIterationCode, `LogicUnity.CrossRepo.RnLimitIterationAlgorithm]
  let required : Array Name := #[
    `LogicUnity.CrossRepo.RnLimitIterationSource.enclose,
    `LogicUnity.CrossRepo.RnLimitIterationSource.repeated,
    `LogicUnity.CrossRepo.RnLimitIterationSource.repeated_zero,
    `LogicUnity.CrossRepo.RnLimitIterationSource.repeated_next,
    `LogicUnity.CrossRepo.RnLimitIterationSource.repeated_value,
    `LogicUnity.CrossRepo.RnLimitIterationSource.repeated_rank,
    `LogicUnity.CrossRepo.RnLimitIterationSource.repUnit_noEmpty,
    `LogicUnity.CrossRepo.RnLimitIterationSource.repeated_noEmpty,
    `LogicUnity.CrossRepo.RnLimitIterationSource.repeated_unitCount,
    `LogicUnity.CrossRepo.RnLimitIterationSource.repeated_E,
    `LogicUnity.CrossRepo.RnLimitIterationSource.repeated_E_value,
    `LogicUnity.CrossRepo.RnLimitIterationSource.limitRow_E,
    `LogicUnity.CrossRepo.RnLimitIterationSource.repeated_strictMono,
    `LogicUnity.CrossRepo.RnLimitIterationSource.repeated_lt_next_limitRow,
    `LogicUnity.CrossRepo.RnLimitIterationSource.repeated_count_separation,
    `LogicUnity.CrossRepo.RnLimitIterationSource.repeated_lt_iff,
    `LogicUnity.CrossRepo.RnLimitIterationSource.J_one_iter_zero,
    `LogicUnity.CrossRepo.RnLimitIterationSource.first_repeated_value,
    `LogicUnity.CrossRepo.RnLimitIterationSource.first_repeated_rank,
    `LogicUnity.CrossRepo.RnLimitIterationSource.limitRow_value_succ,
    `LogicUnity.CrossRepo.RnLimitIterationSource.first_limitRow_value,
    `LogicUnity.CrossRepo.RnLimitIterationSource.first_limitRow_rank,
    `LogicUnity.CrossRepo.RnLimitIterationSource.first_limitRow_E_rank,
    `LogicUnity.CrossRepo.RnLimitIterationSource.first_limitRow_E_value,
    `LogicUnity.CrossRepo.RnLimitIterationSource.first_repeated_cofinal,
    `LogicUnity.CrossRepo.RnLimitIterationSource.first_limitRow_E_lt,
    `LogicUnity.CrossRepo.RnLimitIterationSource.epsilon_nat_power_add_lt_succ,
    `LogicUnity.CrossRepo.RnLimitIterationSource.finite_root_lt_repeated,
    `LogicUnity.CrossRepo.RnLimitIterationCode.encode,
    `LogicUnity.CrossRepo.RnLimitIterationCode.encode_pattern,
    `LogicUnity.CrossRepo.RnLimitIterationCode.encode_size,
    `LogicUnity.CrossRepo.RnLimitIterationCode.encode_value_spec,
    `LogicUnity.CrossRepo.RnLimitIterationCode.rank_lt_iff_value_lt,
    `LogicUnity.CrossRepo.RnLimitIterationCode.rank_le_iff_value_le,
    `LogicUnity.CrossRepo.RnLimitIterationCode.rank_eq_iff_value_eq,
    `LogicUnity.CrossRepo.RnLimitIterationCode.E_encoding,
    `LogicUnity.CrossRepo.RnLimitIterationCode.unit_constructor,
    `LogicUnity.CrossRepo.RnLimitIterationCode.spanLabels,
    `LogicUnity.CrossRepo.RnLimitIterationCode.spanLabels_source,
    `LogicUnity.CrossRepo.RnLimitIterationCode.spanLabels_top,
    `LogicUnity.CrossRepo.RnLimitIterationCode.spanLabels_strictMono,
    `LogicUnity.CrossRepo.RnLimitIterationCode.spanLabels_below,
    `LogicUnity.CrossRepo.RnLimitIterationCode.cov_of_pair_reaching_limit,
    `LogicUnity.CrossRepo.RnLimitIterationCode.sibling_source_le_chain_first_source,
    `LogicUnity.CrossRepo.RnLimitIterationCode.sibling_value_add_nat_lt_chain_first_source,
    `LogicUnity.CrossRepo.RnLimitIterationCode.iterationSup,
    `LogicUnity.CrossRepo.RnLimitIterationCode.iterationSup_le_chain_first_source,
    `LogicUnity.CrossRepo.RnLimitIterationCode.iterationSup_lt_chain_value,
    `LogicUnity.CrossRepo.RnLimitIterationCode.value_lt_iterationSup,
    `LogicUnity.CrossRepo.RnLimitIterationCode.E_value_iSup,
    `LogicUnity.CrossRepo.RnLimitIterationCode.no_finite_sibling_limit,
    `LogicUnity.CrossRepo.RnLimitIterationCode.E_continuity_forces_iterationSup,
    `LogicUnity.CrossRepo.RnLimitIterationCode.no_full_chain_E_limit,
    `LogicUnity.CrossRepo.RnLimitIterationAlgorithm.readBody,
    `LogicUnity.CrossRepo.RnLimitIterationAlgorithm.readBody_rep,
    `LogicUnity.CrossRepo.RnLimitIterationAlgorithm.readBody_sound,
    `LogicUnity.CrossRepo.RnLimitIterationAlgorithm.readBody_iff,
    `LogicUnity.CrossRepo.RnLimitIterationAlgorithm.read,
    `LogicUnity.CrossRepo.RnLimitIterationAlgorithm.read_repeated,
    `LogicUnity.CrossRepo.RnLimitIterationAlgorithm.read_sound,
    `LogicUnity.CrossRepo.RnLimitIterationAlgorithm.read_iff,
    `LogicUnity.CrossRepo.RnLimitIterationAlgorithm.read_E,
    `LogicUnity.CrossRepo.RnLimitIterationAlgorithm.read_limit_none,
    `LogicUnity.CrossRepo.RnLimitIterationAlgorithm.read_repeated_E_none,
    `LogicUnity.CrossRepo.RnLimitIterationAlgorithm.encodeSource,
    `LogicUnity.CrossRepo.RnLimitIterationAlgorithm.encodeSource_repeated,
    `LogicUnity.CrossRepo.RnLimitIterationAlgorithm.encodeSource_E,
    `LogicUnity.CrossRepo.RnLimitIterationAlgorithm.encoded_pattern,
    `LogicUnity.CrossRepo.RnLimitIterationAlgorithm.read_rank,
    `LogicUnity.CrossRepo.RnLimitIterationAlgorithm.compareSource,
    `LogicUnity.CrossRepo.RnLimitIterationAlgorithm.compareSource_lt_rank,
    `LogicUnity.CrossRepo.RnLimitIterationAlgorithm.compareSource_eq_rank,
    `LogicUnity.CrossRepo.RnLimitIterationAlgorithm.compareSource_gt_rank,
    `LogicUnity.CrossRepo.RnLimitIterationAlgorithm.compareSource_lt_value,
    `LogicUnity.CrossRepo.RnLimitIterationAlgorithm.compareSource_eq_value,
    `LogicUnity.CrossRepo.RnLimitIterationAlgorithm.compareSource_gt_value]
  for name in required do
    match env.find? name with
    | some (.thmInfo _) | some (.defnInfo _) =>
      let bad := (← collectAxioms name).filter (!allowed.contains ·)
      unless bad.isEmpty do throwError "Unexpected axioms in {name}: {bad}"
    | _ => throwError "Required interface missing: {name}"
  let mut checked : Nat := 0
  let mut theoremCount : Nat := 0
  let mut privateCount : Nat := 0
  for taskPrefix in prefixes do
    let mut count : Nat := 0
    for (name, info) in env.constants.toList do
      if taskPrefix.isPrefixOf (privateToUserName name) then
        if let .axiomInfo _ := info then throwError "Declared axiom: {name}"
        if info.isTheorem then theoremCount := theoremCount + 1
        if info.isTheorem || info.isDefinition then
          let bad := (← collectAxioms name).filter (!allowed.contains ·)
          unless bad.isEmpty do throwError "Unexpected axioms in {name}: {bad}"
          if isPrivateName name then privateCount := privateCount + 1
          count := count + 1
    if count = 0 then throwError "Empty task namespace {taskPrefix}"
    logInfo m!"Limit-iteration audit: {count} declarations in {taskPrefix}"
    checked := checked + count
  if checked < required.size then throwError "Too few audited declarations"
  logInfo m!"Limit-iteration audit passed: {checked} declarations, {theoremCount} theorems, {privateCount} private declarations, {required.size} required interfaces, 26 typed examples, 9 guarded executions; allowed axioms propext, Classical.choice, Quot.sound"
