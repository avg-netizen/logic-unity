import Lean
import LogicUnity.CrossRepo.RnCrossBlockSource
import LogicUnity.CrossRepo.RnCrossBlockMinima

/-! Typed original-code, rank, crossing, and minimum examples. -/

namespace LogicUnity.CrossRepo.RnCrossBlockAudit

open OriginalProblems.Patterns Ordinal
open LogicUnity.TrackA
open LogicUnity.CrossRepo.RnCodedMinima
open LogicUnity.CrossRepo.RnCompositionalSource
open LogicUnity.CrossRepo.RnCrossBlockCode
open LogicUnity.CrossRepo.RnCrossBlockComparison
open LogicUnity.CrossRepo.RnCrossBlockJump
open LogicUnity.CrossRepo.RnCrossBlockSource
open LogicUnity.CrossRepo.RnCrossBlockMinima
open Proofs.N61

example : pattern 2 (chainCode 2 4) := chainCode_pattern (by decide)

example : rel (chainCode 2 0) 1 0 5 := by
  rw [chainCode_first (by decide) (by decide)]
  decide

example : ¬ rel (RnCompositionalCode.serialCode 2 0) 1 0 5 := by
  rw [RnCompositionalCode.serialCode_first (by decide) (by decide)]
  decide

example : rel (chainCode 2 0) 2 4 5 := by
  rw [chainCode_second (by decide) (by decide)]
  decide

example {rows : Rows} (hR : presents (· ≤ 2) false rows) (n : ℕ) :
    value 2 n = value 2 0 + (n : Ord) := value_tail_eq hR (by decide) n

example {rows : Rows} (hR : presents (· ≤ 2) false rows) (n m : ℕ) :
    value 2 n < value 3 m := value_count_strict hR (by decide) (by decide) n m

example {rows : Rows} (hR : presents (· ≤ 2) false rows) (l m : ℕ) (hl : 0 < l) :
    RnCompositionalCode.value l m < value 2 0 :=
  old_value_lt_value hR (by decide) 0 l m hl

example {rows : Rows} (hR : presents (· ≤ 2) false rows) (n l m : ℕ) (hl : 0 < l) :
    RnCompositionalCode.value l m <
      codeMinimum rows (chainCode 3 n) (toCodeIndex 3 n (rootIndex 3 n (by decide))) :=
  old_value_lt_root_minimum hR (by decide) n l m hl

example : U.t (rootedSource [4, 9] 7) = ε₀ ^ (2 : Ordinal) + 7 := by
  rw [rootedSource_value, rootedKeyValue_power]
  rfl

example (n : ℕ) : rootedSource [3] n = source [4] n :=
  rootedSource_singleton 3 n

example {rows : Rows} (hR : presents (· ≤ 2) false rows) (n : ℕ) :
    IsLeast {f | covers rows 2 (chainCode 2 n) f} (codeMinimum rows (chainCode 2 n)) :=
  codeMinimum_isLeast hR (by decide) n

example {rows : Rows} (hR : presents (· ≤ 2) false rows) (n m : ℕ) :
    U.t (source [2, 3, 5] n) < U.t (rootedSource [7, 11] m) ↔
      canonicalValue 2 (RnCompositionalComparison.encode [2, 3, 5] n) <
        canonicalValue 2 (RnCrossBlockSource.encode [7, 11] m) :=
  serial_rooted_rank_lt_iff hR (by decide) (by decide) n m

 /-- info: true -/
#guard_msgs in
#eval rawRowBit (chainCode 2 0) 1 0 5
 /-- info: false -/
#guard_msgs in
#eval rawRowBit (RnCompositionalCode.serialCode 2 0) 1 0 5
 /-- info: true -/
#guard_msgs in
#eval rawRowBit (chainCode 2 0) 2 1 2
 /-- info: false -/
#guard_msgs in
#eval rawRowBit (chainCode 2 0) 2 1 5
 /-- info: false -/
#guard_msgs in
#eval rawRowBit (chainCode 2 3) 1 2 7
 /-- info: true -/
#guard_msgs in
#eval rawRowBit (chainCode 2 3) 1 7 7

end LogicUnity.CrossRepo.RnCrossBlockAudit

open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let prefixes : Array Name := #[`LogicUnity.CrossRepo.RnCrossBlockCode, `LogicUnity.CrossRepo.RnCrossBlockComparison, `LogicUnity.CrossRepo.RnCrossBlockJump, `LogicUnity.CrossRepo.RnCrossBlockSource, `LogicUnity.CrossRepo.RnCrossBlockMinima]
  let required : Array Name := #[
    `LogicUnity.CrossRepo.RnCrossBlockCode.first,
    `LogicUnity.CrossRepo.RnCrossBlockCode.chainCode,
    `LogicUnity.CrossRepo.RnCrossBlockCode.chainCode_size,
    `LogicUnity.CrossRepo.RnCrossBlockCode.chainCode_first,
    `LogicUnity.CrossRepo.RnCrossBlockCode.chainCode_second,
    `LogicUnity.CrossRepo.RnCrossBlockCode.chainCode_pattern,
    `LogicUnity.CrossRepo.RnCrossBlockCode.chainCode_coverable,
    `LogicUnity.CrossRepo.RnCrossBlockCode.value,
    `LogicUnity.CrossRepo.RnCrossBlockCode.value_spec,
    `LogicUnity.CrossRepo.RnCrossBlockCode.chainCode_one,
    `LogicUnity.CrossRepo.RnCrossBlockCode.value_one,
    `LogicUnity.CrossRepo.RnCrossBlockComparison.Realizes,
    `LogicUnity.CrossRepo.RnCrossBlockComparison.top,
    `LogicUnity.CrossRepo.RnCrossBlockComparison.top_greatest,
    `LogicUnity.CrossRepo.RnCrossBlockComparison.toCodeIndex,
    `LogicUnity.CrossRepo.RnCrossBlockComparison.fromCodeIndex,
    `LogicUnity.CrossRepo.RnCrossBlockComparison.realizes_of_covers,
    `LogicUnity.CrossRepo.RnCrossBlockComparison.covers_of_realizes,
    `LogicUnity.CrossRepo.RnCrossBlockComparison.value_attained,
    `LogicUnity.CrossRepo.RnCrossBlockComparison.value_le,
    `LogicUnity.CrossRepo.RnCrossBlockComparison.prefixIndex,
    `LogicUnity.CrossRepo.RnCrossBlockComparison.realizes_prefix,
    `LogicUnity.CrossRepo.RnCrossBlockComparison.value_tail_strict,
    `LogicUnity.CrossRepo.RnCrossBlockComparison.tailLabel,
    `LogicUnity.CrossRepo.RnCrossBlockComparison.tailLabel_realizes,
    `LogicUnity.CrossRepo.RnCrossBlockComparison.tailLabel_top,
    `LogicUnity.CrossRepo.RnCrossBlockComparison.value_le_tail,
    `LogicUnity.CrossRepo.RnCrossBlockComparison.value_count_strict,
    `LogicUnity.CrossRepo.RnCrossBlockComparison.value_lt_iff,
    `LogicUnity.CrossRepo.RnCrossBlockComparison.cmp_value_lt,
    `LogicUnity.CrossRepo.RnCrossBlockComparison.value_eq_iff,
    `LogicUnity.CrossRepo.RnCrossBlockComparison.value_le_iff,
    `LogicUnity.CrossRepo.RnCrossBlockComparison.cmp_value_eq,
    `LogicUnity.CrossRepo.RnCrossBlockComparison.cmp_value_gt,
    `LogicUnity.CrossRepo.RnCrossBlockComparison.value_tail_eq,
    `LogicUnity.CrossRepo.RnCrossBlockJump.rootIndex,
    `LogicUnity.CrossRepo.RnCrossBlockJump.roofIndex,
    `LogicUnity.CrossRepo.RnCrossBlockJump.unitIndex,
    `LogicUnity.CrossRepo.RnCrossBlockJump.unit_prefix_cov,
    `LogicUnity.CrossRepo.RnCrossBlockJump.unit_cofinal_of_crossing,
    `LogicUnity.CrossRepo.RnCrossBlockJump.unitStack_below_of_cofinal,
    `LogicUnity.CrossRepo.RnCrossBlockJump.old_value_lt_of_cofinal,
    `LogicUnity.CrossRepo.RnCrossBlockJump.old_value_lt_root,
    `LogicUnity.CrossRepo.RnCrossBlockJump.old_value_lt_value,
    `LogicUnity.CrossRepo.RnCrossBlockSource.rootedSource,
    `LogicUnity.CrossRepo.RnCrossBlockSource.rootedKeyValue,
    `LogicUnity.CrossRepo.RnCrossBlockSource.rootedSource_value,
    `LogicUnity.CrossRepo.RnCrossBlockSource.rootedSource_rank,
    `LogicUnity.CrossRepo.RnCrossBlockSource.noEmptyUnit_rootedSource,
    `LogicUnity.CrossRepo.RnCrossBlockSource.rootedSource_singleton,
    `LogicUnity.CrossRepo.RnCrossBlockSource.rootedKeyValue_one,
    `LogicUnity.CrossRepo.RnCrossBlockSource.rootedKeyValue_power,
    `LogicUnity.CrossRepo.RnCrossBlockSource.rooted_base_limit,
    `LogicUnity.CrossRepo.RnCrossBlockSource.rooted_count_strict,
    `LogicUnity.CrossRepo.RnCrossBlockSource.rootedKeyValue_lt_iff,
    `LogicUnity.CrossRepo.RnCrossBlockSource.rootedKeyValue_eq_iff,
    `LogicUnity.CrossRepo.RnCrossBlockSource.rootedKeyValue_le_iff,
    `LogicUnity.CrossRepo.RnCrossBlockSource.serial_key_lt_rooted,
    `LogicUnity.CrossRepo.RnCrossBlockSource.encode,
    `LogicUnity.CrossRepo.RnCrossBlockSource.encode_pattern,
    `LogicUnity.CrossRepo.RnCrossBlockSource.rooted_rank_value_lt_iff,
    `LogicUnity.CrossRepo.RnCrossBlockSource.rooted_rank_value_eq_iff,
    `LogicUnity.CrossRepo.RnCrossBlockSource.rooted_rank_value_le_iff,
    `LogicUnity.CrossRepo.RnCrossBlockSource.cmp_rooted_source_lt,
    `LogicUnity.CrossRepo.RnCrossBlockSource.rootedSource_leaf,
    `LogicUnity.CrossRepo.RnCrossBlockSource.encode_cons,
    `LogicUnity.CrossRepo.RnCrossBlockSource.encode_leaf_value,
    `LogicUnity.CrossRepo.RnCrossBlockSource.serial_rooted_rank_lt_iff,
    `LogicUnity.CrossRepo.RnCrossBlockSource.serial_rooted_rank_eq_iff,
    `LogicUnity.CrossRepo.RnCrossBlockMinima.chainCode_targetReach,
    `LogicUnity.CrossRepo.RnCrossBlockMinima.baseMinimum,
    `LogicUnity.CrossRepo.RnCrossBlockMinima.baseMinimum_isLeast,
    `LogicUnity.CrossRepo.RnCrossBlockMinima.tailLabel_isLeast,
    `LogicUnity.CrossRepo.RnCrossBlockMinima.leastLabels,
    `LogicUnity.CrossRepo.RnCrossBlockMinima.leastLabels_isLeast,
    `LogicUnity.CrossRepo.RnCrossBlockMinima.leastCodeLabels,
    `LogicUnity.CrossRepo.RnCrossBlockMinima.leastCodeLabels_isLeast,
    `LogicUnity.CrossRepo.RnCrossBlockMinima.codeMinimum_eq_leastCodeLabels,
    `LogicUnity.CrossRepo.RnCrossBlockMinima.codeMinimum_isLeast,
    `LogicUnity.CrossRepo.RnCrossBlockMinima.codeMinimum_attains_value,
    `LogicUnity.CrossRepo.RnCrossBlockMinima.old_value_lt_root_minimum]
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
      if taskPrefix.isPrefixOf name || taskPrefix.isPrefixOf (privateToUserName name) then
        if let .axiomInfo _ := info then throwError "Declared axiom: {name}"
        if info.isTheorem then theoremCount := theoremCount + 1
        if info.isTheorem || info.isDefinition then
          let bad := (← collectAxioms name).filter (!allowed.contains ·)
          unless bad.isEmpty do throwError "Unexpected axioms in {name}: {bad}"
          if isPrivateName name then privateCount := privateCount + 1
          count := count + 1
    if count = 0 then throwError "Empty task namespace {taskPrefix}"
    logInfo m!"Cross-block audit: {count} declarations in {taskPrefix}"
    checked := checked + count
  if checked < required.size then throwError "Too few audited declarations"
  logInfo m!"Cross-block audit passed: {checked} declarations, {theoremCount} theorems, {privateCount} private declarations, {required.size} required interfaces, 12 typed examples, 6 guarded evaluations; allowed axioms propext, Classical.choice, Quot.sound"
