import LogicUnity.CrossRepo.RnSharedRootSource
import LogicUnity.CrossRepo.RnLimitIterationCode

/-!
# A compatible three-family source-to-code assignment

The disjoint normal forms retain old serial units, ordinary-rooted unit
forests with at least two units, and positive finite unit iterations.
The one-unit rooted boundary and the zero iteration already lie in the
old value family. All comparisons use original unmarked code values.
-/

namespace LogicUnity.CrossRepo.RnSharedRootBoundary

open OriginalProblems.Patterns Ordinal
open Proofs.N61
open LogicUnity.TrackA
open LogicUnity.CrossRepo

inductive Key where
  | serial (k n : ℕ)
  | rooted (k n : ℕ)
  | iteration (j : ℕ)
  deriving DecidableEq

def source : Key → U
  | .serial k n => RnCompositionalSource.source (List.replicate (k+1) 0) n
  | .rooted k n => RnCrossBlockSource.rootedSource (List.replicate (k+2) 0) n
  | .iteration j => RnLimitIterationSource.repeated 0 (j+1)

def code : Key → ℕ
  | .serial k n => RnCompositionalCode.serialCode (k+1) n
  | .rooted k n => RnSharedRootCode.sharedCode (k+2) n
  | .iteration j => RnLimitRowCode.siblingCode (j+1)

noncomputable def rank : Key → Ord
  | .serial k n => RnCompositionalSource.keyValue (k+1) n
  | .rooted k n => RnCrossBlockSource.rootedKeyValue (k+2) n
  | .iteration j => ε_ ((j+1 : ℕ) : Ord)

noncomputable def value (p : Key) : Ord := canonicalValue 2 (code p)

theorem source_value (p : Key) : U.t (source p) = rank p := by
  cases p with
  | serial k n =>
    simp only [source,rank,RnCompositionalSource.source_value,List.length_replicate,
      RnCompositionalSource.keyValue]
  | rooted k n =>
    simp only [source,rank,RnCrossBlockSource.rootedSource_value,List.length_replicate]
  | iteration j => exact RnLimitIterationSource.first_repeated_value _

theorem source_rank (p : Key) : HasRankU (source p) (rank p) := by
  rw [← source_value]
  exact theorem_J _

theorem code_pattern (p : Key) : pattern 2 (code p) := by
  cases p with
  | serial k n => exact RnCompositionalCode.serialCode_pattern (by omega)
  | rooted k n => exact RnSharedRootCode.sharedCode_pattern _ _
  | iteration j => exact RnLimitRowCode.siblingCode_pattern _

theorem value_spec {rows : Rows} (hR : presents (· ≤ 2) false rows) (p : Key) :
    valueIs rows 2 (code p) (value p) := by
  change valueIs rows 2 (code p) (canonicalValue 2 (code p))
  rw [← RnCodedMinima.codeValue_eq_canonical hR (code_pattern p)]
  exact RnCodedMinima.codeValue_valueIs hR (code_pattern p)

theorem serial_rank_lt_rooted (k n l m : ℕ) :
    rank (.serial k n) < rank (.rooted l m) :=
  RnCrossBlockSource.serial_key_lt_rooted (by omega) m (k+1) n

theorem rooted_rank_lt_iteration (k n j : ℕ) :
    rank (.rooted k n) < rank (.iteration j) := by
  change RnCrossBlockSource.rootedKeyValue (k+2) n < ε_ ((j+1 : ℕ) : Ord)
  rw [RnCrossBlockSource.rootedKeyValue_power,
    ← RnLimitIterationSource.first_repeated_value]
  exact RnLimitIterationSource.finite_root_lt_repeated (by omega) _ _

theorem serial_rank_lt_iteration (k n j : ℕ) :
    rank (.serial k n) < rank (.iteration j) :=
  (serial_rank_lt_rooted k n 0 0).trans (rooted_rank_lt_iteration 0 0 j)

theorem serial_value_lt_rooted {rows : Rows} (hR : presents (· ≤ 2) false rows)
    (k n l m : ℕ) : value (.serial k n) < value (.rooted l m) :=
  RnSharedRootJump.old_value_lt_value hR (by omega) m (k+1) n (by omega)

theorem rooted_value_lt_iteration {rows : Rows} (hR : presents (· ≤ 2) false rows)
    (k n j : ℕ) : value (.rooted k n) < value (.iteration j) :=
  (RnSharedRootJump.value_lt_first_sibling hR (by omega : 0<k+2) n).trans_le
    ((RnLimitRowCode.value_strictMono hR).monotone (show 1≤j+1 by omega))

theorem serial_value_lt_iteration {rows : Rows} (hR : presents (· ≤ 2) false rows)
    (k n j : ℕ) : value (.serial k n) < value (.iteration j) :=
  (serial_value_lt_rooted hR k n 0 0).trans (rooted_value_lt_iteration hR 0 0 j)

/-- Every pair of admitted source normal forms has the same strict order
as its actual finite original code, including all cross-family pairs. -/
theorem rank_value_lt_iff {rows : Rows} (hR : presents (· ≤ 2) false rows)
    (p q : Key) : rank p < rank q ↔ value p < value q := by
  cases p with
  | serial k n => cases q with
    | serial l m =>
      change RnCompositionalSource.keyValue (k+1) n <
        RnCompositionalSource.keyValue (l+1) m ↔
        RnCompositionalCode.value (k+1) n < RnCompositionalCode.value (l+1) m
      rw [RnCompositionalSource.keyValue_lt_iff,
        RnCompositionalComparison.value_lt_iff hR (by omega) (by omega)]
    | rooted l m =>
      exact iff_of_true (serial_rank_lt_rooted k n l m)
        (serial_value_lt_rooted hR k n l m)
    | iteration j =>
      exact iff_of_true (serial_rank_lt_iteration k n j)
        (serial_value_lt_iteration hR k n j)
  | rooted k n => cases q with
    | serial l m =>
      exact iff_of_false (not_lt_of_ge (serial_rank_lt_rooted l m k n).le)
        (not_lt_of_ge (serial_value_lt_rooted hR l m k n).le)
    | rooted l m =>
      change RnCrossBlockSource.rootedKeyValue (k+2) n <
        RnCrossBlockSource.rootedKeyValue (l+2) m ↔
        RnSharedRootCode.value (k+2) n < RnSharedRootCode.value (l+2) m
      rw [RnCrossBlockSource.rootedKeyValue_lt_iff,
        RnSharedRootComparison.value_lt_iff hR (by omega) (by omega)]
    | iteration j =>
      exact iff_of_true (rooted_rank_lt_iteration k n j)
        (rooted_value_lt_iteration hR k n j)
  | iteration j => cases q with
    | serial k n =>
      exact iff_of_false (not_lt_of_ge (serial_rank_lt_iteration k n j).le)
        (not_lt_of_ge (serial_value_lt_iteration hR k n j).le)
    | rooted k n =>
      exact iff_of_false (not_lt_of_ge (rooted_rank_lt_iteration k n j).le)
        (not_lt_of_ge (rooted_value_lt_iteration hR k n j).le)
    | iteration i =>
      change ε_ ((j+1 : ℕ) : Ord) < ε_ ((i+1 : ℕ) : Ord) ↔
        RnLimitRowCode.value (j+1) < RnLimitRowCode.value (i+1)
      rw [← RnLimitIterationSource.first_repeated_value (j+1),
        ← RnLimitIterationSource.first_repeated_value (i+1),
        (RnLimitIterationSource.repeated_strictMono 0).lt_iff_lt,
        (RnLimitRowCode.value_strictMono hR).lt_iff_lt]

theorem rank_value_le_iff {rows : Rows} (hR : presents (· ≤ 2) false rows)
    (p q : Key) : rank p ≤ rank q ↔ value p ≤ value q := by
  rw [← not_lt,← not_lt,rank_value_lt_iff hR]

theorem rank_value_eq_iff {rows : Rows} (hR : presents (· ≤ 2) false rows)
    (p q : Key) : rank p = rank q ↔ value p = value q := by
  rw [le_antisymm_iff,le_antisymm_iff,rank_value_le_iff hR,rank_value_le_iff hR]

theorem source_code_lt_iff {rows : Rows} (hR : presents (· ≤ 2) false rows)
    (p q : Key) : U.t (source p) < U.t (source q) ↔
      canonicalValue 2 (code p) < canonicalValue 2 (code q) := by
  simpa only [source_value,value] using rank_value_lt_iff hR p q

theorem source_code_eq_iff {rows : Rows} (hR : presents (· ≤ 2) false rows)
    (p q : Key) : U.t (source p) = U.t (source q) ↔
      canonicalValue 2 (code p) = canonicalValue 2 (code q) := by
  simpa only [source_value,value] using rank_value_eq_iff hR p q

theorem source_code_le_iff {rows : Rows} (hR : presents (· ≤ 2) false rows)
    (p q : Key) : U.t (source p) ≤ U.t (source q) ↔
      canonicalValue 2 (code p) ≤ canonicalValue 2 (code q) := by
  simpa only [source_value,value] using rank_value_le_iff hR p q

/-- Every repaired finite source lies strictly below the forced E-limit
value. This is an ordinal bound, not a finite-code realization claim. -/
theorem value_lt_iterationSup {rows : Rows} (hR : presents (· ≤ 2) false rows)
    (p : Key) : value p < RnLimitIterationCode.iterationSup := by
  cases p with
  | serial k n =>
    exact (serial_value_lt_iteration hR k n 0).trans
      (RnLimitIterationCode.value_lt_iterationSup hR 1)
  | rooted k n =>
    exact (rooted_value_lt_iteration hR k n 0).trans
      (RnLimitIterationCode.value_lt_iterationSup hR 1)
  | iteration j => exact RnLimitIterationCode.value_lt_iterationSup hR (j+1)

end LogicUnity.CrossRepo.RnSharedRootBoundary
