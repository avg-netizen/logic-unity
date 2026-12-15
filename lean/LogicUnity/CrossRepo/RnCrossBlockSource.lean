import LogicUnity.CrossRepo.RnCrossBlockJump

/-!
# Ordinary-rooted unit forests and interacting original codes

A new ordinary root encloses a nonempty old unit forest; finite leaves may
then be appended. The normalization retains the unit count and tail length
and saturates the target's first row on its active prefix. This is an explicit
restricted correspondence, not a node-by-node translation or general
compatibility claim for the unit constructor.
-/

namespace LogicUnity.CrossRepo.RnCrossBlockSource

open Ordinal Order
open Proofs.N61
open OriginalProblems.Patterns
open LogicUnity.TrackA
open LogicUnity.CrossRepo.RnUnitWrapping
open LogicUnity.CrossRepo.RnCompositionalSource
open LogicUnity.CrossRepo.RnCrossBlockCode
open LogicUnity.CrossRepo.RnCrossBlockComparison
open LogicUnity.CrossRepo.RnCrossBlockJump

/-- Ordinary-root the old unit forest, then append the free leaf tail. -/
def rootedSource (ms : List ℕ) (n : ℕ) : U :=
  U.rep n (.child .nil (units ms)) .nil

/-- The rank key of the new explicitly selected source constructor. -/
noncomputable def rootedKeyValue (k n : ℕ) : Ordinal.{0} :=
  ω ^ (ε₀ * (k : Ordinal)) + (n : Ordinal)

theorem rootedSource_value (ms : List ℕ) (n : ℕ) :
    U.t (rootedSource ms n) = rootedKeyValue ms.length n := by
  simp only [rootedSource, rootedKeyValue, U.t_rep, U.t, units_value,
    zero_add, opow_zero, one_mul]

theorem rootedSource_rank (ms : List ℕ) (n : ℕ) :
    HasRankU (rootedSource ms n) (rootedKeyValue ms.length n) := by
  rw [← rootedSource_value]
  exact theorem_J _

theorem noEmptyUnit_rootedSource (ms : List ℕ) (n : ℕ) :
    NoEmptyUnit (rootedSource ms n) := by
  induction n with
  | zero => exact ⟨trivial, noEmptyUnit_units ms⟩
  | succ n ih => exact ⟨ih, trivial⟩

/-- A one-unit ordinary rooting is already one more ordinary wrapper. -/
theorem rootedSource_singleton (m n : ℕ) :
    rootedSource [m] n = source [m + 1] n := by
  simp only [rootedSource, source, units_singleton]
  rfl

theorem rootedKeyValue_one (n : ℕ) : rootedKeyValue 1 n = keyValue 1 n := by
  simp only [rootedKeyValue, keyValue, Nat.cast_one, mul_one, omega0_opow_epsilon]

theorem rootedKeyValue_power (k n : ℕ) :
    rootedKeyValue k n = ε₀ ^ (k : Ordinal) + (n : Ordinal) := by
  rw [rootedKeyValue, opow_mul, omega0_opow_epsilon]

theorem rooted_base_limit {k : ℕ} (hk : 0 < k) :
    IsSuccLimit (ω ^ (ε₀ * (k : Ordinal))) := by
  apply isSuccLimit_opow_left isSuccLimit_omega0
  apply mul_ne_zero
  · exact (omega0_pos.trans (omega0_lt_epsilon 0)).ne'
  · exact_mod_cast (Nat.ne_of_gt hk)

theorem rooted_count_strict {k l : ℕ} (hkl : k < l) (n m : ℕ) :
    rootedKeyValue k n < rootedKeyValue l m := by
  have hexp : ε₀ * (k : Ordinal) < ε₀ * (l : Ordinal) := by
    simpa only [keyValue, Nat.cast_zero, add_zero] using
      (keyValue_lt_iff k 0 l 0).2 (Or.inl hkl)
  have hpow := (opow_lt_opow_iff_right one_lt_omega0).2 hexp
  exact ((rooted_base_limit (show 0 < l by omega)).add_natCast_lt hpow n).trans_le
    le_self_add

/-- Complete rooted-source comparison is lexicographic in the finite keys. -/
theorem rootedKeyValue_lt_iff (k n l m : ℕ) :
    rootedKeyValue k n < rootedKeyValue l m ↔ k < l ∨ k = l ∧ n < m := by
  constructor
  · intro h
    rcases lt_trichotomy k l with hkl | rfl | hlk
    · exact Or.inl hkl
    · refine Or.inr ⟨rfl, ?_⟩
      have hnm : (n : Ordinal) < (m : Ordinal) := (add_lt_add_iff_left _).1 h
      exact_mod_cast hnm
    · exact False.elim (lt_asymm h (rooted_count_strict hlk m n))
  · rintro (hkl | ⟨rfl, hnm⟩)
    · exact rooted_count_strict hkl n m
    · exact (add_lt_add_iff_left _).2 (by exact_mod_cast hnm)

theorem rootedKeyValue_eq_iff (k n l m : ℕ) :
    rootedKeyValue k n = rootedKeyValue l m ↔ k = l ∧ n = m := by
  constructor
  · intro h
    have h1 := (rootedKeyValue_lt_iff k n l m).not.mp (not_lt_of_ge h.ge)
    have h2 := (rootedKeyValue_lt_iff l m k n).not.mp (not_lt_of_ge h.le)
    omega
  · rintro ⟨rfl, rfl⟩
    rfl

theorem rootedKeyValue_le_iff (k n l m : ℕ) :
    rootedKeyValue k n ≤ rootedKeyValue l m ↔ k < l ∨ k = l ∧ n ≤ m := by
  rw [le_iff_lt_or_eq, rootedKeyValue_lt_iff, rootedKeyValue_eq_iff]
  omega

/-- Every old serial rank lies below every new rank with at least two units. -/
theorem serial_key_lt_rooted {k : ℕ} (hk : 2 ≤ k) (n l m : ℕ) :
    keyValue l m < rootedKeyValue k n := by
  have hexp : ε₀ < ε₀ * (k : Ordinal) := by
    simpa only [keyValue, Nat.cast_zero, add_zero, Nat.cast_one, mul_one] using
      (keyValue_lt_iff 1 0 k 0).2 (Or.inl (by omega))
  have hbase : ε₀ * (l : Ordinal) < ω ^ (ε₀ * (k : Ordinal)) := by
    simpa only [omega0_opow_epsilon] using
      (opow_mul_lt_opow (natCast_lt_omega0 l) hexp)
  exact ((rooted_base_limit (show 0 < k by omega)).add_natCast_lt hbase m).trans_le
    le_self_add

/-- Executable normalization into the original interacting code family. -/
def encode (ms : List ℕ) (n : ℕ) : ℕ := chainCode ms.length n

theorem encode_pattern {ms : List ℕ} (hms : ms ≠ []) (n : ℕ) :
    pattern 2 (encode ms n) :=
  chainCode_pattern (by have := List.length_pos_iff.mpr hms; omega)

/-- Rank comparisons agree with actual original-code unmarked values. -/
theorem rooted_rank_value_lt_iff {rows : Rows} (hR : presents (· ≤ 2) false rows)
    {ms ns : List ℕ} (hms : ms ≠ []) (hns : ns ≠ []) (n m : ℕ) :
    U.t (rootedSource ms n) < U.t (rootedSource ns m) ↔
      canonicalValue 2 (encode ms n) < canonicalValue 2 (encode ns m) := by
  rw [rootedSource_value, rootedSource_value, rootedKeyValue_lt_iff]
  exact (value_lt_iff hR (List.length_pos_iff.mpr hms)
    (List.length_pos_iff.mpr hns) n m).symm

theorem rooted_rank_value_eq_iff {rows : Rows} (hR : presents (· ≤ 2) false rows)
    {ms ns : List ℕ} (hms : ms ≠ []) (hns : ns ≠ []) (n m : ℕ) :
    U.t (rootedSource ms n) = U.t (rootedSource ns m) ↔
      canonicalValue 2 (encode ms n) = canonicalValue 2 (encode ns m) := by
  rw [rootedSource_value, rootedSource_value, rootedKeyValue_eq_iff]
  exact (value_eq_iff hR (List.length_pos_iff.mpr hms)
    (List.length_pos_iff.mpr hns) n m).symm

theorem rooted_rank_value_le_iff {rows : Rows} (hR : presents (· ≤ 2) false rows)
    {ms ns : List ℕ} (hms : ms ≠ []) (hns : ns ≠ []) (n m : ℕ) :
    U.t (rootedSource ms n) ≤ U.t (rootedSource ns m) ↔
      canonicalValue 2 (encode ms n) ≤ canonicalValue 2 (encode ns m) := by
  rw [rootedSource_value, rootedSource_value, rootedKeyValue_le_iff]
  exact (value_le_iff hR (List.length_pos_iff.mpr hms)
    (List.length_pos_iff.mpr hns) n m).symm

/-- A decidable comparison on the rooted source keys. -/
theorem cmp_rooted_source_lt (ms ns : List ℕ) (n m : ℕ) :
    cmp ms.length n ns.length m = .lt ↔
      U.t (rootedSource ms n) < U.t (rootedSource ns m) := by
  rw [rootedSource_value, rootedSource_value, cmp_lt_iff, keyValue_lt_iff,
    rootedKeyValue_lt_iff]

/-- Terminal leaves remain ordinary free-tail constructors. -/
theorem rootedSource_leaf (ms : List ℕ) (n : ℕ) :
    rootedSource ms (n + 1) = .child (rootedSource ms n) .nil := rfl

/-- Adding a wrapped unit inside the enclosing root adds one target unit. -/
theorem encode_cons (a : ℕ) (ms : List ℕ) (n : ℕ) :
    encode (a :: ms) n = chainCode (ms.length + 1) n := rfl

/-- The normalized leaf constructor has exact successor value. -/
theorem encode_leaf_value {rows : Rows} (hR : presents (· ≤ 2) false rows)
    {ms : List ℕ} (hms : ms ≠ []) (n : ℕ) :
    canonicalValue 2 (encode ms (n + 1)) = canonicalValue 2 (encode ms n) + 1 := by
  change value ms.length (n + 1) = value ms.length n + 1
  rw [value_tail_eq hR (List.length_pos_iff.mpr hms) (n + 1),
    value_tail_eq hR (List.length_pos_iff.mpr hms) n]
  simp only [Nat.cast_succ, add_assoc]

/-- Cross-family rank comparison, including the shared one-unit boundary. -/
theorem serial_rooted_rank_lt_iff {rows : Rows} (hR : presents (· ≤ 2) false rows)
    {ms ns : List ℕ} (hms : ms ≠ []) (hns : ns ≠ []) (n m : ℕ) :
    U.t (source ms n) < U.t (rootedSource ns m) ↔
      canonicalValue 2 (RnCompositionalComparison.encode ms n) <
        canonicalValue 2 (encode ns m) := by
  rw [source_value, rootedSource_value]
  change keyValue ms.length n < rootedKeyValue ns.length m ↔
    RnCompositionalCode.value ms.length n < value ns.length m
  by_cases he : ns.length = 1
  · rw [he, rootedKeyValue_one, value_one, keyValue_lt_iff,
      RnCompositionalComparison.value_lt_iff hR (List.length_pos_iff.mpr hms)
        (by decide : 0 < 1)]
  · have hk : 2 ≤ ns.length := by have := List.length_pos_iff.mpr hns; omega
    exact ⟨fun _ => old_value_lt_value hR hk m ms.length n
      (List.length_pos_iff.mpr hms), fun _ => serial_key_lt_rooted hk m ms.length n⟩

/-- Equality across the old and new families occurs only at their shared
one-unit boundary, with the same terminal leaf count. -/
theorem serial_rooted_rank_eq_iff {rows : Rows} (hR : presents (· ≤ 2) false rows)
    {ms ns : List ℕ} (hms : ms ≠ []) (hns : ns ≠ []) (n m : ℕ) :
    U.t (source ms n) = U.t (rootedSource ns m) ↔
      canonicalValue 2 (RnCompositionalComparison.encode ms n) =
        canonicalValue 2 (encode ns m) := by
  rw [source_value, rootedSource_value]
  change keyValue ms.length n = rootedKeyValue ns.length m ↔
    RnCompositionalCode.value ms.length n = value ns.length m
  by_cases he : ns.length = 1
  · rw [he, rootedKeyValue_one, value_one, keyValue_eq_iff,
      RnCompositionalComparison.value_eq_iff hR (List.length_pos_iff.mpr hms)
        (by decide : 0 < 1)]
  · have hk : 2 ≤ ns.length := by have := List.length_pos_iff.mpr hns; omega
    exact iff_of_false (serial_key_lt_rooted hk m ms.length n).ne
      (old_value_lt_value hR hk m ms.length n (List.length_pos_iff.mpr hms)).ne

end LogicUnity.CrossRepo.RnCrossBlockSource
