import LogicUnity.CrossRepo.RnSharedRootJump
import LogicUnity.CrossRepo.RnCrossBlockSource

/-!
# Shared-root correspondence for ordinary-rooted unit forests

The source syntax and literal ranks are unchanged. The new encoder adds
one common row-one root to serial units, retaining their internal edges.
This gives the complete old/rooted comparison and places every rooted
value below the first proper sibling extension.
-/

namespace LogicUnity.CrossRepo.RnSharedRootSource

open Ordinal Order
open Proofs.N61
open OriginalProblems.Patterns
open LogicUnity.TrackA
open LogicUnity.CrossRepo.RnUnitWrapping
open LogicUnity.CrossRepo.RnCompositionalSource
open LogicUnity.CrossRepo.RnCrossBlockSource
open LogicUnity.CrossRepo.RnSharedRootCode
open LogicUnity.CrossRepo.RnSharedRootComparison
open LogicUnity.CrossRepo.RnSharedRootJump

theorem one_pairTail (n : ℕ) :
    RnEffectivePairTail.PairTailShape (sharedCode 1 n) 2 := by
  refine ⟨?_,?_,?_,?_⟩
  · rw [sharedCode_size]
    omega
  · apply (sharedCode_second (by omega) (by omega)).2
    unfold second
    omega
  · intro i hi j hj h
    rw [sharedCode_size] at hi hj
    have h' := (sharedCode_first hi hj).1 h
    unfold first at h'
    omega
  · intro i hi j hj h
    rw [sharedCode_size] at hi hj
    have h' := (sharedCode_second hi hj).1 h
    unfold second at h'
    omega

theorem value_one_number {rows : Rows} (hR : presents (· ≤ 2) false rows) (n : ℕ) :
    value 1 n = ε₀ * (ω+1) + (n : Ord) := by
  have hsub : size (sharedCode 1 n) - (2+2) = n := by
    rw [sharedCode_size]
    omega
  exact (RnFirstPairIntegration.pairTail_value hR (sharedCode_pattern 1 n)
    (one_pairTail n)).trans (by rw [hsub])

theorem value_one {rows : Rows} (hR : presents (· ≤ 2) false rows) (n : ℕ) :
    value 1 n = RnCompositionalCode.value 1 n := by
  rw [value_one_number hR,RnFirstPairIntegration.serial_one_value hR]

/-- Executable normalization into the original interacting code family. -/
def encode (ms : List ℕ) (n : ℕ) : ℕ := sharedCode ms.length n

theorem encode_pattern {ms : List ℕ} (_hms : ms ≠ []) (n : ℕ) :
    pattern 2 (encode ms n) :=
  sharedCode_pattern ms.length n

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
    encode (a :: ms) n = sharedCode (ms.length + 1) n := rfl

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
  · rw [he, rootedKeyValue_one, value_one hR, keyValue_lt_iff,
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
  · rw [he, rootedKeyValue_one, value_one hR, keyValue_eq_iff,
      RnCompositionalComparison.value_eq_iff hR (List.length_pos_iff.mpr hms)
        (by decide : 0 < 1)]
  · have hk : 2 ≤ ns.length := by have := List.length_pos_iff.mpr hns; omega
    exact iff_of_false (serial_key_lt_rooted hk m ms.length n).ne
      (old_value_lt_value hR hk m ms.length n (List.length_pos_iff.mpr hms)).ne


/-- The complete cross-family weak comparison includes the one-unit overlap. -/
theorem serial_rooted_rank_le_iff {rows : Rows} (hR : presents (· ≤ 2) false rows)
    {ms ns : List ℕ} (hms : ms ≠ []) (hns : ns ≠ []) (n m : ℕ) :
    U.t (source ms n) ≤ U.t (rootedSource ns m) ↔
      canonicalValue 2 (RnCompositionalComparison.encode ms n) ≤
        canonicalValue 2 (encode ns m) := by
  rw [le_iff_lt_or_eq,le_iff_lt_or_eq,serial_rooted_rank_lt_iff hR hms hns,
    serial_rooted_rank_eq_iff hR hms hns]

/-- The repaired ordinary-root assignment lies below the first nonzero
finite-iteration code, uniformly in source unit count and free tail. -/
theorem rooted_value_lt_first_sibling {rows : Rows}
    (hR : presents (· ≤ 2) false rows) {ms : List ℕ} (hms : ms ≠ []) (n : ℕ) :
    canonicalValue 2 (encode ms n) < RnLimitRowCode.value 1 :=
  value_lt_first_sibling hR (List.length_pos_iff.mpr hms) n

end LogicUnity.CrossRepo.RnSharedRootSource
