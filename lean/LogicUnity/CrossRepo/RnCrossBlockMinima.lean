import LogicUnity.CrossRepo.RnCrossBlockJump
import LogicUnity.CrossRepo.RnTargetReachCodes
import LogicUnity.CrossRepo.RnEffectivePairTail

/-!
# Simultaneous minima for interacting codes and their free tails

Every proper row-two target in the active prefix reaches the active top.
The target-reach minimum theorem therefore gives one least vector for that
prefix. Its finite free tail is filled with consecutive successors. This
explicit vector is least for every original positive cover, and hence equals
the global coordinate-minimum map on the whole original code.
-/

namespace LogicUnity.CrossRepo.RnCrossBlockMinima

open OriginalProblems.Patterns Ordinal
open LogicUnity.CrossRepo.RnCorrespondenceCap
open LogicUnity.CrossRepo.RnWrappingMinima
open LogicUnity.CrossRepo.RnExtentSuccessor
open LogicUnity.CrossRepo.RnCodedMinima
open LogicUnity.CrossRepo.RnTargetReachCodes
open LogicUnity.CrossRepo.RnCrossBlockCode
open LogicUnity.CrossRepo.RnCrossBlockComparison
open LogicUnity.CrossRepo.RnCrossBlockJump
open Proofs.N61

/-- The active interacting prefix satisfies the target-to-top condition. -/
theorem chainCode_targetReach {k : ℕ} (hk : 0 < k) :
    TargetReachCode (chainCode k 0) := by
  intro i hi j hj _ _
  rw [chainCode_size] at hi hj
  right
  rw [chainCode_size]
  apply (chainCode_first hj (by omega)).2
  unfold first
  omega

/-- Active-prefix coordinate minima on the explicit numerical carrier. -/
noncomputable def baseMinimum (rows : Rows) (k : ℕ) : Fin (3 * k + 0) → Ord :=
  codeMinimum rows (chainCode k 0) ∘ toCodeIndex k 0

theorem baseMinimum_isLeast {rows : Rows} (hR : presents (· ≤ 2) false rows)
    {k : ℕ} (hk : 0 < k) :
    IsLeast {f | Realizes rows k 0 f} (baseMinimum rows k) := by
  have hL := RnTargetReachCodes.coded_isLeast hR
    (chainCode_pattern (show 0 < 3 * k + 0 by omega)) (chainCode_targetReach hk)
  refine ⟨realizes_of_covers hL.1, ?_⟩
  intro g hg i
  exact hL.2 (covers_of_realizes hR.1 hg) (toCodeIndex k 0 i)

/-- Appending consecutive successor labels preserves pointwise leastness. -/
theorem tailLabel_isLeast {rows : Rows} (hR : presents (· ≤ 2) false rows)
    {k : ℕ} (hk : 0 < k) {f : Fin (3 * k + 0) → Ord}
    (hf : IsLeast {f | Realizes rows k 0 f} f) (n : ℕ) :
    IsLeast {g | Realizes rows k n g} (tailLabel hk f n) := by
  refine ⟨tailLabel_realizes hR hk hf.1 n, ?_⟩
  intro g hg i
  have hsize : 3 * k + 0 ≤ 3 * k + n := by omega
  have hpre := realizes_prefix le_rfl hsize hg
  have hleast := hf.2 hpre
  by_cases hi : i.val < 3 * k
  · simp only [tailLabel, dif_pos hi]
    exact hleast ⟨i.val, by omega⟩
  · simp only [tailLabel, dif_neg hi]
    have hlast := hleast (top k 0 (by omega))
    have hnum : 3 * k - 1 + (i.val - 3 * k + 1) = i.val := by omega
    have hb : 3 * k - 1 + (i.val - 3 * k + 1) < 3 * k + n := by
      rw [hnum]
      exact i.isLt
    have hstep := RnEffectivePairTail.strictMono_add_offset_le hg.1
      (3 * k - 1) (i.val - 3 * k + 1) hb
    have hstep' : g (prefixIndex hsize (top k 0 (by omega))) +
        ((i.val - 3 * k + 1 : ℕ) : Ord) ≤ g i := by
      simpa only [prefixIndex, top, Nat.add_zero, hnum] using hstep
    exact (add_le_add hlast le_rfl).trans hstep'

/-- Construct the least full vector directly from the interacting prefix. -/
noncomputable def leastLabels (rows : Rows) (k n : ℕ) (hk : 0 < k) :
    Fin (3 * k + n) → Ord :=
  tailLabel hk (baseMinimum rows k) n

theorem leastLabels_isLeast {rows : Rows} (hR : presents (· ≤ 2) false rows)
    {k : ℕ} (hk : 0 < k) (n : ℕ) :
    IsLeast {f | Realizes rows k n f} (leastLabels rows k n hk) :=
  tailLabel_isLeast hR hk (baseMinimum_isLeast hR hk) n

/-- The explicit vector, transported to the original bit-code carrier. -/
noncomputable def leastCodeLabels (rows : Rows) (k n : ℕ) (hk : 0 < k) :
    Fin (size (chainCode k n)) → Ord :=
  leastLabels rows k n hk ∘ fromCodeIndex k n

theorem leastCodeLabels_isLeast {rows : Rows} (hR : presents (· ≤ 2) false rows)
    {k : ℕ} (hk : 0 < k) (n : ℕ) :
    IsLeast {f | covers rows 2 (chainCode k n) f} (leastCodeLabels rows k n hk) := by
  have hL := leastLabels_isLeast hR hk n
  refine ⟨covers_of_realizes hR.1 hL.1, ?_⟩
  intro g hg i
  exact hL.2 (realizes_of_covers hg) (fromCodeIndex k n i)

/-- The constructed vector equals the original global coordinate minima. -/
theorem codeMinimum_eq_leastCodeLabels {rows : Rows}
    (hR : presents (· ≤ 2) false rows) {k : ℕ} (hk : 0 < k) (n : ℕ) :
    codeMinimum rows (chainCode k n) = leastCodeLabels rows k n hk := by
  have hL := leastCodeLabels_isLeast hR hk n
  have hP : ∃ f, Cov rows (codePat (chainCode k n)) f :=
    ⟨_, (cov_codePat_iff hR.1 _ _).2 hL.1⟩
  apply le_antisymm
  · exact minimumMap_le ((cov_codePat_iff hR.1 _ _).2 hL.1)
  · intro i
    obtain ⟨g, hg, hgi⟩ := leastVal_attained i hP
    exact (hL.2 ((cov_codePat_iff hR.1 _ _).1 hg) i).trans_eq hgi

/-- All coordinates attain their minima simultaneously on every nonempty
interacting unit code and every finite tail, with no coverability premise. -/
theorem codeMinimum_isLeast {rows : Rows} (hR : presents (· ≤ 2) false rows)
    {k : ℕ} (hk : 0 < k) (n : ℕ) :
    IsLeast {f | covers rows 2 (chainCode k n) f} (codeMinimum rows (chainCode k n)) := by
  rw [codeMinimum_eq_leastCodeLabels hR hk n]
  exact leastCodeLabels_isLeast hR hk n

theorem codeMinimum_attains_value {rows : Rows} (hR : presents (· ≤ 2) false rows)
    {k : ℕ} (hk : 0 < k) (n : ℕ) :
    covers rows 2 (chainCode k n) (codeMinimum rows (chainCode k n)) ∧
      IsGreatest (Set.range (codeMinimum rows (chainCode k n))) (value k n) := by
  have hc := chainCode_pattern (show 0 < 3 * k + n by omega)
  have hL := codeMinimum_isLeast hR hk n
  refine ⟨hL.1, ?_⟩
  rw [value, ← codeValue_eq_canonical hR hc]
  simp only [codeValue, dif_pos hc.1]
  refine ⟨⟨codeTop (chainCode k n) hc.1, rfl⟩, ?_⟩
  rintro _ ⟨i, rfl⟩
  exact hL.1.1.monotone (codeTop_greatest _ hc.1 i)

/-- Every old serial value lies below the new global root minimum itself. -/
theorem old_value_lt_root_minimum {rows : Rows} (hR : presents (· ≤ 2) false rows)
    {k : ℕ} (hk : 2 ≤ k) (n l m : ℕ) (hl : 0 < l) :
    RnCompositionalCode.value l m <
      codeMinimum rows (chainCode k n)
        (toCodeIndex k n (rootIndex k n (by omega))) :=
  old_value_lt_root hR hk
    (realizes_of_covers (codeMinimum_isLeast hR (by omega) n).1) l m hl

end LogicUnity.CrossRepo.RnCrossBlockMinima
