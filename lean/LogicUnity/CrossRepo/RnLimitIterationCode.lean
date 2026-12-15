import LogicUnity.CrossRepo.RnLimitIterationSource
import LogicUnity.CrossRepo.RnCrossBlockMinima

/-!
# Finite unit iterations, original sibling codes, and their limit boundary

The sibling code index is calibrated here to the actual successive one-leaf
unit iterations epsilon_n. The exact E expansion of the next limit source
is represented at index 2^m-1. A uniform span construction proves that every
finite sibling value lies below the first unit source of every multi-unit
full-chain cover; their supremum is therefore strictly below every such
full-chain value. This leaves a precise new target limit, rather than
silently using a full-chain value for the E supremum.
-/

namespace LogicUnity.CrossRepo.RnLimitIterationCode

open OriginalProblems.Patterns Ordinal Order
open LogicUnity.TrackA
open LogicUnity.CrossRepo.RnCorrespondenceCap
open LogicUnity.CrossRepo.RnExtentGap
open LogicUnity.CrossRepo.RnUnitWrapping
open LogicUnity.CrossRepo.RnWrappingMinima
open LogicUnity.CrossRepo.RnTopTargetMinima
open LogicUnity.CrossRepo.RnLimitRowCode
open LogicUnity.CrossRepo.RnLimitIterationSource
open Proofs.N61

/-- Literal unit iteration, normalized into the original sibling code. -/
def encode (n : ℕ) : ℕ := siblingCode n

theorem encode_pattern (n : ℕ) : pattern 2 (encode n) := siblingCode_pattern n

theorem encode_size (n : ℕ) : size (encode n) = 3+n := siblingCode_size n

theorem encode_value_spec {rows : Rows} (hR : presents (· ≤ 2) false rows) (n : ℕ) :
    valueIs rows 2 (encode n) (value n) := value_spec hR n

theorem rank_lt_iff_value_lt {rows : Rows} (hR : presents (· ≤ 2) false rows)
    (n m : ℕ) :
    U.t (repeated 0 n) < U.t (repeated 0 m) ↔
      canonicalValue 2 (encode n) < canonicalValue 2 (encode m) := by
  change _ ↔ value n < value m
  rw [(repeated_strictMono 0).lt_iff_lt,(value_strictMono hR).lt_iff_lt]

theorem rank_le_iff_value_le {rows : Rows} (hR : presents (· ≤ 2) false rows)
    (n m : ℕ) :
    U.t (repeated 0 n) ≤ U.t (repeated 0 m) ↔
      canonicalValue 2 (encode n) ≤ canonicalValue 2 (encode m) := by
  change _ ↔ value n ≤ value m
  rw [(repeated_strictMono 0).le_iff_le,(value_strictMono hR).le_iff_le]

theorem rank_eq_iff_value_eq {rows : Rows} (hR : presents (· ≤ 2) false rows)
    (n m : ℕ) :
    U.t (repeated 0 n) = U.t (repeated 0 m) ↔
      canonicalValue 2 (encode n) = canonicalValue 2 (encode m) := by
  change _ ↔ value n = value m
  rw [(repeated_strictMono 0).injective.eq_iff,(value_strictMono hR).injective.eq_iff]

theorem E_encoding (m : ℕ) :
    U.E m (source 1) = repeated 0 (2^m-1) ∧
      pattern 2 (encode (2^m-1)) :=
  ⟨limitRow_E 0 m,encode_pattern _⟩

/-- Appending a unit in the actual source corresponds to adding one
source-attached leaf in this target family. -/
theorem unit_constructor (n : ℕ) :
    repeated 0 (n+1) =
      enclose (.unit (U.repUnit (n+1) .nil (leaves 1)) (leaves 1)) ∧
      size (encode (n+1)) = size (encode n)+1 :=
  ⟨repeated_next 0 n,by rw [encode_size,encode_size]; omega⟩

/-- r,c,b followed by consecutive successors of b. -/
def spanLabels (r c b : Ord) (n : ℕ) (i : Fin (diagram n).n) : Ord :=
  if i.val=0 then r else if i.val=1 then c else b+((i.val-2 : ℕ) : Ord)

theorem spanLabels_source (r c b : Ord) (n : ℕ) :
    spanLabels r c b n (unitSource n) = c := by simp [spanLabels,unitSource]

theorem spanLabels_top (r c b : Ord) (n : ℕ) :
    spanLabels r c b n (top n) = b+(n : Ord) := by
  simp [spanLabels,top,show 2+n≠1 by omega]

theorem spanLabels_strictMono {r c b : Ord} (hrc : r<c) (hcb : c<b) (n : ℕ) :
    StrictMono (spanLabels r c b n) := by
  intro i j hij
  have hij' : i.val<j.val := hij
  by_cases hi0 : i.val=0
  · have hj0 : j.val≠0 := by omega
    by_cases hj1 : j.val=1
    · simpa only [spanLabels,if_pos hi0,if_neg hj0,if_pos hj1] using hrc
    · simp only [spanLabels,if_pos hi0,if_neg hj0,if_neg hj1]
      exact (hrc.trans hcb).trans_le le_self_add
  · have hj0 : j.val≠0 := by omega
    by_cases hi1 : i.val=1
    · have hj1 : j.val≠1 := by omega
      simp only [spanLabels,if_neg hi0,if_pos hi1,if_neg hj0,if_neg hj1]
      exact hcb.trans_le le_self_add
    · have hj1 : j.val≠1 := by omega
      simp only [spanLabels,if_neg hi0,if_neg hi1,if_neg hj0,if_neg hj1]
      apply (add_lt_add_iff_left _).2
      exact_mod_cast (show i.val-2<j.val-2 by omega)

theorem spanLabels_below {r c b d : Ord} (hrc : r<c) (hcb : c<b)
    (hbd : b<d) (hd : IsSuccLimit d) (n : ℕ) :
    ∀ i, spanLabels r c b n i < d := by
  intro i
  by_cases hi0 : i.val=0
  · simpa only [spanLabels,if_pos hi0] using (hrc.trans hcb).trans hbd
  · by_cases hi1 : i.val=1
    · simpa only [spanLabels,if_neg hi0,if_pos hi1] using hcb.trans hbd
    · simpa only [spanLabels,if_neg hi0,if_neg hi1] using hd.add_natCast_lt hbd (i.val-2)

/-- A pair whose ancestor and source reach a later limit point realizes
every finite sibling diagram with its original source coordinate fixed. -/
theorem cov_of_pair_reaching_limit
    {rows : Rows} {allowed : ℕ → Prop} {additive : Bool}
    (hR : presents allowed additive rows) (h1 : allowed 1) (h2 : allowed 2)
    {r c b d : Ord} (hrc : r<c) (hcb : c<b) (hbd : b<d)
    (hd : IsSuccLimit d) (hrd : rows 1 r d) (hcd : rows 1 c d)
    (hpair : rows 2 c b) (n : ℕ) :
    Cov rows (diagram n) (spanLabels r c b n) := by
  have hmono := spanLabels_strictMono hrc hcb n
  have hbelow := spanLabels_below hrc hcb hbd hd n
  refine ⟨hmono,?_⟩
  intro q hq i j hij
  rcases hq with rfl | rfl
  · change first i.val j.val at hij
    rcases hij.2 with heq | hi
    · have he : i=j := Fin.ext heq
      subst j
      exact first_of_second hR h1 h2 (second_refl_of_presents hR h2 _)
    · have hle := hmono.monotone (show i≤j from hij.1)
      rcases (show i.val=0 ∨ i.val=1 by omega) with hi | hi
      · simp only [spanLabels,if_pos hi] at hle ⊢
        exact rowOne_between hR h1 hle (hbelow j).le hrd
      · have hi0 : i.val≠0 := by omega
        simp only [spanLabels,if_neg hi0,if_pos hi] at hle ⊢
        exact rowOne_between hR h1 hle (hbelow j).le hcd
  · change second i.val j.val at hij
    rcases hij with heq | ⟨hi,hj⟩
    · have he : i=j := Fin.ext heq
      subst j
      exact second_refl_of_presents hR h2 _
    · simpa [spanLabels,hi,hj] using hpair

/-- The original first unit source bounds every sibling minimum source. -/
theorem sibling_source_le_chain_first_source {rows : Rows}
    (hR : presents (· ≤ 2) false rows) {k n : ℕ} (hk : 2≤k)
    {f : Fin (3*k+n) → Ord} (hf : RnCrossBlockComparison.Realizes rows k n f)
    (l : ℕ) :
    minimumMap rows (diagram l) (unitSource l) ≤
      f ⟨1,by omega⟩ := by
  let r : Fin (3*k+n) := ⟨0,by omega⟩
  let c : Fin (3*k+n) := ⟨1,by omega⟩
  let b : Fin (3*k+n) := ⟨2,by omega⟩
  let a : Fin (3*k+n) := ⟨3*k-2,by omega⟩
  let d : Fin (3*k+n) := ⟨3*k-1,by omega⟩
  have hrc : f r<f c := hf.1 (by change 0<1; decide)
  have hcb : f c<f b := hf.1 (by change 1<2; decide)
  have hbd : f b<f d := hf.1 (by change 2<3*k-1; omega)
  have hpair : rows 2 (f c) (f b) := by
    apply hf.2.2
    change RnCompositionalCode.second k 1 2
    unfold RnCompositionalCode.second
    omega
  have had : f a<f d := hf.1 (by change 3*k-2<3*k-1; omega)
  have hlastpair : rows 2 (f a) (f d) := by
    apply hf.2.2
    change RnCompositionalCode.second k (3*k-2) (3*k-1)
    unfold RnCompositionalCode.second
    omega
  have hd := strict_higher_row_target_isLimit hR (by decide : 2≤2)
    (by decide : 2≤2) had hlastpair
  have hrd : rows 1 (f r) (f d) := by
    apply hf.2.1
    change RnCrossBlockCode.first k 0 (3*k-1)
    exact ⟨by omega,Or.inr (by omega)⟩
  have hcd : rows 1 (f c) (f d) := by
    apply hf.2.1
    change RnCrossBlockCode.first k 1 (3*k-1)
    exact ⟨by omega,Or.inr (by omega)⟩
  have hcov := cov_of_pair_reaching_limit hR (by decide) (by decide)
    hrc hcb hbd hd hrd hcd hpair l
  simpa only [spanLabels_source] using minimumMap_le hcov (unitSource l)

/-- The bound is stronger than scalar comparison: every finite sibling
value and free tail lies below that fixed first-unit source in every cover. -/
theorem sibling_value_add_nat_lt_chain_first_source {rows : Rows}
    (hR : presents (· ≤ 2) false rows) {k n : ℕ} (hk : 2≤k)
    {f : Fin (3*k+n) → Ord} (hf : RnCrossBlockComparison.Realizes rows k n f)
    (l m : ℕ) :
    value l+(m : Ord) < f ⟨1,by omega⟩ :=
  (value_add_nat_lt_later_source hR (Nat.lt_succ_self l) m).trans_le
    (sibling_source_le_chain_first_source hR hk hf (l+1))

/-- The new target limit required by the finite unit-iteration family. -/
noncomputable def iterationSup : Ord := ⨆ n : ℕ, value n

theorem iterationSup_le_chain_first_source {rows : Rows}
    (hR : presents (· ≤ 2) false rows) {k n : ℕ} (hk : 2≤k)
    {f : Fin (3*k+n) → Ord} (hf : RnCrossBlockComparison.Realizes rows k n f) :
    iterationSup ≤ f ⟨1,by omega⟩ := by
  apply Ordinal.iSup_le
  intro l
  simpa only [Nat.cast_zero,add_zero] using
    (sibling_value_add_nat_lt_chain_first_source hR hk hf l 0).le

/-- Every full-chain value with two or more units strictly overshoots the
entire sibling value supremum, not only each fixed finite sibling. -/
theorem iterationSup_lt_chain_value {rows : Rows}
    (hR : presents (· ≤ 2) false rows) {k : ℕ} (hk : 2≤k) (n : ℕ) :
    iterationSup < RnCrossBlockCode.value k n := by
  obtain ⟨f,hf,hft⟩ := RnCrossBlockComparison.value_attained hR
    (show 0<3*k+n by omega)
  have hlt := hf.1 (show (⟨1,by omega⟩ : Fin (3*k+n)) <
      RnCrossBlockComparison.top k n (by omega) by
    change 1<3*k+n-1
    omega)
  exact (iterationSup_le_chain_first_source hR hk hf).trans_lt (hlt.trans_eq hft)

theorem value_lt_iterationSup {rows : Rows}
    (hR : presents (· ≤ 2) false rows) (n : ℕ) : value n < iterationSup :=
  (value_strictMono hR (Nat.lt_succ_self n)).trans_le
    (Ordinal.le_iSup (fun i : ℕ => value i) (n+1))

/-- The powers-of-two E indices are cofinal in the full target family. -/
theorem E_value_iSup {rows : Rows} (hR : presents (· ≤ 2) false rows) :
    (⨆ m : ℕ, value (2^(m+1)-1)) = iterationSup := by
  apply le_antisymm
  · exact Ordinal.iSup_le fun m => Ordinal.le_iSup (fun i : ℕ => value i) _
  · apply Ordinal.iSup_le
    intro n
    have hpow : n<2^(n+1) := (Nat.lt_two_pow_self (n:=n)).trans_le
      (Nat.pow_le_pow_right (by decide : 1≤2) (Nat.le_succ n))
    have hle := (value_strictMono hR).monotone (show n≤2^(n+1)-1 by omega)
    exact hle.trans (Ordinal.le_iSup (fun m : ℕ => value (2^(m+1)-1)) n)

/-- No finite sibling value can be the rank-monotone image of the next
limit source while all finite unit iterations retain these assignments. -/
theorem no_finite_sibling_limit {rows : Rows} (hR : presents (· ≤ 2) false rows)
    (k : ℕ) :
    ¬ ∃ H : Ord → Ord, Monotone H ∧
      (∀ n, H (U.t (repeated 0 n)) = value n) ∧
      H (U.t (source 1)) = value k := by
  rintro ⟨H,hH,hfinite,hlimit⟩
  have hle := hH (repeated_lt_next_limitRow 0 (k+1)).le
  rw [hfinite,hlimit] at hle
  exact (value_strictMono hR (Nat.lt_succ_self k)).not_ge hle

/-- E-continuity forces the new limit to be iterationSup. -/
theorem E_continuity_forces_iterationSup {rows : Rows}
    (hR : presents (· ≤ 2) false rows) {H : Ord → Ord}
    (hfinite : ∀ n, H (U.t (repeated 0 n)) = value n)
    (hE : H (U.t (source 1)) =
      ⨆ m : ℕ, H (U.t (U.E (m+1) (source 1)))) :
    H (U.t (source 1)) = iterationSup := by
  rw [hE]
  have hEF : ∀ m : ℕ, U.E (m+1) (source 1) = repeated 0 (2^(m+1)-1) :=
    fun m => limitRow_E 0 (m+1)
  simp only [hEF,hfinite]
  exact E_value_iSup hR

/-- Full first-row saturation cannot provide the E-continuous next limit
for this corrected finite-iteration assignment. -/
theorem no_full_chain_E_limit {rows : Rows}
    (hR : presents (· ≤ 2) false rows) {k : ℕ} (hk : 2≤k) (n : ℕ) :
    ¬ ∃ H : Ord → Ord,
      (∀ l, H (U.t (repeated 0 l)) = value l) ∧
      H (U.t (source 1)) =
        (⨆ m : ℕ, H (U.t (U.E (m+1) (source 1)))) ∧
      H (U.t (source 1)) = RnCrossBlockCode.value k n := by
  rintro ⟨H,hfinite,hE,hchain⟩
  have heq := E_continuity_forces_iterationSup hR hfinite hE
  rw [hchain] at heq
  exact (iterationSup_lt_chain_value hR hk n).ne heq.symm

end LogicUnity.CrossRepo.RnLimitIterationCode
