import LogicUnity.CrossRepo.RnSharedRootCode

/-!
# Complete comparison for common-root serial unit images

The ordinal coordinates remain semantic definitions. Comparison uses only
unit counts and terminal free-tail lengths. A new block's proper row-two
source is a limit; consequently it lies beyond every finite successor of
the preceding block's top. This is the separation needed for lexicographic
comparison, without a numerical identification of any pair coordinate.
-/

namespace LogicUnity.CrossRepo.RnSharedRootComparison

open OriginalProblems.Patterns Ordinal
open LogicUnity.CrossRepo.RnSharedRootCode
open LogicUnity.CrossRepo.RnCompositionalSource
open LogicUnity.CrossRepo.RnExtentGap
open Proofs.N61

/-- The common-root positive covers on the explicit 3*k+1+n carrier. -/
def Realizes (rows : Rows) (k n : ℕ) (f : Fin ((3 * k + 1) + n) → Ord) : Prop :=
  StrictMono f ∧
    (∀ i j, first k i.val j.val → rows 1 (f i) (f j)) ∧
    (∀ i j, second k i.val j.val → rows 2 (f i) (f j))

/-- The last index, designated solely by the ordinary finite order. -/
def top (k n : ℕ) (h : 0 < (3 * k + 1) + n) : Fin ((3 * k + 1) + n) :=
  ⟨(3 * k + 1) + n - 1, by omega⟩

theorem top_greatest (k n : ℕ) (h : 0 < (3 * k + 1) + n) (i : Fin ((3 * k + 1) + n)) :
    i ≤ top k n h := by
  have := i.isLt
  change i.val ≤ (3 * k + 1) + n - 1
  omega

def toCodeIndex (k n : ℕ) (i : Fin ((3 * k + 1) + n)) : Fin (size (sharedCode k n)) :=
  ⟨i.val, by rw [sharedCode_size]; exact i.isLt⟩

def fromCodeIndex (k n : ℕ) (i : Fin (size (sharedCode k n))) : Fin ((3 * k + 1) + n) :=
  ⟨i.val, by rw [← sharedCode_size]; exact i.isLt⟩

theorem realizes_of_covers {rows : Rows} {k n : ℕ}
    {f : Fin (size (sharedCode k n)) → Ord} (hf : covers rows 2 (sharedCode k n) f) :
    Realizes rows k n (f ∘ toCodeIndex k n) := by
  refine ⟨fun i j hij => hf.1 hij, ?_, ?_⟩
  · intro i j h
    exact hf.2 1 (by decide) _ _ ((sharedCode_first i.isLt j.isLt).2 h)
  · intro i j h
    exact hf.2 2 le_rfl _ _ ((sharedCode_second i.isLt j.isLt).2 h)

theorem covers_of_realizes {rows : Rows}
    (hzero : ∀ a b, rows 0 a b ↔ a ≤ b) {k n : ℕ}
    {f : Fin ((3 * k + 1) + n) → Ord} (hf : Realizes rows k n f) :
    covers rows 2 (sharedCode k n) (f ∘ fromCodeIndex k n) := by
  refine ⟨fun i j hij => hf.1 hij, ?_⟩
  intro r hr i j hij
  have hi : i.val < (3 * k + 1) + n := (fromCodeIndex k n i).isLt
  have hj : j.val < (3 * k + 1) + n := (fromCodeIndex k n j).isLt
  have hcases : r = 0 ∨ r = 1 ∨ r = 2 := by omega
  rcases hcases with rfl | rfl | rfl
  · have hle : fromCodeIndex k n i ≤ fromCodeIndex k n j := by
      simpa [rel, fromCodeIndex] using hij
    exact (hzero _ _).2 (hf.1.monotone hle)
  · exact hf.2.1 _ _ ((sharedCode_first hi hj).1 hij)
  · exact hf.2.2 _ _ ((sharedCode_second hi hj).1 hij)

/-- Some explicit-carrier cover attains the original unmarked value. -/
theorem value_attained {rows : Rows} (hR : presents (· ≤ 2) false rows)
    {k n : ℕ} (hpos : 0 < (3 * k + 1) + n) :
    ∃ f, Realizes rows k n f ∧ f (top k n hpos) = value k n := by
  obtain ⟨g, hg, hmax⟩ := (value_spec hR k n).1
  let f := g ∘ toCodeIndex k n
  have hf : Realizes rows k n f := realizes_of_covers hg
  refine ⟨f, hf, le_antisymm (hmax.2 ⟨_, rfl⟩) ?_⟩
  obtain ⟨i, hi⟩ := hmax.1
  have hle := hf.1.monotone (top_greatest k n hpos (fromCodeIndex k n i))
  change g i ≤ f (top k n hpos) at hle
  exact hi ▸ hle

/-- Every explicit-carrier cover bounds the original unmarked value. -/
theorem value_le {rows : Rows} (hR : presents (· ≤ 2) false rows)
    {k n : ℕ} (hpos : 0 < (3 * k + 1) + n)
    {f : Fin ((3 * k + 1) + n) → Ord} (hf : Realizes rows k n f) :
    value k n ≤ f (top k n hpos) := by
  apply (value_spec hR k n).2
  refine ⟨f ∘ fromCodeIndex k n, covers_of_realizes hR.1 hf, ?_, ?_⟩
  · exact ⟨toCodeIndex k n (top k n hpos), rfl⟩
  · rintro _ ⟨i, rfl⟩
    exact hf.1.monotone (top_greatest k n hpos _)

/-- Forget terminal coordinates and later units; all surviving positive
requirements retain exactly the same labels. -/
def prefixIndex {k n l m : ℕ} (hsize : (3 * k + 1) + n ≤ (3 * l + 1) + m)
    (i : Fin ((3 * k + 1) + n)) : Fin ((3 * l + 1) + m) :=
  ⟨i.val, i.isLt.trans_le hsize⟩

theorem realizes_prefix {rows : Rows} {k n l m : ℕ}
    (hcount : k ≤ l) (hsize : (3 * k + 1) + n ≤ (3 * l + 1) + m)
    {f : Fin ((3 * l + 1) + m) → Ord} (hf : Realizes rows l m f) :
    Realizes rows k n (f ∘ prefixIndex hsize) := by
  refine ⟨fun i j hij => hf.1 hij, ?_, ?_⟩
  · intro i j hij
    apply hf.2.1
    change first l i.val j.val
    unfold first at *
    omega
  · intro i j hij
    apply hf.2.2
    change second l i.val j.val
    unfold second at *
    omega

/-- A longer terminal tail strictly increases the original value. -/
theorem value_tail_strict {rows : Rows} (hR : presents (· ≤ 2) false rows)
    {k n m : ℕ} (hk : 0 < k) (hnm : n < m) : value k n < value k m := by
  have hp : 0 < (3 * k + 1) + n := by omega
  have hq : 0 < (3 * k + 1) + m := by omega
  obtain ⟨f, hf, hfv⟩ := value_attained hR hq
  have hs : (3 * k + 1) + n ≤ (3 * k + 1) + m := by omega
  have hpre := realizes_prefix le_rfl hs hf
  apply (value_le hR hp hpre).trans_lt
  have hi : prefixIndex hs (top k n hp) < top k m hq := by
    change (3 * k + 1) + n - 1 < (3 * k + 1) + m - 1
    omega
  exact (hf.1 hi).trans_eq hfv

/-- Fill an arbitrary finite free tail with successive ordinals. -/
def tailLabel {k : ℕ} (hk : 0 < k) (f : Fin ((3 * k + 1) + 0) → Ord) (n : ℕ) :
    Fin ((3 * k + 1) + n) → Ord :=
  fun i => if hi : i.val < (3 * k + 1) then f ⟨i.val, by omega⟩
    else f (top k 0 (by omega)) + ((i.val - (3 * k + 1) + 1 : ℕ) : Ord)

private theorem row_refl {rows : Rows} (hR : presents (· ≤ 2) false rows)
    {r : ℕ} (hr : 0 < r) (hr2 : r ≤ 2) (a : Ord) : rows r a a :=
  (hR.2 r hr hr2 a a).2 ⟨le_rfl, fun _ _ _ _ _ _ _ => Iff.rfl⟩

theorem tailLabel_realizes {rows : Rows} (hR : presents (· ≤ 2) false rows)
    {k : ℕ} (hk : 0 < k) {f : Fin ((3 * k + 1) + 0) → Ord}
    (hf : Realizes rows k 0 f) (n : ℕ) :
    Realizes rows k n (tailLabel hk f n) := by
  refine ⟨?_, ?_, ?_⟩
  · intro i j hij
    change i.val < j.val at hij
    by_cases hi : i.val < (3 * k + 1) <;> by_cases hj : j.val < (3 * k + 1)
    · simpa only [tailLabel, dif_pos hi, dif_pos hj] using
        hf.1 (show (⟨i.val, by omega⟩ : Fin ((3 * k + 1) + 0)) < ⟨j.val, by omega⟩ from hij)
    · simp only [tailLabel, dif_pos hi, dif_neg hj]
      have hle := hf.1.monotone (top_greatest k 0 (by omega) ⟨i.val, by omega⟩)
      apply hle.trans_lt
      have hpos : (0 : Ord) < ((j.val - (3 * k + 1) + 1 : ℕ) : Ord) := by
        exact_mod_cast (Nat.succ_pos (j.val - (3 * k + 1)))
      simpa only [add_zero] using (add_lt_add_iff_left (f (top k 0 (by omega)))).2 hpos
    · omega
    · simp only [tailLabel, dif_neg hi, dif_neg hj]
      apply (add_lt_add_iff_left _).2
      have h : i.val - (3 * k + 1) + 1 < j.val - (3 * k + 1) + 1 := by omega
      exact_mod_cast h
  · intro i j hij
    rcases hij.2 with hsame | ⟨hj,hblock⟩
    · have he : i = j := Fin.ext hsame
      subst j
      exact row_refl hR (by decide) (by decide) _
    · have hi : i.val < (3*k+1) := by have := hij.1; omega
      have hj' : j.val < (3*k+1) := by omega
      simp only [tailLabel, dif_pos hi, dif_pos hj']
      exact hf.2.1 ⟨i.val,by omega⟩ ⟨j.val,by omega⟩ hij
  · intro i j hij
    rcases hij with hsame | ⟨hmod,hstep,hj⟩
    · have he : i = j := Fin.ext hsame
      subst j
      exact row_refl hR (by decide) (by decide) _
    · have hi : i.val < (3*k+1) := by omega
      have hj' : j.val < (3*k+1) := by omega
      simp only [tailLabel,dif_pos hi,dif_pos hj']
      exact hf.2.2 ⟨i.val,by omega⟩ ⟨j.val,by omega⟩ (Or.inr ⟨hmod,hstep,hj⟩)

theorem tailLabel_top {k : ℕ} (hk : 0 < k) (f : Fin ((3 * k + 1) + 0) → Ord) (n : ℕ) :
    tailLabel hk f n (top k n (by omega)) = f (top k 0 (by omega)) + (n : Ord) := by
  cases n with
  | zero =>
    have h : (top k 0 (by omega)).val < (3 * k + 1) := by dsimp [top]; omega
    simp only [tailLabel, dif_pos h, Nat.cast_zero, add_zero]
  | succ n =>
    have h : ¬ (top k (n + 1) (by omega)).val < (3 * k + 1) := by dsimp [top]; omega
    simp only [tailLabel, dif_neg h]
    have he : (top k (n + 1) (by omega)).val - (3 * k + 1) + 1 = n + 1 := by
      dsimp [top]
      omega
    rw [he]

/-- A cover of the unit part gives the expected finite-tail upper bound. -/
theorem value_le_tail {rows : Rows} (hR : presents (· ≤ 2) false rows)
    {k : ℕ} (hk : 0 < k) {f : Fin ((3 * k + 1) + 0) → Ord}
    (hf : Realizes rows k 0 f) (n : ℕ) :
    value k n ≤ f (top k 0 (by omega)) + (n : Ord) := by
  simpa only [tailLabel_top] using
    value_le hR (show 0 < (3 * k + 1) + n by omega) (tailLabel_realizes hR hk hf n)

/-- Every additional unit block lies beyond every finite tail of all earlier
blocks. Only semantic source limitness is used for the strict separation. -/
theorem value_count_strict {rows : Rows} (hR : presents (· ≤ 2) false rows)
    {k l : ℕ} (hk : 0 < k) (hkl : k < l) (n m : ℕ) : value k n < value l m := by
  have hpos : 0 < (3 * l + 1) + m := by omega
  obtain ⟨f, hf, hfv⟩ := value_attained hR hpos
  have hsize : (3 * k + 1) + 0 ≤ (3 * l + 1) + m := by omega
  let g := f ∘ prefixIndex hsize
  have hg : Realizes rows k 0 g := realizes_prefix hkl.le hsize hf
  let c : Fin ((3 * l + 1) + m) := ⟨(3 * k + 1) + 1, by omega⟩
  let b : Fin ((3 * l + 1) + m) := ⟨(3 * k + 1) + 2, by omega⟩
  have hcb : c < b := by change (3 * k + 1) + 1 < (3 * k + 1) + 2; omega
  have hpair : rows 2 (f c) (f b) := by
    apply hf.2.2
    change second l ((3 * k + 1) + 1) ((3 * k + 1) + 2)
    unfold second
    omega
  have hlim := strict_row_source_isLimit hR (by decide : 0 < 2) (by decide : 2 ≤ 2)
    (hf.1 hcb) hpair
  have hprev : g (top k 0 (by omega)) < f c := by
    apply hf.1
    change (3 * k + 1) + 0 - 1 < (3 * k + 1) + 1
    omega
  apply (value_le_tail hR hk hg n).trans_lt
  exact (hlim.add_natCast_lt hprev n).trans_le
    ((hf.1.monotone (top_greatest l m hpos c)).trans_eq hfv)

/-- The complete strict comparison law for this original-code domain. -/
theorem value_lt_iff {rows : Rows} (hR : presents (· ≤ 2) false rows)
    {k l : ℕ} (hk : 0 < k) (hl : 0 < l) (n m : ℕ) :
    value k n < value l m ↔ k < l ∨ k = l ∧ n < m := by
  constructor
  · intro h
    rcases lt_trichotomy k l with hkl | rfl | hlk
    · exact Or.inl hkl
    · refine Or.inr ⟨rfl, ?_⟩
      by_contra hnm
      rcases eq_or_lt_of_le (Nat.le_of_not_gt hnm) with he | hlt
      · subst m
        exact lt_irrefl _ h
      · exact lt_asymm h (value_tail_strict hR hk hlt)
    · exact False.elim (lt_asymm h (value_count_strict hR hl hlk m n))
  · rintro (hkl | ⟨rfl, hnm⟩)
    · exact value_count_strict hR hk hkl n m
    · exact value_tail_strict hR hk hnm

/-- The executable comparator is correct for original unmarked values. -/
theorem cmp_value_lt {rows : Rows} (hR : presents (· ≤ 2) false rows)
    {k l : ℕ} (hk : 0 < k) (hl : 0 < l) (n m : ℕ) :
    cmp k n l m = .lt ↔ value k n < value l m := by
  rw [cmp_lt_iff, keyValue_lt_iff, value_lt_iff hR hk hl]

/-- Equality of values is exactly equality of the finite comparison keys. -/
theorem value_eq_iff {rows : Rows} (hR : presents (· ≤ 2) false rows)
    {k l : ℕ} (hk : 0 < k) (hl : 0 < l) (n m : ℕ) :
    value k n = value l m ↔ k = l ∧ n = m := by
  constructor
  · intro h
    have h1 := (value_lt_iff hR hk hl n m).not.mp (not_lt_of_ge h.ge)
    have h2 := (value_lt_iff hR hl hk m n).not.mp (not_lt_of_ge h.le)
    omega
  · rintro ⟨rfl, rfl⟩
    rfl

theorem value_le_iff {rows : Rows} (hR : presents (· ≤ 2) false rows)
    {k l : ℕ} (hk : 0 < k) (hl : 0 < l) (n m : ℕ) :
    value k n ≤ value l m ↔ k < l ∨ k = l ∧ n ≤ m := by
  rw [le_iff_lt_or_eq, value_lt_iff hR hk hl, value_eq_iff hR hk hl]
  omega

theorem cmp_value_eq {rows : Rows} (hR : presents (· ≤ 2) false rows)
    {k l : ℕ} (hk : 0 < k) (hl : 0 < l) (n m : ℕ) :
    cmp k n l m = .eq ↔ value k n = value l m := by
  rw [cmp_eq_iff, keyValue_eq_iff, value_eq_iff hR hk hl]

theorem cmp_value_gt {rows : Rows} (hR : presents (· ≤ 2) false rows)
    {k l : ℕ} (hk : 0 < k) (hl : 0 < l) (n m : ℕ) :
    cmp k n l m = .gt ↔ value l m < value k n := by
  rw [cmp_gt_iff, keyValue_lt_iff, value_lt_iff hR hl hk]

/-- Exact semantic constructor law for every finite free tail. -/
theorem value_tail_eq {rows : Rows} (hR : presents (· ≤ 2) false rows)
    {k : ℕ} (hk : 0 < k) (n : ℕ) :
    value k n = value k 0 + (n : Ord) := by
  apply le_antisymm
  · obtain ⟨f, hf, hfv⟩ := value_attained hR (show 0 < (3 * k + 1) + 0 by omega)
    simpa only [hfv] using value_le_tail hR hk hf n
  · induction n with
    | zero => simp
    | succ n ih =>
      have hstep := Order.add_one_le_of_lt (value_tail_strict hR hk (Nat.lt_succ_self n))
      have hinc : value k 0 + (n : Ord) + 1 ≤ value k n + 1 := by
        simpa only [Nat.cast_one] using (Ordinal.add_le_add_iff_right 1).2 ih
      simpa only [Nat.cast_succ, add_assoc] using hinc.trans hstep


end LogicUnity.CrossRepo.RnSharedRootComparison
