import LogicUnity.CrossRepo.RnAnFamilyLaws
import LogicUnity.CrossRepo.RnHardWall
import LogicUnity.CrossRepo.RnSerialCalibration
import Proofs.N61.FiniteCodeExtensions

/-!
# The `A n` codes and the calibration law at an open wall

Draft note: `tracks/A-reflection-algebra/notes/drafts/I1-RN-AN-FAMILY-draft.md`.
Setting: `presents (· ≤ 2) false rows`.

`A n` (A-R1033, Gemini's `p_ep·N(3)^n` image) has points `0 < 1 < … < n+2`, the required
edges `0 ≤₁ n+2` and `1 <₂ 2`, and their closure.  `anCode n` is its original order-two code
(`anCode_pattern`).  `ACov rows n g` is a positive cover on natural indices
(`acov_of_covers`, `covers_of_acov`).

**Calibration law** (`calib_*`).  Let `X` be an open wall with `[X, X+w+e] ≅ [ε₀, P]`,
`X ≤₁ X + w + e + n`, and every cover of `A n` rooted at or above `X`.  Then
`μ = (X, X+w, X+w+e, X+w+e+1, …, X+w+e+n)` is a positive cover lying pointwise below every
positive cover (`calib_isLeast`), the value of `anCode n` is `X + (w + e + n)`
(`calib_valueIs`), and, if `X` is not a row-two source up to `X+w+e+n`, `μ` is an exact
signed realization through row two (`calib_exact`).
-/

namespace LogicUnity.CrossRepo.RnAnFamily

open Classical Ordinal OriginalProblems.Patterns
open LogicUnity.CrossRepo.RnSerialCalibration
open LogicUnity.CrossRepo.RnTopPointUnconditional
open Proofs.N61 (encodeMatrix size_encodeMatrix rel_encodeMatrix)
open scoped Ordinal

variable {rows : Rows}

local notation "eT" => LogicUnity.CrossRepo.RnTopPoint.e
local notation "wT" => LogicUnity.CrossRepo.RnTopPoint.w

/-! ### 1. Chains -/

theorem chain_lt {m : ℕ} {g : ℕ → Ord} (h : ∀ i, i < m → g i < g (i + 1)) {i j : ℕ}
    (hij : i < j) (hj : j ≤ m) : g i < g j := by
  induction j with
  | zero => omega
  | succ j ih =>
    rcases Nat.lt_succ_iff_lt_or_eq.1 hij with h' | rfl
    · exact (ih h' (by omega)).trans (h j (by omega))
    · exact h i (by omega)

theorem chain_le {m : ℕ} {g : ℕ → Ord} (h : ∀ i, i < m → g i < g (i + 1)) {i j : ℕ}
    (hij : i ≤ j) (hj : j ≤ m) : g i ≤ g j := by
  rcases hij.lt_or_eq with h' | rfl
  · exact (chain_lt h h' hj).le
  · exact le_rfl

theorem chain_add {m : ℕ} {g : ℕ → Ord} (h : ∀ i, i < m → g i < g (i + 1)) (i : ℕ) :
    ∀ j : ℕ, i + j ≤ m → g i + j ≤ g (i + j)
  | 0, _ => by simp
  | j + 1, hj => by
    have h1 := (chain_add h i j (by omega)).trans_lt (h (i + j) (by omega))
    rw [Nat.cast_succ, ← add_assoc, show i + (j + 1) = i + j + 1 by omega]
    exact Order.add_one_le_of_lt h1

/-! ### 2. Covers of `A n` on natural indices -/

/-- A positive cover of `A n`: `0 < 1 < … < n+2`, `0 ≤₁ n+2`, `1 <₂ 2`. -/
def ACov (rows : Rows) (n : ℕ) (g : ℕ → Ord) : Prop :=
  (∀ i, i < n + 2 → g i < g (i + 1)) ∧ rows 1 (g 0) (g (n + 2)) ∧ rows 2 (g 1) (g 2)

theorem ACov.shift (hR : presents (· ≤ 2) false rows) {n : ℕ} {g : ℕ → Ord} {K : Ord}
    (hK : HardWall rows K) (hKg : ∀ i ≤ n + 2, K ≤ g i) (h : ACov rows n g) :
    ACov rows n (fun i => g i - K) := by
  refine ⟨fun i hi => sub_lt_sub_of_le (hKg i (by omega)) (h.1 i hi), ?_, ?_⟩
  · exact (shift_down hR hK (Or.inl rfl) (hKg 0 (by omega))
      (chain_le h.1 (Nat.zero_le _) le_rfl)).2 h.2.1
  · exact (shift_down hR hK (Or.inr rfl) (hKg 1 (by omega))
      (chain_le h.1 (show 1 ≤ 2 by omega) (by omega))).2 h.2.2

theorem ACov.restrict (hR : presents (· ≤ 2) false rows) {n : ℕ} {g : ℕ → Ord}
    (h : ACov rows (n + 1) g) : ACov rows n g := by
  refine ⟨fun i hi => h.1 i (by omega), ?_, h.2.2⟩
  exact rows1_between hR (chain_le h.1 (Nat.zero_le _) (by omega))
    (chain_le h.1 (show n + 2 ≤ n + 1 + 2 by omega) le_rfl) h.2.1

theorem ACov.top {n : ℕ} {g : ℕ → Ord} (h : ACov rows n g) : g 2 + n ≤ g (n + 2) := by
  have := chain_add h.1 2 n (by omega)
  rwa [show 2 + n = n + 2 by omega] at this

/-! ### 3. The original code -/

def first (i j : ℕ) : Prop := i ≤ j ∧ (i = j ∨ i = 0 ∨ (i = 1 ∧ j = 2))

def second (i j : ℕ) : Prop := i = j ∨ (i = 1 ∧ j = 2)

instance (i j : ℕ) : Decidable (first i j) :=
  inferInstanceAs (Decidable (i ≤ j ∧ (i = j ∨ i = 0 ∨ (i = 1 ∧ j = 2))))

instance (i j : ℕ) : Decidable (second i j) :=
  inferInstanceAs (Decidable (i = j ∨ (i = 1 ∧ j = 2)))

/-- The original order-two code of `A n` (size `n + 3`). -/
def anCode (n : ℕ) : ℕ :=
  encodeMatrix 2 (n + 3) (fun r i j => if r = 1 then decide (first i j) else decide (second i j))

theorem anCode_size (n : ℕ) : size (anCode n) = n + 3 := size_encodeMatrix _ _ _

theorem anCode_first {n i j : ℕ} (hi : i < n + 3) (hj : j < n + 3) :
    rel (anCode n) 1 i j ↔ first i j := by
  rw [anCode, rel_encodeMatrix _ _ _ (by decide) (by decide) hi hj]
  simp

theorem anCode_second {n i j : ℕ} (hi : i < n + 3) (hj : j < n + 3) :
    rel (anCode n) 2 i j ↔ second i j := by
  rw [anCode, rel_encodeMatrix _ _ _ (by decide) (by decide) hi hj]
  simp

theorem anCode_pattern (n : ℕ) : pattern 2 (anCode n) := by
  refine ⟨by rw [anCode_size]; omega, ?_⟩
  intro r hr x hx y hy z hz
  rw [anCode_size] at hx hy hz
  have hz0 (a b : ℕ) : rel (anCode n) 0 a b ↔ a ≤ b := by simp [rel]
  rcases (show r = 0 ∨ r = 1 by omega) with rfl | rfl
  · simp only [zero_add, anCode_first hx hx, anCode_first hx hy, anCode_first hy hz,
      anCode_first hx hz, hz0]
    unfold first
    omega
  · simp only [show 1 + 1 = 2 from rfl, anCode_second hx hx, anCode_second hx hy,
      anCode_second hy hz, anCode_second hx hz, anCode_first hx hy, anCode_first hy hz]
    unfold first second
    omega

/-- A labelling of the code's carrier read on natural indices. -/
noncomputable def toN {n : ℕ} (f : Fin (size (anCode n)) → Ord) (i : ℕ) : Ord :=
  if h : i < size (anCode n) then f ⟨i, h⟩ else 0

theorem toN_val {n : ℕ} (f : Fin (size (anCode n)) → Ord) (i : Fin (size (anCode n))) :
    toN f i.val = f i := by
  simp [toN, i.isLt]

/-- A labelling on natural indices restricted to the code's carrier. -/
def ofN (n : ℕ) (g : ℕ → Ord) : Fin (size (anCode n)) → Ord := fun i => g i.val

theorem acov_of_covers {n : ℕ} {f : Fin (size (anCode n)) → Ord}
    (hf : covers rows 2 (anCode n) f) : ACov rows n (toN f) := by
  have hs := anCode_size n
  have e : ∀ i (h : i < n + 3), toN f i = f ⟨i, by omega⟩ := fun i h => by
    simp [toN, show i < size (anCode n) by omega]
  refine ⟨fun i hi => ?_, ?_, ?_⟩
  · rw [e i (by omega), e (i + 1) (by omega)]
    exact hf.1 (show (⟨i, _⟩ : Fin (size (anCode n))) < ⟨i + 1, _⟩ from Nat.lt_succ_self i)
  · rw [e 0 (by omega), e (n + 2) (by omega)]
    exact hf.2 1 (by decide) ⟨0, _⟩ ⟨n + 2, _⟩
      ((anCode_first (i := 0) (j := n + 2) (by omega) (by omega)).2 ⟨by omega, Or.inr (Or.inl rfl)⟩)
  · rw [e 1 (by omega), e 2 (by omega)]
    exact hf.2 2 le_rfl ⟨1, _⟩ ⟨2, _⟩ ((anCode_second (i := 1) (j := 2) (by omega) (by omega)).2 (Or.inr ⟨rfl, rfl⟩))

theorem covers_of_acov (hR : presents (· ≤ 2) false rows) {n : ℕ} {g : ℕ → Ord}
    (h : ACov rows n g) : covers rows 2 (anCode n) (ofN n g) := by
  have hs := anCode_size n
  refine ⟨fun i j hij => chain_lt h.1 hij (by have := j.isLt; omega), ?_⟩
  intro k hk i j hrel
  have hi : i.val < n + 3 := by have := i.isLt; omega
  have hj : j.val < n + 3 := by have := j.isLt; omega
  simp only [ofN]
  rcases (show k = 0 ∨ k = 1 ∨ k = 2 by omega) with rfl | rfl | rfl
  · rw [RnRow1Exactness.rel_zero_iff] at hrel
    exact (hR.1 _ _).2 (chain_le h.1 hrel (by omega))
  · rw [anCode_first hi hj] at hrel
    rcases hrel with ⟨hle, heq | h0 | ⟨h1, h2⟩⟩
    · rw [heq]; exact rows_refl hR one_pos (by decide) _
    · rw [h0] at hle ⊢
      exact rows1_between hR (chain_le h.1 hle (by omega)) (chain_le h.1 (by omega) le_rfl) h.2.1
    · rw [h1, h2]; exact rows2_rows1 hR h.2.2
  · rw [anCode_second hi hj] at hrel
    rcases hrel with heq | ⟨h1, h2⟩
    · rw [heq]; exact rows_refl hR (by decide) le_rfl _
    · rw [h1, h2]; exact h.2.2

/-! ### 4. The calibration law at an open wall -/

/-- Offsets of the least cover: `0, w, w+e, w+e+1, …`. -/
noncomputable def off (i : ℕ) : Ord :=
  if i = 0 then 0 else if i = 1 then wT else wT + eT + ((i - 2 : ℕ) : Ord)

theorem off_zero : off 0 = 0 := rfl
theorem off_one : off 1 = wT := by simp [off]
theorem off_two : off 2 = wT + eT := by simp [off]
theorem off_ge {i : ℕ} (hi : 2 ≤ i) : off i = wT + eT + ((i - 2 : ℕ) : Ord) := by
  simp [off, show i ≠ 0 by omega, show i ≠ 1 by omega]

theorem off_lt (i : ℕ) : off i < off (i + 1) := by
  rcases (show i = 0 ∨ i = 1 ∨ 2 ≤ i by omega) with rfl | rfl | hi
  · rw [off_zero, off_one]; exact RnTopPoint.w_pos
  · rw [off_one, off_two]; exact lt_add_pos wT RnTopPoint.e_pos
  · rw [off_ge hi, off_ge (by omega)]
    apply (add_lt_add_iff_left _).2
    exact_mod_cast (show i - 2 < i + 1 - 2 by omega)

theorem off_pos {i : ℕ} (hi : 0 < i) : 0 < off i := by
  have := chain_lt (m := i) (fun j _ => off_lt j) hi le_rfl
  rwa [off_zero] at this

/-- The least cover `μ = X + off`. -/
noncomputable def mu (X : Ord) (i : ℕ) : Ord := X + off i

theorem mu_step (X : Ord) (i : ℕ) : mu X i < mu X (i + 1) :=
  (add_lt_add_iff_left X).2 (off_lt i)

theorem mu_top (X : Ord) (n : ℕ) : mu X (n + 2) = X + (wT + eT + n) := by
  rw [mu, off_ge (by omega), show n + 2 - 2 = n by omega]

section Calib

variable {X : Ord} {n : ℕ}

theorem calib_acov (hR : presents (· ≤ 2) false rows)
    (hI : IsoBelow rows X eT (wT + eT + 1)) (hreach : rows 1 X (X + (wT + eT + n))) :
    ACov rows n (mu X) := by
  refine ⟨fun i _ => mu_step X i, ?_, ?_⟩
  · rw [mu_top]; simpa [mu, off_zero] using hreach
  · rw [mu, mu, off_one, off_ge (le_refl 2)]
    simpa [add_assoc] using pair_of_iso hI hR

theorem calib_least (hR : presents (· ≤ 2) false rows) (hX : OpenWall rows X)
    (hI : IsoBelow rows X eT (wT + eT + 1)) (hroot : ∀ g, ACov rows n g → X ≤ g 0)
    {g : ℕ → Ord} (hg : ACov rows n g) {i : ℕ} (hi : i ≤ n + 2) : mu X i ≤ g i := by
  have h0 := hroot g hg
  have h1 : X + wT ≤ g 1 :=
    src_of_iso hR hX hI (h0.trans_lt (hg.1 0 (by omega))) (hg.1 1 (by omega)) hg.2.2
  have h2 : X + wT + eT ≤ g 2 :=
    pf_of_iso hR hI ((le_self_add.trans h1)) (hg.1 1 (by omega)) hg.2.2
  rcases (show i = 0 ∨ i = 1 ∨ 2 ≤ i by omega) with rfl | rfl | hi2
  · simpa [mu, off_zero] using h0
  · rw [mu, off_one]; exact h1
  · rw [mu, off_ge hi2, ← add_assoc, ← add_assoc]
    have := chain_add hg.1 2 (i - 2) (by omega)
    rw [show 2 + (i - 2) = i by omega] at this
    exact (add_le_add h2 (le_refl _)).trans this

/-- **The least cover.** `μ` is the pointwise least positive cover of `anCode n`. -/
theorem calib_isLeast (hR : presents (· ≤ 2) false rows) (hX : OpenWall rows X)
    (hI : IsoBelow rows X eT (wT + eT + 1)) (hreach : rows 1 X (X + (wT + eT + n)))
    (hroot : ∀ g, ACov rows n g → X ≤ g 0) :
    IsLeast {f | covers rows 2 (anCode n) f} (ofN n (mu X)) := by
  refine ⟨covers_of_acov hR (calib_acov hR hI hreach), ?_⟩
  intro f hf i
  have hi : i.val ≤ n + 2 := by have := i.isLt; have := anCode_size n; omega
  rw [← toN_val f i]
  exact calib_least hR hX hI hroot (acov_of_covers hf) hi

/-- **The value.** `valueIs rows 2 (anCode n) (X + (w + e + n))`. -/
theorem calib_valueIs (hR : presents (· ≤ 2) false rows) (hX : OpenWall rows X)
    (hI : IsoBelow rows X eT (wT + eT + 1)) (hreach : rows 1 X (X + (wT + eT + n)))
    (hroot : ∀ g, ACov rows n g → X ≤ g 0) :
    valueIs rows 2 (anCode n) (X + (wT + eT + n)) := by
  have hs := anCode_size n
  refine ⟨⟨ofN n (mu X), covers_of_acov hR (calib_acov hR hI hreach), ?_, ?_⟩, ?_⟩
  · exact ⟨⟨n + 2, by omega⟩, mu_top X n⟩
  · rintro _ ⟨i, rfl⟩
    rw [← mu_top X n]
    exact chain_le (m := n + 2) (fun j _ => mu_step X j) (by have := i.isLt; omega) le_rfl
  · rintro β ⟨f, hf, hβ⟩
    have htop := hβ.2 ⟨⟨n + 2, by omega⟩, rfl⟩
    rw [← mu_top X n]
    refine le_trans ?_ htop
    rw [← toN_val f ⟨n + 2, by omega⟩]
    exact calib_least hR hX hI hroot (acov_of_covers hf) le_rfl

/-- **Exactness.** The least cover is an exact signed realization through row two. -/
theorem calib_exact (hR : presents (· ≤ 2) false rows) (hX : OpenWall rows X)
    (hI : IsoBelow rows X eT (wT + eT + 1)) (hreach : rows 1 X (X + (wT + eT + n)))
    (hnr2 : ∀ c, 0 < c → c ≤ wT + eT + n → ¬ rows 2 X (X + c)) :
    RnRow1Exactness.ExactThrough rows 2 (anCode n) (ofN n (mu X)) := by
  have hcov := covers_of_acov hR (calib_acov hR hI hreach)
  have hmono : ∀ {i j : ℕ}, i < j → mu X i < mu X j := fun {_ j} h =>
    chain_lt (m := j) (fun k _ => mu_step X k) h le_rfl
  -- row one: any edge is required
  have h1 : ∀ i j : ℕ, i < n + 3 → j < n + 3 → rows 1 (mu X i) (mu X j) → first i j := by
    intro i j hi hj h
    have hij : i ≤ j := by
      by_contra hlt
      exact (not_le.2 (hmono (not_le.1 hlt))) (rows_le hR (by decide) h)
    refine ⟨hij, ?_⟩
    rcases hij.lt_or_eq with hlt | heq
    · rcases (show i = 0 ∨ (i = 1 ∧ j = 2) ∨ (1 ≤ i ∧ 3 ≤ j) by omega) with h0 | h12 | ⟨hi1, hj3⟩
      · exact Or.inr (Or.inl h0)
      · exact Or.inr (Or.inr h12)
      · exfalso
        have hjge : X + wT + eT + 1 ≤ mu X j := by
          rw [mu, off_ge (by omega), ← add_assoc, ← add_assoc]
          exact (add_le_add_iff_left _).2 (by exact_mod_cast (show 1 ≤ j - 2 by omega))
        rcases (show i = 1 ∨ i = 2 ∨ 3 ≤ i by omega) with rfl | rfl | hi3
        · rw [mu, off_one] at h
          exact interior_of_iso hR hX hI RnTopPoint.w_pos le_self_add
            (rows1_between hR ((le_self_add : X + wT ≤ X + wT + eT).trans le_self_add)
              hjge h)
        · rw [mu, off_two] at h
          have h' := rows1_between hR (by rw [← add_assoc]; exact le_self_add) hjge h
          exact interior_of_iso hR hX hI (RnTopPoint.w_pos.trans_le le_self_add) le_rfl h'
        · rw [mu, mu, off_ge (by omega), off_ge (by omega)] at h
          have hsucc : ((i - 2 : ℕ) : Ord) = ((i - 3 : ℕ) : Ord) + 1 := by
            rw [← Nat.cast_succ]; congr 1; omega
          rw [hsucc, ← add_assoc, ← add_assoc] at h
          refine not_rows1_succ hR ?_ h
          rw [← add_assoc X (wT + eT), add_assoc (X + (wT + eT))]
          apply (add_lt_add_iff_left _).2
          exact_mod_cast (show i - 3 + 1 < j - 2 by omega)
    · exact Or.inl heq
  intro k hk i j
  have hs := anCode_size n
  have hi : i.val < n + 3 := by have := i.isLt; omega
  have hj : j.val < n + 3 := by have := j.isLt; omega
  simp only [ofN]
  rcases (show k = 0 ∨ k = 1 ∨ k = 2 by omega) with rfl | rfl | rfl
  · rw [RnRow1Exactness.rel_zero_iff, hR.1]
    constructor
    · intro h; exact chain_le (m := n + 2) (fun j _ => mu_step X j) h (by omega)
    · intro h
      by_contra hlt
      exact (not_le.2 (hmono (not_le.1 hlt))) h
  · rw [anCode_first hi hj]
    exact ⟨fun h => hcov.2 1 (by decide) i j ((anCode_first hi hj).2 h), h1 _ _ hi hj⟩
  · rw [anCode_second hi hj]
    refine ⟨fun h => hcov.2 2 le_rfl i j ((anCode_second hi hj).2 h), fun h => ?_⟩
    rcases h1 _ _ hi hj (rows2_rows1 hR h) with ⟨hle, heq | h0 | h12⟩
    · exact Or.inl heq
    · rcases hle.lt_or_eq with hlt | heq
      · exfalso
        rw [mu, mu, h0, off_zero, add_zero] at h
        refine hnr2 (off j.val) (off_pos (by omega)) ?_ h
        rcases (show j.val = 1 ∨ 2 ≤ j.val by omega) with h1' | h2'
        · rw [h1', off_one, add_assoc]; exact le_self_add
        · rw [off_ge h2']
          exact (add_le_add_iff_left _).2 (by exact_mod_cast (show j.val - 2 ≤ n by omega))
      · exact Or.inl heq
    · exact Or.inr h12

end Calib

end LogicUnity.CrossRepo.RnAnFamily
