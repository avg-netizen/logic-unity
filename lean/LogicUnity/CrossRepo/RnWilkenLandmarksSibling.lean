import LogicUnity.CrossRepo.RnSigmaOmegaBound
import LogicUnity.CrossRepo.RnKappaIndex

/-!
# Wilken 2021 landmarks for pure order two, II: what `B(n)` and `σ` measure

Lane: claudep F3 (`lanes/claudep/F3-wilken-landmarks`).

`B n = RnLimitRowCode.value n` is the value of the sibling code: points `r, c, b, x₁ … xₙ`
with `r ≤₁` everything, `c ≤₁` everything above it, and `c <₂ b`.
`σ = RnLimitIterationCode.iterationSup = sup_n B(n)`.

This file restates `B(n)` in the language of `lh`, for every `presents (· ≤ 2) false rows`:

* `cov_of_pair_reaching`, `value_le_of_pair`: if `r < c < b`, `c <₂ b` and `r, c ≤₁ b + n`,
  then `B(n) ≤ b + n` (no limit hypothesis on the reached point).
* `value_pair`, **`value_isLeast`**: `B(n)` is the least `b + n` of that form.
* **`value_pair_lh`**: at the minimum, `lh(c) = b + n` exactly, and `b + n = lh(ρ)` for a
  `≤₁`-minimal `ρ < c`.  So `B(n)` is the least `lh(c)` of a `<₂`-source `c` (above a
  `≤₁`-predecessor) that reaches exactly `n` points past its `<₂`-target.
* `value_succ_is_succ`: `B(n+1)` is a successor ordinal.
* **`iterationSup_le_iff`**: `σ ≤ E` iff for every `n` such a pair with `b + n < E` exists.
* `value_le_of_epsilon_reach`: conditional upper bound from three relations at `E`
  (the proposed instance at `E = ε_ω`, `n = 1` still needs independent verification).

Nothing in this file evaluates `B(n)` for `n ≥ 1`; it reduces the question to which
`<₂`-pairs `c <₂ b` have `lh(c) > b`.
-/

namespace LogicUnity.CrossRepo.RnWilkenLandmarksSibling

open OriginalProblems.Patterns Ordinal Order
open LogicUnity.CrossRepo.RnCorrespondenceCap
open LogicUnity.CrossRepo.RnExtentGap
open LogicUnity.CrossRepo.RnUnitWrapping
open LogicUnity.CrossRepo.RnWrappingMinima
open LogicUnity.CrossRepo.RnLimitRowCode
open LogicUnity.CrossRepo.RnLimitIterationCode
open LogicUnity.CrossRepo.RnSerialCalibration (HardWall)
open LogicUnity.CrossRepo.RnKappaIndex
open Proofs.N61

local notation "B" => RnLimitRowCode.value

variable {rows : Rows}

/-- A pair `c <₂ b` under `r`, with `r` and `c` reaching `b + n` in row one, carries the
`n`-th sibling diagram on `r, c, b, b+1, …, b+n`. -/
theorem cov_of_pair_reaching (hR : presents (· ≤ 2) false rows) {r c b : Ord} (hrc : r < c)
    (hcb : c < b) (n : ℕ) (hr : rows 1 r (b + (n : Ord))) (hc : rows 1 c (b + (n : Ord)))
    (hpair : rows 2 c b) : Cov rows (diagram n) (spanLabels r c b n) := by
  have h1 : (· ≤ 2) (1 : ℕ) := by decide
  have h2 : (· ≤ 2) (2 : ℕ) := by decide
  have hmono := spanLabels_strictMono hrc hcb n
  have htop : ∀ j, spanLabels r c b n j ≤ b + (n : Ord) := fun j => by
    have h := hmono.monotone (top_greatest n j)
    rwa [spanLabels_top] at h
  refine ⟨hmono, ?_⟩
  intro q hq i j hij
  rcases hq with rfl | rfl
  · change first i.val j.val at hij
    rcases hij.2 with heq | hi
    · have he : i = j := Fin.ext heq
      subst j
      exact first_of_second hR h1 h2 (second_refl_of_presents hR h2 _)
    · have hle := hmono.monotone (show i ≤ j from hij.1)
      have hj := htop j
      rcases (show i.val = 0 ∨ i.val = 1 by omega) with hi | hi
      · simp only [spanLabels, if_pos hi] at hle ⊢
        exact rowOne_between hR h1 hle hj hr
      · have hi0 : i.val ≠ 0 := by omega
        simp only [spanLabels, if_neg hi0, if_pos hi] at hle ⊢
        exact rowOne_between hR h1 hle hj hc
  · change second i.val j.val at hij
    rcases hij with heq | ⟨hi, hj⟩
    · have he : i = j := Fin.ext heq
      subst j
      exact second_refl_of_presents hR h2 _
    · simpa [spanLabels, hi, hj] using hpair

/-- Upper bound for `B(n)` from any `<₂`-pair whose source reaches `n` points past the target. -/
theorem value_le_of_pair (hR : presents (· ≤ 2) false rows) {r c b : Ord} (hrc : r < c)
    (hcb : c < b) (n : ℕ) (hr : rows 1 r (b + (n : Ord))) (hc : rows 1 c (b + (n : Ord)))
    (hpair : rows 2 c b) : B n ≤ b + (n : Ord) := by
  have h := RnLimitRowCode.value_le hR (cov_of_pair_reaching hR hrc hcb n hr hc hpair)
  rwa [spanLabels_top] at h

/-- `B(n)` is attained by such a pair. -/
theorem value_pair (hR : presents (· ≤ 2) false rows) (n : ℕ) :
    ∃ r c b : Ord, r < c ∧ c < b ∧ rows 1 r (b + (n : Ord)) ∧ rows 1 c (b + (n : Ord)) ∧
      rows 2 c b ∧ B n = b + (n : Ord) := by
  have hf : Cov rows (diagram n) (minimumMap rows (diagram n)) := (diagram_isLeast hR n).1
  have htop := minimum_top_eq hR n
  let i0 : Fin (diagram n).n := ⟨0, by change 0 < 3 + n; omega⟩
  refine ⟨minimumMap rows (diagram n) i0, minimumMap rows (diagram n) (unitSource n),
    minimumMap rows (diagram n) (pivot n), hf.1 (by change 0 < 1; decide),
    hf.1 (by change 1 < 2; decide), ?_, ?_, ?_, value_eq_pivot_add hR n⟩
  · rw [← htop]
    exact hf.2 1 (Or.inl rfl) i0 (top n)
      (show first 0 (2 + n) from ⟨by omega, Or.inr (by omega)⟩)
  · rw [← htop]
    exact hf.2 1 (Or.inl rfl) (unitSource n) (top n)
      (show first 1 (2 + n) from ⟨by omega, Or.inr le_rfl⟩)
  · exact hf.2 2 (Or.inr rfl) (unitSource n) (pivot n)
      (show second 1 2 from Or.inr ⟨rfl, rfl⟩)

/-- `v = b + n` for a `<₂`-pair `c <₂ b` above `r`, with `r` and `c` reaching `b + n`. -/
def PairReach (rows : Rows) (n : ℕ) (v : Ord) : Prop :=
  ∃ r c b : Ord, r < c ∧ c < b ∧ rows 1 r (b + (n : Ord)) ∧ rows 1 c (b + (n : Ord)) ∧
    rows 2 c b ∧ v = b + (n : Ord)

/-- **`B(n)` is the least `b + n` such that some `<₂`-pair `c <₂ b` (under a
`≤₁`-predecessor) has `c ≤₁ b + n`.** -/
theorem value_isLeast (hR : presents (· ≤ 2) false rows) (n : ℕ) :
    IsLeast {v | PairReach rows n v} (B n) :=
  ⟨value_pair hR n, by
    rintro v ⟨r, c, b, hrc, hcb, hr, hc, hp, rfl⟩
    exact value_le_of_pair hR hrc hcb n hr hc hp⟩

/-- **At the minimum the reach is exact.** `B(n) = b + n = lh(c) = lh(ρ)` for a `<₂`-pair
`c <₂ b` and a `≤₁`-minimal `ρ < c`. -/
theorem value_pair_lh (hR : presents (· ≤ 2) false rows) (n : ℕ) :
    ∃ ρ c b : Ord, Min1 (rows 1) ρ ∧ ρ < c ∧ c < b ∧ rows 2 c b ∧
      IsLh (rows 1) ρ (b + (n : Ord)) ∧ IsLh (rows 1) c (b + (n : Ord)) ∧
      B n = b + (n : Ord) := by
  obtain ⟨r, c, b, hrc, hcb, hr, hc, hp, hv⟩ := value_pair hR n
  have hW : HardWall rows (b + (n : Ord)) := by
    rw [← hv]; exact RnSigmaOmegaBound.sibling_hardWall hR n
  have hW' : Wall (rows 1) (b + (n : Ord)) := hW
  exact ⟨root (rows 1) (b + (n : Ord)), c, b, root_min (laws hR) _,
    (root_le_of hr).trans_lt hrc, hcb, hp, hW'.isLh_root (laws hR),
    ⟨hc, fun y hy => not_lt.1 fun hlt => hW c (hcb.le.trans le_self_add) y hlt hy⟩, hv⟩

/-- `B(n+1)` is a successor ordinal. -/
theorem value_succ_is_succ (hR : presents (· ≤ 2) false rows) (n : ℕ) :
    ∃ x : Ord, B (n + 1) = x + 1 := by
  obtain ⟨_, _, b, -, -, -, -, -, hv⟩ := value_pair hR (n + 1)
  exact ⟨b + (n : Ord), by rw [hv, Nat.cast_succ, add_assoc]⟩

/-- **`σ ≤ E` iff for every `n` there is a `<₂`-pair `c <₂ b` (under a `≤₁`-predecessor `r`)
with `c ≤₁ b + n` and `b + n < E`.** -/
theorem iterationSup_le_iff (hR : presents (· ≤ 2) false rows) (E : Ord) :
    iterationSup ≤ E ↔ ∀ n : ℕ, ∃ r c b : Ord, r < c ∧ c < b ∧ rows 1 r (b + (n : Ord)) ∧
      rows 1 c (b + (n : Ord)) ∧ rows 2 c b ∧ b + (n : Ord) < E := by
  constructor
  · intro h n
    obtain ⟨r, c, b, hrc, hcb, hr, hc, hp, hv⟩ := value_pair hR n
    refine ⟨r, c, b, hrc, hcb, hr, hc, hp, ?_⟩
    rw [← hv]
    exact (value_lt_iterationSup hR n).trans_le h
  · intro h
    unfold iterationSup
    apply Ordinal.iSup_le
    intro n
    obtain ⟨r, c, b, hrc, hcb, hr, hc, hp, hlt⟩ := h n
    exact ((value_le_of_pair hR hrc hcb n hr hc hp).trans_lt hlt).le

/-- Conditional upper bound: if `E ≤₁ E·(ω+1)+n`, `E·ω <₂ E·(ω+1)` and `E·ω ≤₁ E·(ω+1)+n`,
then `B(n) ≤ E·(ω+1)+n`.  (Wilken 2021 prints these three relations for `E = ε_ω`, `n = 1`;
here they are hypotheses.) -/
theorem value_le_of_epsilon_reach (hR : presents (· ≤ 2) false rows) {E : Ord} (hE : 0 < E)
    (n : ℕ) (h1 : rows 1 E (E * (ω + 1) + (n : Ord))) (h2 : rows 2 (E * ω) (E * (ω + 1)))
    (h3 : rows 1 (E * ω) (E * (ω + 1) + (n : Ord))) : B n ≤ E * (ω + 1) + (n : Ord) := by
  have hE1 : E < E * ω := by
    simpa only [mul_one] using (mul_lt_mul_iff_of_pos_left hE).2 one_lt_omega0
  have hE2 : E * ω < E * (ω + 1) := (mul_lt_mul_iff_of_pos_left hE).2 (lt_add_one ω)
  exact value_le_of_pair hR hE1 hE2 n h1 h3 h2

end LogicUnity.CrossRepo.RnWilkenLandmarksSibling

#print axioms LogicUnity.CrossRepo.RnWilkenLandmarksSibling.cov_of_pair_reaching
#print axioms LogicUnity.CrossRepo.RnWilkenLandmarksSibling.value_isLeast
#print axioms LogicUnity.CrossRepo.RnWilkenLandmarksSibling.value_pair_lh
#print axioms LogicUnity.CrossRepo.RnWilkenLandmarksSibling.value_succ_is_succ
#print axioms LogicUnity.CrossRepo.RnWilkenLandmarksSibling.iterationSup_le_iff
#print axioms LogicUnity.CrossRepo.RnWilkenLandmarksSibling.value_le_of_epsilon_reach
