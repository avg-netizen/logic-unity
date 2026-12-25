import LogicUnity.CrossRepo.RoadPatMatRefl
import LogicUnity.CrossRepo.RnGeneralCoreHierarchy
import LogicUnity.CrossRepo.GeminiPatOrdLimitThreeAdditive

/-!
# Row 35 (`pattern-order`, §8): All-Order Limit-Source Reflection Hierarchy (`m ≥ r + 3`) and Order-4 Counterexample `(Q_m, B_m)` Refuting `C₄`

Extends the `r = 0` Limit-Source Reflection rule (`GeminiPatOrdPairPA`) and the exact
limit-closure threshold `m ≤ r + 2` (`GeminiPatOrdLimitClosureThreshold`) to a uniform
all-order sound reflection hierarchy in every pure or additive presentation `presents A b R`,
and constructs an explicit order-4 pair `(Q_m, B_m)` that is semantically equal for all
`m ≥ 4` while `(Q₄, B₄)` is undecided by `(D, W, R, T⁺)` (refuting `C₄`).

## Main Theorems

1. **All-Order Limit-Source Reflection (`limit_source_reflection_general`)**:
   In every presentation `presents A b R` (`b : Bool`), for all `r ≥ 0` and `m ≥ r + 3`
   with `∀ j, 1 ≤ j → j ≤ m → A j`, if `bnd < a₀ < a₁ < a₂` with `R m a₀ a₁`,
   `R (r + 1) a₁ a₂`, and `CofChain R r a₂ a₁`, then there exists `p₀` with `bnd < p₀ < a₀`
   such that:
   - `a₀` is a limit of `δ < a₀` with `R m p₀ δ` and `CofChain R r a₀ δ`,
   - `R (r + 2) p₀ a₀`,
   - for every `d` with `R (r + 2) a₀ d`, `d` is a limit of `δ < d` with `R m p₀ δ` and
     `CofChain R r d δ` (and hence `R r δ d` whenever `d` is a limit ordinal).

2. **Automatic Specializations (no `CofChain` hypothesis)**:
   - `r = 0, m ≥ 3` (`limit_source_reflection_rowOne`): `R m a₀ a₁ ∧ R 1 a₁ a₂` yields `R 2 p₀ a₀`
     and cofinal `R m p₀ δ` below every `R 2 a₀ d`.
   - `r = 1, m ≥ 4` (`limit_source_reflection_rowTwo`): `R m a₀ a₁ ∧ R 2 a₁ a₂` yields `R 3 p₀ a₀`
     and cofinal `R m p₀ δ ∧ R 1 δ d` below every `R 3 a₀ d`.
   - `r = 2, m ≥ 5` (`limit_source_reflection_rowThree_tower`): `R m a₀ a₁ ∧ R 3 a₁ a₂ ∧ R 1 a₂ a₃`
     yields `R 4 p₀ a₀` and cofinal `R m p₀ δ ∧ R 2 δ d` below every `R 4 a₀ d`.

3. **Exact Semantic Equality `e(Q_m) = e(B_m)` for all `m ≥ 4`**:
   - `hasCoverTop_Q_iff_B`: in every presentation `presents A b R` (`m ≥ 4`, `A 1, …, A m`),
     `HasCoverTop R m (patternQ m) γ ↔ HasCoverTop R m (patternB m) γ`.
   - `canonicalValue_Q_eq_B`: for all `m ≥ 4`,
     `canonicalValue m (patternQ m) = canonicalValue m (patternB m)`.

4. **Syntactic Undecidability of `(Q₄, B₄)` under `(D, W, R, T⁺)` (Refutation of `C₄`)**:
   - `Q4_covers_B4`: `Q₄` covers `B₄` (via `{1, 2, 4}`).
   - `Q4_not_strict_B4`: no finite sequence of `R, T⁺` steps from `Q₄` covers `B₄` strictly
     below the top.
   - `B4_not_covers_Q4`: no finite sequence of `R, T⁺` steps from `B₄` covers `Q₄`.
-/

namespace LogicUnity.CrossRepo.GeminiPatOrdHigherLSR

open Classical OriginalProblems.Patterns Ordinal Proofs.N27
open Proofs.N61 hiding push
open LogicUnity.CrossRepo.RnFirstPairWitness (push)
open LogicUnity.CrossRepo.RnGeneralCoreHierarchy
  (coreBoundN canonicalValue_lt_coreBoundN all_row_coreAgreement_N)
open LogicUnity.CrossRepo.GeminiPatOrdLimitThreeAdditive (row_left_of_both)

private abbrev O := Ordinal.{0}
private abbrev PatMatrix := OriginalProblems.Patterns.Matrix

/-! ### 1. Limit Closure for `m ≤ r + 2` and Hereditary Cofinal Chains `CofChain` -/

private lemma exists_bound_lt {k : ℕ} {β : O} (hβ : 0 < β) (w : Fin k → O) (hw : ∀ j, w j < β) :
    ∃ M < β, ∀ j, w j ≤ M := by
  induction k with
  | zero => exact ⟨0, hβ, fun j => j.elim0⟩
  | succ k ih =>
    obtain ⟨M, hMβ, hM⟩ := ih (fun j => w j.castSucc) (fun j => hw j.castSucc)
    refine ⟨max M (w (Fin.last k)), max_lt hMβ (hw (Fin.last k)), fun j => ?_⟩
    refine Fin.lastCases (le_max_right _ _) (fun i => (hM i).trans (le_max_left _ _)) j

private lemma sigma_equiv_of_row_or_zero {R : Rows} {A : ℕ → Prop} {b : Bool}
    (hR : presents A b R) {r : ℕ} (hAr : 1 ≤ r → A r) {δ β : O}
    (hRδβ : R r δ β) {bs : List ℕ} (hlen : bs.length ≤ r) {n : ℕ}
    {p : PatMatrix} (hs : p.inScope (bs.sum + n)) {v : ℕ → O} (hv : ∀ i < n, v i < δ) :
    sigma R A b δ p bs v ↔ sigma R A b β p bs v := by
  rcases Nat.eq_or_lt_of_le (Nat.zero_le r) with rfl | hrpos
  · cases bs with
    | nil => rfl
    | cons _ _ => simp at hlen
  · exact ((hR.2 r hrpos (hAr hrpos) δ β).1 hRδβ).2 bs hlen n p hs v hv

/-- Limit closure of `R 1` in any presentation `presents A b R`. -/
private lemma rowOne_closed_right_of_cofinal {R : Rows} {A : ℕ → Prop} {b : Bool}
    (hR : presents A b R) (hA1 : A 1) {a β : O} (hab : a < β)
    (hcof : ∀ q < β, ∃ δ, q < δ ∧ δ < β ∧ R 1 a δ) :
    R 1 a β := by
  have hβ0 : 0 < β := (zero_le : (0 : O) ≤ a).trans_lt hab
  refine (hR.2 1 (by decide) hA1 a β).mpr ⟨hab.le, fun blocks hlen n p hs v hv => ?_⟩
  rcases blocks with _ | ⟨k₁, bs⟩
  · simp [sigma]
  · have hbs : bs = [] := by
      cases bs with
      | nil => rfl
      | cons _ _ => simp at hlen
    subst hbs
    constructor
    · rintro ⟨w, hw, hnot⟩
      exact ⟨w, fun j => (hw j).trans hab, hnot⟩
    · rintro ⟨w, hw, hnot⟩
      obtain ⟨M, hMβ, hM⟩ := exists_bound_lt hβ0 w hw
      obtain ⟨δ, hMδ, _, hRaδ⟩ := hcof (max a M) (max_lt hab hMβ)
      have hwδ : ∀ j, w j < δ := fun j => (hM j).trans_lt ((le_max_right a M).trans_lt hMδ)
      exact (((hR.2 1 (by decide) hA1 a δ).1 hRaδ).2 [k₁] (by simp) n p hs v hv).2 ⟨w, hwδ, hnot⟩

/-- Limit closure of `R m` for `2 ≤ m` and `m ≤ r + 2` along cofinal `R m a δ ∧ R r δ β`. -/
private lemma rowM_closed_right_of_cofinal_sub {R : Rows} {A : ℕ → Prop} {b : Bool}
    (hR : presents A b R) {m r : ℕ} (hm : 2 ≤ m) (hmr : m ≤ r + 2)
    (hAm : A m) (hAr : 1 ≤ r → A r) {a β : O} (hab : a < β)
    (hcof : ∀ q < β, ∃ δ, q < δ ∧ δ < β ∧ R m a δ ∧ R r δ β) :
    R m a β := by
  have hβ0 : 0 < β := (zero_le : (0 : O) ≤ a).trans_lt hab
  have hm1 : 1 ≤ m := by omega
  refine (hR.2 m hm1 hAm a β).mpr ⟨hab.le, fun blocks hlen n p hs v hv => ?_⟩
  rcases blocks with _ | ⟨k₁, _ | ⟨k₂, rest⟩⟩
  · simp [sigma]
  · constructor
    · rintro ⟨w, hw, hnot⟩
      exact ⟨w, fun j => (hw j).trans hab, hnot⟩
    · rintro ⟨w, hw, hnot⟩
      obtain ⟨M, hMβ, hM⟩ := exists_bound_lt hβ0 w hw
      obtain ⟨δ, hMδ, _, hRaδ, _⟩ := hcof (max a M) (max_lt hab hMβ)
      have hwδ : ∀ j, w j < δ := fun j => (hM j).trans_lt ((le_max_right a M).trans_lt hMδ)
      exact (((hR.2 m hm1 hAm a δ).1 hRaδ).2 [k₁] (by simp; omega) n p hs v hv).2 ⟨w, hwδ, hnot⟩
  · have hrest_len : rest.length ≤ r := by
      simp only [List.length_cons] at hlen; omega
    have hs1 : p.inScope ((k₂ :: rest).sum + (k₁ + n)) := by
      have : (k₂ :: rest).sum + (k₁ + n) = (k₁ :: k₂ :: rest).sum + n := by simp; omega
      rwa [this]
    have hs2 : p.inScope (rest.sum + (k₂ + (k₁ + n))) := by
      have : rest.sum + (k₂ + (k₁ + n)) = (k₁ :: k₂ :: rest).sum + n := by simp; omega
      rwa [this]
    constructor
    · rintro ⟨w₁, hw₁, hnot⟩
      refine ⟨w₁, fun j => (hw₁ j).trans hab, fun hβ1 => ?_⟩
      rcases hβ1 with ⟨w₂, hw₂, hnot₂⟩
      obtain ⟨M, hMβ, hM⟩ := exists_bound_lt hβ0 w₂ hw₂
      obtain ⟨δ, hMδ, _, hRaδ, hRδβ⟩ := hcof (max a M) (max_lt hab hMβ)
      have haδ : a < δ := (le_max_left a M).trans_lt hMδ
      have hw₂δ : ∀ j, w₂ j < δ := fun j => (hM j).trans_lt ((le_max_right a M).trans_lt hMδ)
      have hpw₁a : ∀ i < k₁ + n, push k₁ w₁ v i < a := fun i hi => by
        unfold push; split
        · exact hw₁ _
        · exact hv _ (by omega)
      have hpw₂δ : ∀ i < k₂ + (k₁ + n), push k₂ w₂ (push k₁ w₁ v) i < δ := fun i hi => by
        unfold push; split
        · exact hw₂δ _
        · exact (hpw₁a _ (by omega)).trans haδ
      have hnot₂δ : ¬ sigma R A b δ p rest (push k₂ w₂ (push k₁ w₁ v)) := fun h =>
        hnot₂ ((sigma_equiv_of_row_or_zero hR hAr hRδβ hrest_len hs2 hpw₂δ).1 h)
      have hlen1 : (k₂ :: rest).length ≤ m := by simp at hlen ⊢; omega
      exact hnot ((((hR.2 m hm1 hAm a δ).1 hRaδ).2 (k₂ :: rest) hlen1 (k₁ + n) p hs1
        (push k₁ w₁ v) hpw₁a).2 ⟨w₂, hw₂δ, hnot₂δ⟩)
    · rintro ⟨w₁, hw₁, hnot⟩
      obtain ⟨M, hMβ, hM⟩ := exists_bound_lt hβ0 w₁ hw₁
      obtain ⟨δ, hMδ, hδβ, hRaδ, hRδβ⟩ := hcof (max a M) (max_lt hab hMβ)
      have haδ : a < δ := (le_max_left a M).trans_lt hMδ
      have hw₁δ : ∀ j, w₁ j < δ := fun j => (hM j).trans_lt ((le_max_right a M).trans_lt hMδ)
      have hpw₁δ : ∀ i < k₁ + n, push k₁ w₁ v i < δ := fun i hi => by
        unfold push; split
        · exact hw₁δ _
        · exact (hv _ (by omega)).trans haδ
      have hδ : sigma R A b δ p (k₁ :: k₂ :: rest) v := by
        refine ⟨w₁, hw₁δ, fun hδ1 => hnot ?_⟩
        rcases hδ1 with ⟨w₂, hw₂, hnot₂⟩
        have hpw₂δ : ∀ i < k₂ + (k₁ + n), push k₂ w₂ (push k₁ w₁ v) i < δ := fun i hi => by
          unfold push; split
          · exact hw₂ _
          · exact hpw₁δ _ (by omega)
        have hnot₂β : ¬ sigma R A b β p rest (push k₂ w₂ (push k₁ w₁ v)) := fun h =>
          hnot₂ ((sigma_equiv_of_row_or_zero hR hAr hRδβ hrest_len hs2 hpw₂δ).2 h)
        exact ⟨w₂, fun j => (hw₂ j).trans hδβ, hnot₂β⟩
      exact (((hR.2 m hm1 hAm a δ).1 hRaδ).2 (k₁ :: k₂ :: rest) hlen n p hs v hv).2 hδ

/-- Hereditary cofinal chain of depth `r` inside `L` starting at `δ`:
- `r = 0`: `True`,
- `r = 1`: `∀ δ' < L, δ < δ' → R 1 δ δ'`,
- `r + 2`: `∀ q' < L, ∃ δ' < L, q' < δ' ∧ R (r + 2) δ δ' ∧ CofChain R r L δ'`. -/
def CofChain (R : Rows) : ℕ → O → O → Prop
  | 0, _, _ => True
  | 1, L, δ => ∀ δ' < L, δ < δ' → R 1 δ δ'
  | r + 2, L, δ => ∀ q' < L, ∃ δ' < L, q' < δ' ∧ R (r + 2) δ δ' ∧ CofChain R r L δ'

/-- In any limit ordinal `L` (`∀ q < L, ∃ y < L, q < y`), `CofChain R r L δ` implies `R r δ L`. -/
theorem cofChain_implies_row {R : Rows} {A : ℕ → Prop} {b : Bool}
    (hR : presents A b R) {L : O} (hLlim : ∀ q < L, ∃ y < L, q < y) :
    ∀ (r : ℕ) (_ : ∀ j, 1 ≤ j → j ≤ r → A j) {δ : O}, δ < L → CofChain R r L δ → R r δ L
  | 0, _, _, hδL, _ => (hR.1 _ _).2 hδL.le
  | 1, hA, δ, hδL, hc => by
    refine rowOne_closed_right_of_cofinal hR (hA 1 le_rfl le_rfl) hδL fun q hq => ?_
    obtain ⟨y, hyL, hqy⟩ := hLlim (max q δ) (max_lt hq hδL)
    exact ⟨y, (le_max_left q δ).trans_lt hqy, hyL, hc y hyL ((le_max_right q δ).trans_lt hqy)⟩
  | r + 2, hA, δ, hδL, hc => by
    have hAr : ∀ j, 1 ≤ j → j ≤ r → A j := fun j hj1 hjr => hA j hj1 (by omega)
    refine rowM_closed_right_of_cofinal_sub hR (m := r + 2) (r := r) (by omega) le_rfl
      (hA (r + 2) (by omega) le_rfl) (fun hr => hA r hr (by omega)) hδL fun q hq => ?_
    obtain ⟨δ', hδ'L, hqδ', hRδδ', hcr⟩ := hc q hq
    exact ⟨δ', hqδ', hδ'L, hRδδ', cofChain_implies_row hR hLlim r hAr hδ'L hcr⟩

private lemma sigma_one_iff {R : Rows} {A : ℕ → Prop} {b : Bool} {L : O}
    (p : PatMatrix) (bs : List ℕ) (v : ℕ → O) :
    sigma R A b L p (1 :: bs) v ↔
      ∃ x < L, ¬ sigma R A b L p bs (push 1 (fun _ : Fin 1 => x) v) := by
  simp only [sigma]
  constructor
  · rintro ⟨a, ha, h⟩
    refine ⟨a 0, ha 0, ?_⟩
    have ha' : (fun _ : Fin 1 => a 0) = a := funext fun i => by fin_cases i; rfl
    rwa [ha']
  · rintro ⟨x, hx, h⟩
    exact ⟨fun _ => x, fun _ => hx, h⟩

private def conjWithParity (r : ℕ) (C q : PatMatrix) : PatMatrix :=
  if r % 2 = 0 then .neg (.conj C (.neg q)) else .conj C q

private lemma conjWithParity_inScope {r n : ℕ} {C q : PatMatrix}
    (hC : C.inScope n) (hq : q.inScope n) : (conjWithParity r C q).inScope n := by
  unfold conjWithParity
  split <;> simp [OriginalProblems.Patterns.Matrix.inScope, hC, hq]

private def cofMat : ℕ → PatMatrix
  | 0 => .neg (.eqn 0 0)
  | 1 => .neg (.conj (.neg (.le 0 1)) (.neg (.row 1 1 0)))
  | r + 2 =>
    conjWithParity r (.conj (.neg (.le r (r + 1))) (.row (r + 2) (r + 2) r)) (cofMat r)

private lemma cofMat_inScope : ∀ (r n : ℕ), r + 1 ≤ n → (cofMat r).inScope n
  | 0, n, hn => by simp only [cofMat, OriginalProblems.Patterns.Matrix.inScope]; omega
  | 1, n, hn => by simp only [cofMat, OriginalProblems.Patterns.Matrix.inScope]; omega
  | r + 2, n, hn => by
    unfold cofMat
    apply conjWithParity_inScope
    · simp only [OriginalProblems.Patterns.Matrix.inScope]; omega
    · exact cofMat_inScope r n (by omega)

private lemma eval_shift_const {R : Rows} {A : ℕ → Prop} {b : Bool} {L : O} (hL : 0 < L)
    (P : Prop) (p q : PatMatrix) :
    ∀ (r : ℕ) (v : ℕ → O),
      (∀ w : ℕ → O, (∀ i, r ≤ i → w i = v (i - r)) →
        (r % 2 = 0 → (¬ p.eval R A b w ↔ P ∧ ¬ q.eval R A b w)) ∧
        (r % 2 = 1 → (p.eval R A b w ↔ P ∧ q.eval R A b w))) →
      (¬ sigma R A b L p (List.replicate r 1) v ↔
        P ∧ ¬ sigma R A b L q (List.replicate r 1) v)
  | 0, v, h => by
    simp only [List.replicate_zero, sigma]
    exact (h v (fun i _ => by simp)).1 rfl
  | 1, v, h => by
    simp only [List.replicate_succ, List.replicate_zero]
    rw [sigma_one_iff, sigma_one_iff]
    simp only [sigma, not_exists, not_and, not_not]
    have step : ∀ x < L, p.eval R A b (push 1 (fun _ : Fin 1 => x) v) ↔
        P ∧ q.eval R A b (push 1 (fun _ : Fin 1 => x) v) := fun x _ =>
      (h (push 1 (fun _ : Fin 1 => x) v) fun i hi => by
        unfold push
        have : ¬ i < 1 := by omega
        simp [this]).2 rfl
    constructor
    · intro hp
      exact ⟨((step 0 hL).1 (hp 0 hL)).1, fun x hx => ((step x hx).1 (hp x hx)).2⟩
    · rintro ⟨hP, hq⟩ x hx
      exact (step x hx).2 ⟨hP, hq x hx⟩
  | r + 2, v, h => by
    have hrep : List.replicate (r + 2) 1 = 1 :: 1 :: List.replicate r 1 := rfl
    rw [hrep, sigma_one_iff, sigma_one_iff]
    simp only [not_exists, not_and, not_not]
    have inner : ∀ x < L,
        sigma R A b L p (1 :: List.replicate r 1) (push 1 (fun _ : Fin 1 => x) v) ↔
        P ∧ sigma R A b L q (1 :: List.replicate r 1) (push 1 (fun _ : Fin 1 => x) v) := by
      intro x _
      rw [sigma_one_iff, sigma_one_iff]
      have inner2 : ∀ y < L,
          ¬ sigma R A b L p (List.replicate r 1)
              (push 1 (fun _ : Fin 1 => y) (push 1 (fun _ : Fin 1 => x) v)) ↔
          P ∧ ¬ sigma R A b L q (List.replicate r 1)
              (push 1 (fun _ : Fin 1 => y) (push 1 (fun _ : Fin 1 => x) v)) := by
        intro y _
        refine eval_shift_const (R := R) (A := A) (b := b) hL P p q r
          (push 1 (fun _ : Fin 1 => y) (push 1 (fun _ : Fin 1 => x) v)) ?_
        intro w hw
        have hw' : ∀ i, r + 2 ≤ i → w i = v (i - (r + 2)) := fun i hi => by
          rw [hw i (by omega)]
          unfold push
          have h1 : ¬ (i - r < 1) := by omega
          have h2 : ¬ (i - r - 1 < 1) := by omega
          simp only [h1, h2, ↓reduceDIte]
          rfl
        have hmod : (r + 2) % 2 = r % 2 := by omega
        simpa [hmod] using h w hw'
      constructor
      · rintro ⟨y, hy, hpy⟩
        obtain ⟨hP, hqy⟩ := (inner2 y hy).1 hpy
        exact ⟨hP, y, hy, hqy⟩
      · rintro ⟨hP, y, hy, hqy⟩
        exact ⟨y, hy, (inner2 y hy).2 ⟨hP, hqy⟩⟩
    constructor
    · intro hp
      exact ⟨((inner 0 hL).1 (hp 0 hL)).1, fun x hx => ((inner x hx).1 (hp x hx)).2⟩
    · rintro ⟨hP, hq⟩ x hx
      exact (inner x hx).2 ⟨hP, hq x hx⟩

private lemma sigma_cofMat_iff {R : Rows} {A : ℕ → Prop} {b : Bool} {L : O} (hL : 0 < L) :
    ∀ (r : ℕ) (_ : ∀ j, 1 ≤ j → j ≤ r → A j) (v : ℕ → O),
      ¬ sigma R A b L (cofMat r) (List.replicate r 1) v ↔ CofChain R r L (v 0)
  | 0, _, v => by
    simp [cofMat, sigma, OriginalProblems.Patterns.Matrix.eval, CofChain]
  | 1, hA, v => by
    simp only [List.replicate_succ, List.replicate_zero]
    rw [sigma_one_iff]
    simp only [sigma, cofMat, OriginalProblems.Patterns.Matrix.eval, not_exists, not_and, not_not,
      CofChain]
    have hA1 : A 1 := hA 1 le_rfl le_rfl
    constructor
    · intro h δ' hδ' hlt
      specialize h δ' hδ'
      simp [push, hA1] at h
      exact h hlt
    · intro h δ' hδ'
      simp [push, hA1]
      exact h δ' hδ'
  | r + 2, hA, v => by
    have hrep : List.replicate (r + 2) 1 = 1 :: 1 :: List.replicate r 1 := rfl
    rw [hrep, sigma_one_iff]
    simp only [not_exists, not_and, not_not, CofChain]
    have hAr : ∀ j, 1 ≤ j → j ≤ r → A j := fun j hj1 hjr => hA j hj1 (by omega)
    have hAr2 : A (r + 2) := hA (r + 2) (by omega) le_rfl
    constructor
    · intro h q' hq'
      specialize h q' hq'
      rw [sigma_one_iff] at h
      obtain ⟨δ', hδ', hinner⟩ := h
      have hconj := eval_shift_const (R := R) (A := A) (b := b) hL (q' < δ' ∧ R (r + 2) (v 0) δ')
        (cofMat (r + 2)) (cofMat r) r
        (push 1 (fun _ : Fin 1 => δ') (push 1 (fun _ : Fin 1 => q') v)) (fun w hw => by
          have hw0 : w r = δ' := by
            rw [hw r le_rfl]; simp [push]
          have hw1 : w (r + 1) = q' := by
            rw [hw (r + 1) (by omega)]
            simp [push]
          have hw2 : w (r + 2) = v 0 := by
            rw [hw (r + 2) (by omega)]
            simp [push]
          constructor
          · intro hmod
            simp [cofMat, conjWithParity, hmod, OriginalProblems.Patterns.Matrix.eval,
              hw0, hw1, hw2, hAr2, not_le, and_assoc]
          · intro hmod
            have hne : r % 2 ≠ 0 := by omega
            simp [cofMat, conjWithParity, hne, OriginalProblems.Patterns.Matrix.eval,
              hw0, hw1, hw2, hAr2, not_le, and_assoc])
      obtain ⟨⟨hq'δ', hR0δ'⟩, hrest⟩ := hconj.1 hinner
      have hcr : CofChain R r L δ' := by
        have := (sigma_cofMat_iff hL r hAr
          (push 1 (fun _ : Fin 1 => δ') (push 1 (fun _ : Fin 1 => q') v))).1 hrest
        simpa [push] using this
      exact ⟨δ', hδ', hq'δ', hR0δ', hcr⟩
    · intro h q' hq'
      rw [sigma_one_iff]
      obtain ⟨δ', hδ', hq'δ', hR0δ', hcr⟩ := h q' hq'
      refine ⟨δ', hδ', ?_⟩
      have hconj := eval_shift_const (R := R) (A := A) (b := b) hL (q' < δ' ∧ R (r + 2) (v 0) δ')
        (cofMat (r + 2)) (cofMat r) r
        (push 1 (fun _ : Fin 1 => δ') (push 1 (fun _ : Fin 1 => q') v)) (fun w hw => by
          have hw0 : w r = δ' := by
            rw [hw r le_rfl]; simp [push]
          have hw1 : w (r + 1) = q' := by
            rw [hw (r + 1) (by omega)]
            simp [push]
          have hw2 : w (r + 2) = v 0 := by
            rw [hw (r + 2) (by omega)]
            simp [push]
          constructor
          · intro hmod
            simp [cofMat, conjWithParity, hmod, OriginalProblems.Patterns.Matrix.eval,
              hw0, hw1, hw2, hAr2, not_le, and_assoc]
          · intro hmod
            have hne : r % 2 ≠ 0 := by omega
            simp [cofMat, conjWithParity, hne, OriginalProblems.Patterns.Matrix.eval,
              hw0, hw1, hw2, hAr2, not_le, and_assoc])
      refine hconj.2 ⟨⟨hq'δ', hR0δ'⟩, ?_⟩
      exact (sigma_cofMat_iff hL r hAr
        (push 1 (fun _ : Fin 1 => δ') (push 1 (fun _ : Fin 1 => q') v))).2 (by simpa [push] using hcr)

/-! ### 2. All-Order Limit-Source Reflection Hierarchy (`m ≥ r + 3`) -/

/-- `Σ_{r+1}`-matrix for `∃ δ < L, q < δ ∧ R m x δ ∧ CofChain R r L δ`
(with `v 0 = q`, `v 1 = x` before pushing `δ`). -/
private def step1Mat (m r : ℕ) : PatMatrix :=
  conjWithParity r (.conj (.neg (.le r (r + 1))) (.row m (r + 2) r)) (cofMat r)

private lemma step1Mat_inScope (m r : ℕ) : (step1Mat m r).inScope (r + 3) := by
  unfold step1Mat
  apply conjWithParity_inScope
  · simp only [OriginalProblems.Patterns.Matrix.inScope]; omega
  · exact cofMat_inScope r (r + 3) (by omega)

/-- `Σ_{r+3}`-matrix for `∃ x < L, bnd < x ∧ ∀ q < L, ∃ δ < L, q < δ ∧ R m x δ ∧ CofChain R r L δ`
(with `v 0 = bnd` before pushing `x, q, δ`). -/
private def step2Mat (m r : ℕ) : PatMatrix :=
  conjWithParity r
    (.conj (.neg (.le (r + 2) (r + 3))) (.conj (.neg (.le r (r + 1))) (.row m (r + 2) r)))
    (cofMat r)

private lemma step2Mat_inScope (m r : ℕ) : (step2Mat m r).inScope (r + 4) := by
  unfold step2Mat
  apply conjWithParity_inScope
  · simp only [OriginalProblems.Patterns.Matrix.inScope]; omega
  · exact cofMat_inScope r (r + 4) (by omega)

private lemma sigma_step1Mat_iff {R : Rows} {A : ℕ → Prop} {b : Bool} {L : O} (hL : 0 < L)
    {m r : ℕ} (hAm : A m) (hAr : ∀ j, 1 ≤ j → j ≤ r → A j) (q x : O) :
    sigma R A b L (step1Mat m r) (List.replicate (r + 1) 1) (fun i => if i = 0 then q else x) ↔
      ∃ δ < L, q < δ ∧ R m x δ ∧ CofChain R r L δ := by
  have hrep : List.replicate (r + 1) 1 = 1 :: List.replicate r 1 := rfl
  rw [hrep, sigma_one_iff]
  constructor
  · rintro ⟨δ, hδ, hinner⟩
    have hconj := eval_shift_const (R := R) (A := A) (b := b) hL (q < δ ∧ R m x δ) (step1Mat m r) (cofMat r) r
      (push 1 (fun _ : Fin 1 => δ) (fun i => if i = 0 then q else x)) (fun w hw => by
        have hw0 : w r = δ := by rw [hw r le_rfl]; simp [push]
        have hw1 : w (r + 1) = q := by rw [hw (r + 1) (by omega)]; simp [push]
        have hw2 : w (r + 2) = x := by rw [hw (r + 2) (by omega)]; simp [push]
        constructor
        · intro hmod
          simp [step1Mat, conjWithParity, hmod, OriginalProblems.Patterns.Matrix.eval,
            hw0, hw1, hw2, hAm, not_le, and_assoc]
        · intro hmod
          have hne : r % 2 ≠ 0 := by omega
          simp [step1Mat, conjWithParity, hne, OriginalProblems.Patterns.Matrix.eval,
            hw0, hw1, hw2, hAm, not_le, and_assoc])
    obtain ⟨⟨hqδ, hRxδ⟩, hrest⟩ := hconj.1 hinner
    have hcr : CofChain R r L δ := by
      have := (sigma_cofMat_iff hL r hAr
        (push 1 (fun _ : Fin 1 => δ) (fun i => if i = 0 then q else x))).1 hrest
      simpa [push] using this
    exact ⟨δ, hδ, hqδ, hRxδ, hcr⟩
  · rintro ⟨δ, hδ, hqδ, hRxδ, hcr⟩
    refine ⟨δ, hδ, ?_⟩
    have hconj := eval_shift_const (R := R) (A := A) (b := b) hL (q < δ ∧ R m x δ) (step1Mat m r) (cofMat r) r
      (push 1 (fun _ : Fin 1 => δ) (fun i => if i = 0 then q else x)) (fun w hw => by
        have hw0 : w r = δ := by rw [hw r le_rfl]; simp [push]
        have hw1 : w (r + 1) = q := by rw [hw (r + 1) (by omega)]; simp [push]
        have hw2 : w (r + 2) = x := by rw [hw (r + 2) (by omega)]; simp [push]
        constructor
        · intro hmod
          simp [step1Mat, conjWithParity, hmod, OriginalProblems.Patterns.Matrix.eval,
            hw0, hw1, hw2, hAm, not_le, and_assoc]
        · intro hmod
          have hne : r % 2 ≠ 0 := by omega
          simp [step1Mat, conjWithParity, hne, OriginalProblems.Patterns.Matrix.eval,
            hw0, hw1, hw2, hAm, not_le, and_assoc])
    refine hconj.2 ⟨⟨hqδ, hRxδ⟩, ?_⟩
    exact (sigma_cofMat_iff hL r hAr
      (push 1 (fun _ : Fin 1 => δ) (fun i => if i = 0 then q else x))).2 (by simpa [push] using hcr)

private lemma not_sigma_step1Mat_pi_iff {R : Rows} {A : ℕ → Prop} {b : Bool} {L : O} (hL : 0 < L)
    {m r : ℕ} (hAm : A m) (hAr : ∀ j, 1 ≤ j → j ≤ r → A j) (x : O) :
    ¬ sigma R A b L (step1Mat m r) (List.replicate (r + 2) 1) (fun _ => x) ↔
      ∀ q < L, ∃ δ < L, q < δ ∧ R m x δ ∧ CofChain R r L δ := by
  have hrep : List.replicate (r + 2) 1 = 1 :: List.replicate (r + 1) 1 := rfl
  rw [hrep, sigma_one_iff]
  simp only [not_exists, not_and, not_not]
  constructor
  · intro h q hq
    have hfun : push 1 (fun _ : Fin 1 => q) (fun _ => x) = (fun i => if i = 0 then q else x) := by
      funext i; unfold push; split_ifs with h1 h2
      · rfl
      · omega
      · omega
      · rfl
    specialize h q hq
    rw [hfun] at h
    exact (sigma_step1Mat_iff hL hAm hAr q x).1 h
  · intro h q hq
    have hfun : push 1 (fun _ : Fin 1 => q) (fun _ => x) = (fun i => if i = 0 then q else x) := by
      funext i; unfold push; split_ifs with h1 h2
      · rfl
      · omega
      · omega
      · rfl
    rw [hfun]
    exact (sigma_step1Mat_iff hL hAm hAr q x).2 (h q hq)

private lemma sigma_step2Mat_iff {R : Rows} {A : ℕ → Prop} {b : Bool} {L : O} (hL : 0 < L)
    {m r : ℕ} (hAm : A m) (hAr : ∀ j, 1 ≤ j → j ≤ r → A j) (bnd : O) :
    sigma R A b L (step2Mat m r) (List.replicate (r + 3) 1) (fun _ => bnd) ↔
      ∃ x < L, bnd < x ∧ ∀ q < L, ∃ δ < L, q < δ ∧ R m x δ ∧ CofChain R r L δ := by
  have hrep : List.replicate (r + 3) 1 = 1 :: 1 :: 1 :: List.replicate r 1 := rfl
  rw [hrep, sigma_one_iff]
  have hinner : ∀ x < L,
      (¬ sigma R A b L (step2Mat m r) (1 :: 1 :: List.replicate r 1)
          (push 1 (fun _ : Fin 1 => x) (fun _ => bnd))) ↔
      (bnd < x ∧ ∀ q < L, ∃ δ < L, q < δ ∧ R m x δ ∧ CofChain R r L δ) := by
    intro x _
    rw [sigma_one_iff]
    simp only [not_exists, not_and, not_not]
    have hqstep : ∀ q < L,
        sigma R A b L (step2Mat m r) (1 :: List.replicate r 1)
          (push 1 (fun _ : Fin 1 => q) (push 1 (fun _ : Fin 1 => x) (fun _ => bnd))) ↔
        (bnd < x ∧ ∃ δ < L, q < δ ∧ R m x δ ∧ CofChain R r L δ) := by
      intro q _
      rw [sigma_one_iff]
      have hδstep : ∀ δ < L,
          ¬ sigma R A b L (step2Mat m r) (List.replicate r 1)
              (push 1 (fun _ : Fin 1 => δ)
                (push 1 (fun _ : Fin 1 => q) (push 1 (fun _ : Fin 1 => x) (fun _ => bnd)))) ↔
          (bnd < x ∧ q < δ ∧ R m x δ) ∧ CofChain R r L δ := by
        intro δ _
        have hconj := eval_shift_const (R := R) (A := A) (b := b) hL (bnd < x ∧ q < δ ∧ R m x δ)
          (step2Mat m r) (cofMat r) r
          (push 1 (fun _ : Fin 1 => δ)
            (push 1 (fun _ : Fin 1 => q) (push 1 (fun _ : Fin 1 => x) (fun _ => bnd))))
          (fun w hw => by
            have hw0 : w r = δ := by rw [hw r le_rfl]; simp [push]
            have hw1 : w (r + 1) = q := by rw [hw (r + 1) (by omega)]; simp [push]
            have hw2 : w (r + 2) = x := by rw [hw (r + 2) (by omega)]; simp [push]
            have hw3 : w (r + 3) = bnd := by rw [hw (r + 3) (by omega)]; simp [push]
            constructor
            · intro hmod
              simp [step2Mat, conjWithParity, hmod, OriginalProblems.Patterns.Matrix.eval,
                hw0, hw1, hw2, hw3, hAm, not_le, and_assoc]
            · intro hmod
              have hne : r % 2 ≠ 0 := by omega
              simp [step2Mat, conjWithParity, hne, OriginalProblems.Patterns.Matrix.eval,
                hw0, hw1, hw2, hw3, hAm, not_le, and_assoc])
        rw [hconj, sigma_cofMat_iff hL r hAr]
        simp [push]
      constructor
      · rintro ⟨δ, hδ, h⟩
        obtain ⟨⟨hbx, hqδ, hRxδ⟩, hcr⟩ := (hδstep δ hδ).1 h
        exact ⟨hbx, δ, hδ, hqδ, hRxδ, hcr⟩
      · rintro ⟨hbx, δ, hδ, hqδ, hRxδ, hcr⟩
        exact ⟨δ, hδ, (hδstep δ hδ).2 ⟨⟨hbx, hqδ, hRxδ⟩, hcr⟩⟩
    constructor
    · intro h
      refine ⟨((hqstep 0 hL).1 (h 0 hL)).1, fun q hq => ((hqstep q hq).1 (h q hq)).2⟩
    · rintro ⟨hbx, hqall⟩ q hq
      exact (hqstep q hq).2 ⟨hbx, hqall q hq⟩
  constructor
  · rintro ⟨x, hx, h⟩; exact ⟨x, hx, (hinner x hx).1 h⟩
  · rintro ⟨x, hx, h⟩; exact ⟨x, hx, (hinner x hx).2 h⟩

/-- **Main Theorem 1 (All-Order Limit-Source Reflection Hierarchy, `m ≥ r + 3`).**
In any pure or additive presentation `presents A b R`, for all `r ≥ 0` and `m ≥ r + 3`
with `∀ j, 1 ≤ j → j ≤ m → A j`, if `bnd < a₀ < a₁ < a₂` with `R m a₀ a₁`,
`R (r + 1) a₁ a₂`, and `CofChain R r a₂ a₁`, then there exists `p₀` with `bnd < p₀ < a₀`
such that:
1. `a₀` is a limit of `δ < a₀` with `R m p₀ δ` and `CofChain R r a₀ δ`,
2. `R (r + 2) p₀ a₀`,
3. for every `d` with `R (r + 2) a₀ d`, `d` is a limit of `δ < d` with `R m p₀ δ` and
   `CofChain R r d δ` (and hence `R r δ d` whenever `d` is a limit ordinal). -/
theorem limit_source_reflection_general {R : Rows} {A : ℕ → Prop} {b : Bool}
    (hR : presents A b R) {r m : ℕ} (hm : r + 3 ≤ m)
    (hA : ∀ j, 1 ≤ j → j ≤ m → A j)
    {bnd a₀ a₁ a₂ : O} (hbnd : bnd < a₀) (h01 : a₀ < a₁) (h12 : a₁ < a₂)
    (hR01 : R m a₀ a₁) (hR12 : R (r + 1) a₁ a₂) (hcof12 : CofChain R r a₂ a₁) :
    ∃ p₀, bnd < p₀ ∧ p₀ < a₀ ∧
      (∀ q < a₀, ∃ δ < a₀, q < δ ∧ R m p₀ δ ∧ CofChain R r a₀ δ) ∧
      R (r + 2) p₀ a₀ ∧
      (∀ d, R (r + 2) a₀ d →
        ∀ q < d, ∃ δ < d, q < δ ∧ R m p₀ δ ∧ CofChain R r d δ) := by
  have ha₀pos : 0 < a₀ := (zero_le : (0 : O) ≤ bnd).trans_lt hbnd
  have ha₁pos : 0 < a₁ := ha₀pos.trans h01
  have ha₂pos : 0 < a₂ := ha₁pos.trans h12
  have hAm : A m := hA m (by omega) le_rfl
  have hAr : ∀ j, 1 ≤ j → j ≤ r → A j := fun j hj1 hjr => hA j hj1 (by omega)
  have hAr1 : A (r + 1) := hA (r + 1) (by omega) (by omega)
  have hAr2 : A (r + 2) := hA (r + 2) (by omega) (by omega)
  -- Step 1: Reflect `∃ δ < L, q < δ ∧ R m a₀ δ ∧ CofChain R r L δ` from `a₂` to `a₁` via `R (r+1) a₁ a₂`.
  have hA1_cof : ∀ q < a₁, ∃ δ < a₁, q < δ ∧ R m a₀ δ ∧ CofChain R r a₁ δ := by
    intro q hq
    have hsat2 : sigma R A b a₂ (step1Mat m r) (List.replicate (r + 1) 1)
        (fun i => if i = 0 then q else a₀) :=
      (sigma_step1Mat_iff ha₂pos hAm hAr q a₀).2 ⟨a₁, h12, hq, hR01, hcof12⟩
    have hs1 : (step1Mat m r).inScope ((List.replicate (r + 1) 1).sum + 2) := by
      have : (List.replicate (r + 1) 1).sum + 2 = r + 3 := by simp
      rw [this]; exact step1Mat_inScope m r
    have hsat1 : sigma R A b a₁ (step1Mat m r) (List.replicate (r + 1) 1)
        (fun i => if i = 0 then q else a₀) :=
      (((hR.2 (r + 1) (by omega) hAr1 a₁ a₂).1 hR12).2
        (List.replicate (r + 1) 1) (by simp) 2 (step1Mat m r) hs1
        (fun i => if i = 0 then q else a₀) (fun i _ => by split_ifs <;> assumption)).2 hsat2
    exact (sigma_step1Mat_iff ha₁pos hAm hAr q a₀).1 hsat1
  -- Step 2: Reflect `∃ x < L, bnd < x ∧ ∀ q < L, ∃ δ < L, q < δ ∧ R m x δ ∧ CofChain R r L δ`
  -- from `a₁` to `a₀` via `R m a₀ a₁` (`m ≥ r + 3`).
  have hsat_a₁ : sigma R A b a₁ (step2Mat m r) (List.replicate (r + 3) 1) (fun _ => bnd) :=
    (sigma_step2Mat_iff ha₁pos hAm hAr bnd).2 ⟨a₀, h01, hbnd, hA1_cof⟩
  have hs2 : (step2Mat m r).inScope ((List.replicate (r + 3) 1).sum + 1) := by
    have : (List.replicate (r + 3) 1).sum + 1 = r + 4 := by simp
    rw [this]; exact step2Mat_inScope m r
  have hsat_a₀ : sigma R A b a₀ (step2Mat m r) (List.replicate (r + 3) 1) (fun _ => bnd) :=
    (((hR.2 m (by omega) hAm a₀ a₁).1 hR01).2
      (List.replicate (r + 3) 1) (by simp; omega) 1 (step2Mat m r) hs2
      (fun _ => bnd) (fun _ _ => hbnd)).2 hsat_a₁
  obtain ⟨p₀, hp₀a₀, hbndp₀, hp₀cof⟩ := (sigma_step2Mat_iff ha₀pos hAm hAr bnd).1 hsat_a₀
  -- Step 3: `R (r + 2) p₀ a₀` by `cofChain_implies_row` + `rowM_closed_right_of_cofinal_sub`.
  have ha₀lim : ∀ q < a₀, ∃ y < a₀, q < y := fun q hq => by
    obtain ⟨δ, hδa₀, hqδ, _, _⟩ := hp₀cof q hq
    exact ⟨δ, hδa₀, hqδ⟩
  have hRp₀a₀ : R (r + 2) p₀ a₀ :=
    rowM_closed_right_of_cofinal_sub hR (m := r + 2) (r := r) (by omega) le_rfl
      hAr2 (fun hr => hA r hr (by omega)) hp₀a₀ fun q hq => by
        obtain ⟨δ, hδa₀, hqδ, hRmδ, hcδ⟩ := hp₀cof q hq
        have hRr2δ : R (r + 2) p₀ δ :=
          presented_row_down hR hAr2 hAm (by omega) hRmδ
        have hRrδ : R r δ a₀ := cofChain_implies_row hR ha₀lim r hAr hδa₀ hcδ
        exact ⟨δ, hqδ, hδa₀, hRr2δ, hRrδ⟩
  -- Step 4: Upward `Π_{r+2}` transfer to every `d` with `R (r + 2) a₀ d`.
  refine ⟨p₀, hbndp₀, hp₀a₀, hp₀cof, hRp₀a₀, fun d hRd => ?_⟩
  have ha₀d : a₀ ≤ d := ((hR.2 (r + 2) (by omega) hAr2 a₀ d).1 hRd).1
  have hdpos : 0 < d := ha₀pos.trans_le ha₀d
  have hpi_a₀ : ¬ sigma R A b a₀ (step1Mat m r) (List.replicate (r + 2) 1) (fun _ => p₀) :=
    (not_sigma_step1Mat_pi_iff ha₀pos hAm hAr p₀).2 hp₀cof
  have hs_pi : (step1Mat m r).inScope ((List.replicate (r + 2) 1).sum + 1) := by
    have : (List.replicate (r + 2) 1).sum + 1 = r + 3 := by simp
    rw [this]; exact step1Mat_inScope m r
  have hpi_d : ¬ sigma R A b d (step1Mat m r) (List.replicate (r + 2) 1) (fun _ => p₀) :=
    fun h => hpi_a₀ ((((hR.2 (r + 2) (by omega) hAr2 a₀ d).1 hRd).2
      (List.replicate (r + 2) 1) (by simp) 1 (step1Mat m r) hs_pi
      (fun _ => p₀) (fun _ _ => hp₀a₀)).2 h)
  exact (not_sigma_step1Mat_pi_iff hdpos hAm hAr p₀).1 hpi_d

/-- **Automatic Specialization `r = 0, m ≥ 3` (`limit_source_reflection_rowOne`)**:
No `CofChain` hypothesis is needed because `CofChain R 0 a₂ a₁ = True`. -/
theorem limit_source_reflection_rowOne {R : Rows} {A : ℕ → Prop} {b : Bool}
    (hR : presents A b R) {m : ℕ} (hm : 3 ≤ m)
    (hA : ∀ j, 1 ≤ j → j ≤ m → A j)
    {bnd a₀ a₁ a₂ : O} (hbnd : bnd < a₀) (h01 : a₀ < a₁) (h12 : a₁ < a₂)
    (hR01 : R m a₀ a₁) (hR12 : R 1 a₁ a₂) :
    ∃ p₀, bnd < p₀ ∧ p₀ < a₀ ∧ R 2 p₀ a₀ ∧
      (∀ d, R 2 a₀ d → ∀ q < d, ∃ δ < d, q < δ ∧ R m p₀ δ) := by
  obtain ⟨p₀, hbndp₀, hp₀a₀, _, hR2, hup⟩ :=
    limit_source_reflection_general hR (r := 0) (m := m) hm hA hbnd h01 h12 hR01 hR12 trivial
  refine ⟨p₀, hbndp₀, hp₀a₀, hR2, fun d hRd q hq => ?_⟩
  obtain ⟨δ, hδd, hqδ, hRmδ, _⟩ := hup d hRd q hq
  exact ⟨δ, hδd, hqδ, hRmδ⟩

/-- **Automatic Specialization `r = 1, m ≥ 4` (`limit_source_reflection_rowTwo`)**:
No `CofChain` hypothesis is needed because `R 2 a₁ a₂ → R 1 a₁ a₂ → CofChain R 1 a₂ a₁`
by `rowOne_between`. Yields `R 3 p₀ a₀` and cofinal `R m p₀ δ ∧ R 1 δ d` below every
`d` with `R 3 a₀ d`. -/
theorem limit_source_reflection_rowTwo {R : Rows} {A : ℕ → Prop} {b : Bool}
    (hR : presents A b R) {m : ℕ} (hm : 4 ≤ m)
    (hA : ∀ j, 1 ≤ j → j ≤ m → A j)
    {bnd a₀ a₁ a₂ : O} (hbnd : bnd < a₀) (h01 : a₀ < a₁) (h12 : a₁ < a₂)
    (hR01 : R m a₀ a₁) (hR12 : R 2 a₁ a₂) :
    ∃ p₀, bnd < p₀ ∧ p₀ < a₀ ∧ R 3 p₀ a₀ ∧
      (∀ d, R 3 a₀ d → ∀ q < d, ∃ δ < d, q < δ ∧ R m p₀ δ ∧ R 1 δ d) := by
  have hA1 : A 1 := hA 1 le_rfl (by omega)
  have hA2 : A 2 := hA 2 (by omega) (by omega)
  have hR1_12 : R 1 a₁ a₂ := presented_row_down hR hA1 hA2 (by decide) hR12
  have hcof1 : CofChain R 1 a₂ a₁ := fun δ' hδ' hlt =>
    rowOne_between hR hA1 hlt.le hδ'.le hR1_12
  obtain ⟨p₀, hbndp₀, hp₀a₀, _, hR3, hup⟩ :=
    limit_source_reflection_general hR (r := 1) (m := m) hm hA hbnd h01 h12 hR01 hR12 hcof1
  refine ⟨p₀, hbndp₀, hp₀a₀, hR3, fun d hRd q hq => ?_⟩
  have hdlim : ∀ q' < d, ∃ y < d, q' < y := fun q' hq' => by
    obtain ⟨δ', hδ'd, hq'δ', _, _⟩ := hup d hRd q' hq'
    exact ⟨δ', hδ'd, hq'δ'⟩
  obtain ⟨δ, hδd, hqδ, hRmδ, hc1⟩ := hup d hRd q hq
  exact ⟨δ, hδd, hqδ, hRmδ, cofChain_implies_row hR hdlim 1 (fun j hj1 hj2 => hA j hj1 (by omega)) hδd hc1⟩

/-- **Automatic Tower Specialization `r = 2, m ≥ 5` (`limit_source_reflection_rowThree_tower`)**:
If `bnd < a₀ < a₁ < a₂ < a₃` with `R m a₀ a₁`, `R 3 a₁ a₂`, and `R 1 a₂ a₃`, then `R 1 a₂ a₃`
reflects `∃ δ' < L, q' < δ' ∧ R 2 a₁ δ'` from `a₃` to `a₂`, supplying `CofChain R 2 a₂ a₁`
automatically and yielding `R 4 p₀ a₀` plus cofinal `R m p₀ δ ∧ R 2 δ d` below every `R 4 a₀ d`. -/
theorem limit_source_reflection_rowThree_tower {R : Rows} {A : ℕ → Prop} {b : Bool}
    (hR : presents A b R) {m : ℕ} (hm : 5 ≤ m)
    (hA : ∀ j, 1 ≤ j → j ≤ m → A j)
    {bnd a₀ a₁ a₂ a₃ : O} (hbnd : bnd < a₀) (h01 : a₀ < a₁) (h12 : a₁ < a₂) (h23 : a₂ < a₃)
    (hR01 : R m a₀ a₁) (hR12 : R 3 a₁ a₂) (hR23 : R 1 a₂ a₃) :
    ∃ p₀, bnd < p₀ ∧ p₀ < a₀ ∧ R 4 p₀ a₀ ∧
      (∀ d, R 4 a₀ d → ∀ q < d, ∃ δ < d, q < δ ∧ R m p₀ δ ∧ R 2 δ d) := by
  have ha₂pos : 0 < a₂ := ((zero_le : (0 : O) ≤ bnd).trans_lt hbnd).trans (h01.trans h12)
  have ha₃pos : 0 < a₃ := ha₂pos.trans h23
  have hA1 : A 1 := hA 1 le_rfl (by omega)
  have hA2 : A 2 := hA 2 (by omega) (by omega)
  have hA3 : A 3 := hA 3 (by omega) (by omega)
  have hR2_12 : R 2 a₁ a₂ := presented_row_down hR hA2 hA3 (by decide) hR12
  have hcof2 : CofChain R 2 a₂ a₁ := by
    intro q' hq'
    have hsat3 : sigma R A b a₃ (step1Mat 2 0) (List.replicate 1 1)
        (fun i => if i = 0 then q' else a₁) :=
      (sigma_step1Mat_iff (r := 0) ha₃pos hA2 (fun j h1 h0 => by omega) q' a₁).2
        ⟨a₂, h23, hq', hR2_12, trivial⟩
    have hs : (step1Mat 2 0).inScope ((List.replicate 1 1).sum + 2) := by
      have : (List.replicate 1 1).sum + 2 = 3 := by simp
      rw [this]; exact step1Mat_inScope 2 0
    have hsat2 : sigma R A b a₂ (step1Mat 2 0) (List.replicate 1 1)
        (fun i => if i = 0 then q' else a₁) :=
      (((hR.2 1 (by decide) hA1 a₂ a₃).1 hR23).2
        (List.replicate 1 1) (by simp) 2 (step1Mat 2 0) hs
        (fun i => if i = 0 then q' else a₁) (fun i _ => by split_ifs <;> assumption)).2 hsat3
    exact (sigma_step1Mat_iff (r := 0) ha₂pos hA2 (fun j h1 h0 => by omega) q' a₁).1 hsat2
  obtain ⟨p₀, hbndp₀, hp₀a₀, _, hR4, hup⟩ :=
    limit_source_reflection_general hR (r := 2) (m := m) hm hA hbnd h01 h12 hR01 hR12 hcof2
  refine ⟨p₀, hbndp₀, hp₀a₀, hR4, fun d hRd q hq => ?_⟩
  have hdlim : ∀ q' < d, ∃ y < d, q' < y := fun q' hq' => by
    obtain ⟨δ', hδ'd, hq'δ', _, _⟩ := hup d hRd q' hq'
    exact ⟨δ', hδ'd, hq'δ'⟩
  obtain ⟨δ, hδd, hqδ, hRmδ, hc2⟩ := hup d hRd q hq
  exact ⟨δ, hδd, hqδ, hRmδ, cofChain_implies_row hR hdlim 2 (fun j hj1 hj2 => hA j hj1 (by omega)) hδd hc2⟩

/-! ### 3. Order-4 Pair `(Q_m, B_m)`: Exact Covering-Top and Canonical-Value Equality for All `m ≥ 4` -/

private def checkStep (n : ℕ) (r0 r1 : ℕ → ℕ → Bool) : Bool :=
  (List.range n).all fun x =>
    (List.range n).all fun y =>
      (List.range n).all fun z =>
        r1 x x &&
        (!r1 x y || r0 x y) &&
        (!(r1 x y && r1 y z) || r1 x z) &&
        (!(r0 x y && r0 y z && r1 x z) || r1 x y)

private lemma checkStep_spec {n : ℕ} {r0 r1 : ℕ → ℕ → Bool} (h : checkStep n r0 r1 = true)
    {x y z : ℕ} (hx : x < n) (hy : y < n) (hz : z < n) :
    r1 x x = true ∧
    (r1 x y = true → r0 x y = true) ∧
    (r1 x y = true → r1 y z = true → r1 x z = true) ∧
    (r0 x y = true → r0 y z = true → r1 x z = true → r1 x y = true) := by
  unfold checkStep at h
  simp only [List.all_eq_true, List.mem_range, Bool.and_eq_true, Bool.or_eq_true,
    Bool.not_eq_true'] at h
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h x hx y hy z hz
  refine ⟨h1, ?_, ?_, ?_⟩
  · intro hxy; rcases h2 with h2 | h2
    · rw [hxy] at h2; cases h2
    · exact h2
  · intro hxy hyz; rcases h3 with h3 | h3
    · rw [hxy, hyz] at h3; cases h3
    · exact h3
  · intro h0xy h0yz h1xz; rcases h4 with h4 | h4
    · rw [h0xy, h0yz, h1xz] at h4; cases h4
    · exact h4

private lemma valid_of_const_above4 (n : ℕ) (hn : 0 < n) (relF : ℕ → ℕ → ℕ → Bool)
    (hconst : ∀ k, 4 ≤ k → ∀ i < n, ∀ j < n, relF k i j = relF 4 i j)
    (h1 : checkStep n (fun x y => decide (x ≤ y)) (relF 1) = true)
    (h2 : checkStep n (relF 1) (relF 2) = true)
    (h3 : checkStep n (relF 2) (relF 3) = true)
    (h4 : checkStep n (relF 3) (relF 4) = true)
    {m : ℕ} :
    pattern m (encodeMatrix m n relF) := by
  refine ⟨by rw [size_encodeMatrix]; exact hn, ?_⟩
  intro r hr x hx y hy z hz
  rw [size_encodeMatrix] at hx hy hz
  have h1r : 1 ≤ r + 1 := by omega
  have hrm : r + 1 ≤ m := by omega
  rw [rel_encodeMatrix m n relF h1r hrm hx hx,
      rel_encodeMatrix m n relF h1r hrm hx hy,
      rel_encodeMatrix m n relF h1r hrm hy hz,
      rel_encodeMatrix m n relF h1r hrm hx hz]
  rcases Nat.eq_or_lt_of_le (Nat.zero_le r) with rfl | hrpos
  · simp only [rel, ↓reduceIte]
    have H := checkStep_spec h1 hx hy hz
    exact ⟨H.1, fun hxy => of_decide_eq_true (H.2.1 hxy), H.2.2.1,
      fun hxy hyz hxz => H.2.2.2 (decide_eq_true hxy) (decide_eq_true hyz) hxz⟩
  · rw [rel_encodeMatrix m n relF hrpos (by omega) hx hy,
        rel_encodeMatrix m n relF hrpos (by omega) hy hz]
    by_cases hr1 : r = 1
    · subst hr1; exact checkStep_spec h2 hx hy hz
    · by_cases hr2 : r = 2
      · subst hr2; exact checkStep_spec h3 hx hy hz
      · by_cases hr3 : r = 3
        · subst hr3; exact checkStep_spec h4 hx hy hz
        · have hr4 : 4 ≤ r := by omega
          have hr1_4 : 4 ≤ r + 1 := by omega
          rw [hconst (r + 1) hr1_4 x hx x hx, hconst (r + 1) hr1_4 x hx y hy,
              hconst (r + 1) hr1_4 y hy z hz, hconst (r + 1) hr1_4 x hx z hz,
              hconst r hr4 x hx y hy, hconst r hr4 y hy z hz]
          have H := checkStep_spec h4 hx hy hz
          exact ⟨H.1, id, H.2.2.1, fun hxy _ _ => hxy⟩

/-- Relation table for the 3-point order-`m` pattern `B_m` (`m ≥ 4`):
`0 ≤_m 1`, `1 ≤₂ 2`, `0 ≤₃ 2`. -/
def relB (k i j : ℕ) : Bool :=
  if 4 ≤ k then decide (i = j ∨ (i = 0 ∧ j = 1))
  else if k = 3 then decide (i = j ∨ (i = 0 ∧ (j = 1 ∨ j = 2)))
  else decide (i ≤ j)

/-- Relation table for the 5-point order-`m` pattern `Q_m` (`m ≥ 4`):
`(0,1)=3, (0,2)=3, (0,3)=m, (0,4)=3, (1,2)=m, (1,3)=2, (1,4)=3, (2,3)=2, (2,4)=2, (3,4)=1`. -/
def relQ (k i j : ℕ) : Bool :=
  if 4 ≤ k then decide (i = j ∨ (i = 0 ∧ j = 3) ∨ (i = 1 ∧ j = 2))
  else if k = 3 then decide (i = j ∨ (i = 0 ∧ (j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4)) ∨ (i = 1 ∧ (j = 2 ∨ j = 4)))
  else if k = 2 then decide (i ≤ j ∧ ¬ (i = 3 ∧ j = 4))
  else decide (i ≤ j)

def patternB (m : ℕ) : ℕ := encodeMatrix m 3 relB
def patternQ (m : ℕ) : ℕ := encodeMatrix m 5 relQ

theorem patternB_valid {m : ℕ} (_hm : 4 ≤ m) : pattern m (patternB m) := by
  unfold patternB
  exact valid_of_const_above4 3 (by decide) relB
    (fun k hk i _ j _ => by simp [relB, hk]) rfl rfl rfl rfl

theorem patternQ_valid {m : ℕ} (_hm : 4 ≤ m) : pattern m (patternQ m) := by
  unfold patternQ
  exact valid_of_const_above4 5 (by decide) relQ
    (fun k hk i _ j _ => by simp [relQ, hk]) rfl rfl rfl rfl

private lemma row_refl_local {R : Rows} {A : ℕ → Prop} {b : Bool}
    (hR : presents A b R) {k : ℕ} (hk : 1 ≤ k) (hAk : A k) (x : O) : R k x x :=
  row_reflexive hR (Nat.lt_of_lt_of_le Nat.zero_lt_one hk) hAk x

private lemma row_trans_local {R : Rows} {A : ℕ → Prop} {b : Bool}
    (hR : presents A b R) {k : ℕ} (hk : 1 ≤ k) (hAk : A k) {x y z : O}
    (h1 : R k x y) (h2 : R k y z) : R k x z := by
  have H1 := (hR.2 k hk hAk x y).1 h1
  have H2 := (hR.2 k hk hAk y z).1 h2
  exact (hR.2 k hk hAk x z).2 ⟨H1.1.trans H2.1, fun bs hbs n p hp v hv =>
    (H1.2 bs hbs n p hp v hv).trans (H2.2 bs hbs n p hp v fun i hi => (hv i hi).trans_le H1.1)⟩

/-- Respect law for `R 2` over `R 1` in any presentation `presents A b R`:
if `x ≤ y ≤ z` with `R 2 x z` and `R 1 y z`, then `R 2 x y`. -/
private lemma rowTwo_respect_rowOne {R : Rows} {A : ℕ → Prop} {b : Bool}
    (hR : presents A b R) (hA1 : A 1) (hA2 : A 2) {x y z : O}
    (hxy : x ≤ y) (_hyz : y ≤ z) (hxz : R 2 x z) (hyz1 : R 1 y z) :
    R 2 x y := by
  have Hxz := (hR.2 2 (by decide) hA2 x z).1 hxz
  have Hyz := (hR.2 1 (by decide) hA1 y z).1 hyz1
  refine (hR.2 2 (by decide) hA2 x y).2 ⟨hxy, fun bs hbs n p hs v hv => ?_⟩
  rcases bs with _ | ⟨k₁, _ | ⟨k₂, rest⟩⟩
  · simp [sigma]
  · constructor
    · rintro ⟨w, hw, hnot⟩
      exact ⟨w, fun j => (hw j).trans_le hxy, hnot⟩
    · rintro ⟨w, hw, hnot⟩
      exact (Hxz.2 [k₁] (by simp) n p hs v hv).2 ⟨w, fun j => (hw j).trans_le Hyz.1, hnot⟩
  · have hrest : rest = [] := by
      cases rest with
      | nil => rfl
      | cons _ _ => simp at hbs
    subst hrest
    have hs1 : p.inScope (([k₂] : List ℕ).sum + (k₁ + n)) := by
      have : ([k₂] : List ℕ).sum + (k₁ + n) = ([k₁, k₂] : List ℕ).sum + n := by simp; omega
      rwa [this]
    constructor
    · rintro ⟨w₁, hw₁, hnot⟩
      refine ⟨w₁, fun j => (hw₁ j).trans_le hxy, fun hy1 => hnot ?_⟩
      have hpw₁x : ∀ i < k₁ + n, push k₁ w₁ v i < x := fun i hi => by
        unfold push; split
        · exact hw₁ _
        · exact hv _ (by omega)
      have hpw₁y : ∀ i < k₁ + n, push k₁ w₁ v i < y := fun i hi =>
        (hpw₁x i hi).trans_le hxy
      have hz1 : sigma R A b z p [k₂] (push k₁ w₁ v) :=
        (Hyz.2 [k₂] (by simp) (k₁ + n) p hs1 (push k₁ w₁ v) hpw₁y).1 hy1
      exact (Hxz.2 [k₂] (by simp) (k₁ + n) p hs1 (push k₁ w₁ v) hpw₁x).2 hz1
    · rintro ⟨w₁, hw₁, hnot⟩
      have hpw₁y : ∀ i < k₁ + n, push k₁ w₁ v i < y := fun i hi => by
        unfold push; split
        · exact hw₁ _
        · exact (hv _ (by omega)).trans_le hxy
      have hz : sigma R A b z p [k₁, k₂] v := by
        refine ⟨w₁, fun j => (hw₁ j).trans_le Hyz.1, fun hz1 => hnot ?_⟩
        exact (Hyz.2 [k₂] (by simp) (k₁ + n) p hs1 (push k₁ w₁ v) hpw₁y).2 hz1
      exact (Hxz.2 [k₁, k₂] (by simp) n p hs v hv).2 hz

private def vec5 {m : ℕ} {relF : ℕ → ℕ → ℕ → Bool} (x0 x1 x2 x3 x4 : O) :
    Fin (size (encodeMatrix m 5 relF)) → O := fun i =>
  match i.val with
  | 0 => x0
  | 1 => x1
  | 2 => x2
  | 3 => x3
  | _ => x4

private def vec3 {m : ℕ} {relF : ℕ → ℕ → ℕ → Bool} (x0 x1 x2 : O) :
    Fin (size (encodeMatrix m 3 relF)) → O := fun i =>
  match i.val with
  | 0 => x0
  | 1 => x1
  | _ => x2

private lemma vec5_strictMono {m : ℕ} {relF : ℕ → ℕ → ℕ → Bool} {x0 x1 x2 x3 x4 : O}
    (h01 : x0 < x1) (h12 : x1 < x2) (h23 : x2 < x3) (h34 : x3 < x4) :
    StrictMono (vec5 (m := m) (relF := relF) x0 x1 x2 x3 x4) := by
  intro i j hij
  have hi : i.val < 5 := lt_of_lt_of_eq i.isLt (size_encodeMatrix m 5 relF)
  have hj : j.val < 5 := lt_of_lt_of_eq j.isLt (size_encodeMatrix m 5 relF)
  have hlt : i.val < j.val := hij
  rcases i with ⟨iv, _⟩; rcases j with ⟨jv, _⟩
  simp only [vec5]
  interval_cases iv <;> interval_cases jv <;> simp_all
  · exact h01.trans h12
  · exact (h01.trans h12).trans h23
  · exact ((h01.trans h12).trans h23).trans h34
  · exact h12.trans h23
  · exact (h12.trans h23).trans h34
  · exact h23.trans h34

private lemma vec3_strictMono {m : ℕ} {relF : ℕ → ℕ → ℕ → Bool} {x0 x1 x2 : O}
    (h01 : x0 < x1) (h12 : x1 < x2) :
    StrictMono (vec3 (m := m) (relF := relF) x0 x1 x2) := by
  intro i j hij
  have hi : i.val < 3 := lt_of_lt_of_eq i.isLt (size_encodeMatrix m 3 relF)
  have hj : j.val < 3 := lt_of_lt_of_eq j.isLt (size_encodeMatrix m 3 relF)
  have hlt : i.val < j.val := hij
  rcases i with ⟨iv, _⟩; rcases j with ⟨jv, _⟩
  simp only [vec3]
  interval_cases iv <;> interval_cases jv <;> simp_all
  exact h01.trans h12

def HasCoverTop (R : Rows) (m c : ℕ) (γ : O) : Prop :=
  ∃ f : Fin (size c) → O, covers R m c f ∧ IsGreatest (Set.range f) γ

private lemma isGreatest_vec5 {m : ℕ} {relF : ℕ → ℕ → ℕ → Bool} {x0 x1 x2 x3 x4 : O}
    (h01 : x0 < x1) (h12 : x1 < x2) (h23 : x2 < x3) (h34 : x3 < x4) :
    IsGreatest (Set.range (vec5 (m := m) (relF := relF) x0 x1 x2 x3 x4)) x4 := by
  have hsm := vec5_strictMono (m := m) (relF := relF) h01 h12 h23 h34
  have hsz : size (encodeMatrix m 5 relF) = 5 := size_encodeMatrix m 5 relF
  refine ⟨⟨⟨4, by omega⟩, rfl⟩, ?_⟩
  rintro _ ⟨i, rfl⟩
  have hi : i ≤ ⟨4, by omega⟩ := Fin.mk_le_mk.2 (by have := i.isLt; omega)
  exact hsm.monotone hi

private lemma isGreatest_vec3 {m : ℕ} {relF : ℕ → ℕ → ℕ → Bool} {x0 x1 x2 : O}
    (h01 : x0 < x1) (h12 : x1 < x2) :
    IsGreatest (Set.range (vec3 (m := m) (relF := relF) x0 x1 x2)) x2 := by
  have hsm := vec3_strictMono (m := m) (relF := relF) h01 h12
  have hsz : size (encodeMatrix m 3 relF) = 3 := size_encodeMatrix m 3 relF
  refine ⟨⟨⟨2, by omega⟩, rfl⟩, ?_⟩
  rintro _ ⟨i, rfl⟩
  have hi : i ≤ ⟨2, by omega⟩ := Fin.mk_le_mk.2 (by have := i.isLt; omega)
  exact hsm.monotone hi

private lemma top_eq_last {c : ℕ} {f : Fin (size c) → O} {γ : O} (hc : 0 < size c)
    (hsm : StrictMono f) (hgr : IsGreatest (Set.range f) γ) :
    f ⟨size c - 1, by omega⟩ = γ := by
  apply le_antisymm
  · exact hgr.2 ⟨_, rfl⟩
  · rcases hgr.1 with ⟨i, rfl⟩
    exact hsm.monotone (Fin.mk_le_mk.2 (by have := i.isLt; omega))

private lemma cov_rel {R : Rows} {m n : ℕ} {relF : ℕ → ℕ → ℕ → Bool}
    {f : Fin (size (encodeMatrix m n relF)) → O} (hcov : covers R m (encodeMatrix m n relF) f)
    {k : ℕ} (hk1 : 1 ≤ k) (hkm : k ≤ m) {a b : ℕ} (ha : a < n) (hb : b < n)
    (hrel : relF k a b = true) :
    R k (f ⟨a, by rw [size_encodeMatrix]; exact ha⟩)
        (f ⟨b, by rw [size_encodeMatrix]; exact hb⟩) :=
  hcov.2 k hkm ⟨a, by rw [size_encodeMatrix]; exact ha⟩
    ⟨b, by rw [size_encodeMatrix]; exact hb⟩
    ((rel_encodeMatrix m n relF hk1 hkm ha hb).2 hrel)

private lemma covers_of_rel_check {R : Rows} {A : ℕ → Prop} {b : Bool}
    (hR : presents A b R) {m n : ℕ} {relF : ℕ → ℕ → ℕ → Bool}
    {f : Fin (size (encodeMatrix m n relF)) → O} (hsm : StrictMono f)
    (hcheck : ∀ k, 1 ≤ k → k ≤ m → ∀ (iv jv : ℕ) (hi : iv < n) (hj : jv < n),
      relF k iv jv = true →
      R k (f ⟨iv, by rw [size_encodeMatrix]; exact hi⟩)
          (f ⟨jv, by rw [size_encodeMatrix]; exact hj⟩)) :
    covers R m (encodeMatrix m n relF) f := by
  refine ⟨hsm, fun k hkm i j hij => ?_⟩
  rcases Nat.eq_or_lt_of_le (Nat.zero_le k) with rfl | hk1
  · simp only [rel, ↓reduceIte] at hij
    exact (hR.1 _ _).2 (hsm.monotone hij)
  · have hi : i.val < n := lt_of_lt_of_eq i.isLt (size_encodeMatrix m n relF)
    have hj : j.val < n := lt_of_lt_of_eq j.isLt (size_encodeMatrix m n relF)
    have hrel := (rel_encodeMatrix m n relF hk1 hkm hi hj).1 hij
    exact hcheck k hk1 hkm i.val j.val hi hj hrel

/-- **Main Theorem 2 (Exact Covering-Top Equivalence for `(Q_m, B_m)` in Every Presentation, `m ≥ 4`).** -/
theorem hasCoverTop_Q_iff_B {R : Rows} {A : ℕ → Prop} {b : Bool}
    (hR : presents A b R) {m : ℕ} (hm : 4 ≤ m)
    (hA : ∀ j, 1 ≤ j → j ≤ m → A j) (γ : O) :
    HasCoverTop R m (patternQ m) γ ↔ HasCoverTop R m (patternB m) γ := by
  have hA1 : A 1 := hA 1 le_rfl (by omega)
  have hA2 : A 2 := hA 2 (by omega) (by omega)
  have hA3 : A 3 := hA 3 (by omega) (by omega)
  have hAm : A m := hA m (by omega) le_rfl
  constructor
  · rintro ⟨f, hcov, hgr⟩
    have hsz : size (patternQ m) = 5 := size_encodeMatrix m 5 relQ
    have htop : f ⟨4, by omega⟩ = γ := by
      have := top_eq_last (by omega) hcov.1 hgr
      simpa [hsz] using this
    let a0 := f ⟨1, by omega⟩
    let a1 := f ⟨2, by omega⟩
    let a2 := f ⟨4, by omega⟩
    have h01 : a0 < a1 := hcov.1 (show (⟨1, by omega⟩ : Fin _) < ⟨2, by omega⟩ by simp [Fin.lt_def])
    have h12 : a1 < a2 := hcov.1 (show (⟨2, by omega⟩ : Fin _) < ⟨4, by omega⟩ by simp [Fin.lt_def])
    have hRm01 : R m a0 a1 := cov_rel hcov (by omega) le_rfl (by decide) (by decide) (by simp [relQ, hm])
    have hR212 : R 2 a1 a2 := cov_rel hcov (by decide) (by omega) (by decide) (by decide) (by decide)
    have hR302 : R 3 a0 a2 := cov_rel hcov (by decide) (by omega) (by decide) (by decide) (by decide)
    have hR201 : R 2 a0 a1 := presented_row_down hR hA2 hAm (by omega) hRm01
    have hR301 : R 3 a0 a1 := presented_row_down hR hA3 hAm (by omega) hRm01
    have hR101 : R 1 a0 a1 := presented_row_down hR hA1 hAm (by omega) hRm01
    have hR112 : R 1 a1 a2 := presented_row_down hR hA1 hA2 (by decide) hR212
    have hR202 : R 2 a0 a2 := presented_row_down hR hA2 hA3 (by decide) hR302
    have hR102 : R 1 a0 a2 := presented_row_down hR hA1 hA3 (by decide) hR302
    unfold patternB
    refine ⟨vec3 a0 a1 a2, ?_, htop ▸ isGreatest_vec3 h01 h12⟩
    refine covers_of_rel_check hR (vec3_strictMono h01 h12) fun k hk1 hkm iv jv hi hj hij => ?_
    simp only [vec3]
    by_cases hk4 : 4 ≤ k
    · simp only [relB, hk4, ↓reduceIte, decide_eq_true_eq] at hij
      rcases hij with rfl | ⟨rfl, rfl⟩
      · exact row_refl_local hR hk1 (hA k hk1 hkm) _
      · exact presented_row_down hR (hA k hk1 hkm) hAm hkm hRm01
    · by_cases hk3 : k = 3
      · subst hk3
        simp only [relB, show ¬ (4 ≤ 3) by decide, ↓reduceIte, decide_eq_true_eq] at hij
        interval_cases iv <;> interval_cases jv <;> simp at hij
        all_goals first | exact row_refl_local hR (by decide) hA3 _ | exact hR301 | exact hR302
      · by_cases hk2 : k = 2
        · subst hk2
          simp only [relB, show ¬ (4 ≤ 2) by decide, show (2 : ℕ) ≠ 3 by decide, ↓reduceIte,
            decide_eq_true_eq] at hij
          interval_cases iv <;> interval_cases jv <;> simp at hij
          all_goals first | exact row_refl_local hR (by decide) hA2 _ | exact hR201 | exact hR202 | exact hR212
        · have hk1' : k = 1 := by omega
          subst hk1'
          simp only [relB, show ¬ (4 ≤ 1) by decide, show (1 : ℕ) ≠ 3 by decide, ↓reduceIte,
            decide_eq_true_eq] at hij
          interval_cases iv <;> interval_cases jv <;> simp at hij
          all_goals first | exact row_refl_local hR le_rfl hA1 _ | exact hR101 | exact hR102 | exact hR112
  · rintro ⟨f, hcov, hgr⟩
    have hsz : size (patternB m) = 3 := size_encodeMatrix m 3 relB
    have htop : f ⟨2, by omega⟩ = γ := by
      have := top_eq_last (by omega) hcov.1 hgr
      simpa [hsz] using this
    let a0 := f ⟨0, by omega⟩
    let a1 := f ⟨1, by omega⟩
    let a2 := f ⟨2, by omega⟩
    have h01 : a0 < a1 := hcov.1 (show (⟨0, by omega⟩ : Fin _) < ⟨1, by omega⟩ by simp [Fin.lt_def])
    have h12 : a1 < a2 := hcov.1 (show (⟨1, by omega⟩ : Fin _) < ⟨2, by omega⟩ by simp [Fin.lt_def])
    have hRm01 : R m a0 a1 := cov_rel hcov (by omega) le_rfl (by decide) (by decide) (by simp [relB, hm])
    have hR212 : R 2 a1 a2 := cov_rel hcov (by decide) (by omega) (by decide) (by decide) (by decide)
    have hR302 : R 3 a0 a2 := cov_rel hcov (by decide) (by omega) (by decide) (by decide) (by decide)
    have hR101 : R 1 a0 a1 := presented_row_down hR hA1 hAm (by omega) hRm01
    have ha0_pos : 0 < a0 := (strict_row_source_isLimit hR (by omega) hA1 h01 hR101).bot_lt
    obtain ⟨p0, _, hp0a0, hR3p0a0, hup⟩ :=
      limit_source_reflection_rowTwo hR hm hA ha0_pos h01 h12 hRm01 hR212
    obtain ⟨δ, hδa2, ha1δ, hRmp0δ, hR1δa2⟩ := hup a2 hR302 a1 h12
    have hR301 : R 3 a0 a1 := presented_row_down hR hA3 hAm (by omega) hRm01
    have hR201 : R 2 a0 a1 := presented_row_down hR hA2 hAm (by omega) hRm01
    have hR3p0a1 : R 3 p0 a1 := row_trans_local hR (by decide) hA3 hR3p0a0 hR301
    have hR3p0δ : R 3 p0 δ := presented_row_down hR hA3 hAm (by omega) hRmp0δ
    have hR3p0a2 : R 3 p0 a2 := row_trans_local hR (by decide) hA3 hR3p0a0 hR302
    have hR2a1δ : R 2 a1 δ := rowTwo_respect_rowOne hR hA1 hA2 ha1δ.le hδa2.le hR212 hR1δa2
    have hR2a0δ : R 2 a0 δ := row_trans_local hR (by decide) hA2 hR201 hR2a1δ
    have hR2p0a0 : R 2 p0 a0 := presented_row_down hR hA2 hA3 (by decide) hR3p0a0
    have hR2p0a1 : R 2 p0 a1 := presented_row_down hR hA2 hA3 (by decide) hR3p0a1
    have hR2p0δ : R 2 p0 δ := presented_row_down hR hA2 hA3 (by decide) hR3p0δ
    have hR2p0a2 : R 2 p0 a2 := presented_row_down hR hA2 hA3 (by decide) hR3p0a2
    have hR2a0a2 : R 2 a0 a2 := presented_row_down hR hA2 hA3 (by decide) hR302
    unfold patternQ
    refine ⟨vec5 p0 a0 a1 δ a2, ?_, htop ▸ isGreatest_vec5 hp0a0 h01 ha1δ hδa2⟩
    refine covers_of_rel_check hR (vec5_strictMono hp0a0 h01 ha1δ hδa2) fun k hk1 hkm iv jv hi hj hij => ?_
    simp only [vec5]
    by_cases hk4 : 4 ≤ k
    · simp only [relQ, hk4, ↓reduceIte, decide_eq_true_eq] at hij
      rcases hij with rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact row_refl_local hR hk1 (hA k hk1 hkm) _
      · exact presented_row_down hR (hA k hk1 hkm) hAm hkm hRmp0δ
      · exact presented_row_down hR (hA k hk1 hkm) hAm hkm hRm01
    · by_cases hk3 : k = 3
      · subst hk3
        simp only [relQ, show ¬ (4 ≤ 3) by decide, ↓reduceIte, decide_eq_true_eq] at hij
        interval_cases iv <;> interval_cases jv <;> simp at hij
        all_goals first
          | exact row_refl_local hR (by decide) hA3 _
          | exact hR3p0a0 | exact hR3p0a1 | exact hR3p0δ | exact hR3p0a2
          | exact hR301 | exact hR302
      · by_cases hk2 : k = 2
        · subst hk2
          simp only [relQ, show ¬ (4 ≤ 2) by decide, show (2 : ℕ) ≠ 3 by decide, ↓reduceIte,
            decide_eq_true_eq] at hij
          interval_cases iv <;> interval_cases jv <;> simp at hij
          all_goals first
            | exact row_refl_local hR (by decide) hA2 _
            | exact hR2p0a0 | exact hR2p0a1 | exact hR2p0δ | exact hR2p0a2
            | exact hR201 | exact hR2a0δ | exact hR2a0a2 | exact hR2a1δ | exact hR212
        · have hk1' : k = 1 := by omega
          subst hk1'
          simp only [relQ, show ¬ (4 ≤ 1) by decide, show (1 : ℕ) ≠ 3 by decide,
            show (1 : ℕ) ≠ 2 by decide, ↓reduceIte, decide_eq_true_eq] at hij
          interval_cases iv <;> interval_cases jv <;> simp at hij
          all_goals first
            | exact row_refl_local hR le_rfl hA1 _
            | exact presented_row_down hR hA1 hA2 (by decide) hR2p0a0
            | exact presented_row_down hR hA1 hA2 (by decide) hR2p0a1
            | exact presented_row_down hR hA1 hA2 (by decide) hR2p0δ
            | exact presented_row_down hR hA1 hA2 (by decide) hR2p0a2
            | exact hR101
            | exact presented_row_down hR hA1 hA2 (by decide) hR2a0δ
            | exact presented_row_down hR hA1 hA2 (by decide) hR2a0a2
            | exact presented_row_down hR hA1 hA2 (by decide) hR2a1δ
            | exact presented_row_down hR hA1 hA2 (by decide) hR212
            | exact hR1δa2

private lemma canonicalValue_eq_of_hasCoverTop_iff {m c₁ c₂ : ℕ}
    (hc₁ : pattern m c₁) (hc₂ : pattern m c₂)
    (hiff : ∀ γ : O, HasCoverTop (canon (fun _ => True) false) m c₁ γ ↔
      HasCoverTop (canon (fun _ => True) false) m c₂ γ) :
    canonicalValue m c₁ = canonicalValue m c₂ := by
  have h1 := canonicalValue_spec hc₁
  have h2 := canonicalValue_spec hc₂
  apply le_antisymm
  · exact h1.2 ((hiff (canonicalValue m c₂)).2 h2.1)
  · exact h2.2 ((hiff (canonicalValue m c₁)).1 h1.1)

/-- **Main Theorem 3 (Exact Canonical Value Equality `e(Q_m) = e(B_m)` for All `m ≥ 4`).** -/
theorem canonicalValue_Q_eq_B {m : ℕ} (hm : 4 ≤ m) :
    canonicalValue m (patternQ m) = canonicalValue m (patternB m) :=
  canonicalValue_eq_of_hasCoverTop_iff (patternQ_valid hm) (patternB_valid hm)
    (hasCoverTop_Q_iff_B (presents_canon (fun _ => True) false) hm (fun _ _ _ => trivial))

/-! ### 4. Syntactic Refutation of `C₄` on `(Q₄, B₄)` under `(D, W, R, T⁺)` -/

section SyntacticC4

/-- Finite pattern of order `N` on `size > 0` points, represented by the greatest `k ≤ N`
such that `i ≤_k j` (`rel i i = N`). -/
structure Pat (N : ℕ) where
  size : ℕ
  pos : 0 < size
  rel : Fin size → Fin size → ℕ
  le_N : ∀ i j, rel i j ≤ N
  refl : ∀ i, rel i i = N
  trans : ∀ {i j k : Fin size}, i ≤ j → j ≤ k → min (rel i j) (rel j k) ≤ rel i k
  respect : ∀ {i j k : Fin size}, i ≤ j → j ≤ k → min (rel i k) (rel j k + 1) ≤ rel i j

namespace Pat

variable {N : ℕ}

def top (S : Pat N) : Fin S.size := ⟨S.size - 1, Nat.sub_lt S.pos Nat.one_pos⟩

lemma le_top (S : Pat N) (x : Fin S.size) : x ≤ S.top := by
  change x.val ≤ S.size - 1; omega

/-- Valid parameters for a single `R` (`d = a`) or `T⁺` (`a < d`) step on `S`. -/
structure StepData (S : Pat N) where
  a : Fin S.size
  c : Fin S.size
  d : Fin S.size
  q : ℕ
  Y : Fin q → Fin S.size
  hac : a < c
  had : a ≤ d
  hq : 0 < q
  hY_mono : ∀ {i j : Fin q}, i < j → Y i < Y j
  hY_lo : ∀ i, a ≤ Y i
  hY_hi : ∀ i, Y i < c
  hk : 1 ≤ S.rel a c
  hh : a < d → 2 ≤ S.rel a d

namespace StepData

variable {S : Pat N} (sd : StepData S)

def topVal : ℕ :=
  if sd.d = sd.a then S.rel sd.a sd.c - 1
  else min (S.rel sd.a sd.c - 1) (S.rel sd.a sd.d - 2)

lemma topVal_le_k_sub : sd.topVal ≤ S.rel sd.a sd.c - 1 := by
  unfold topVal; split <;> omega

lemma topVal_le_h_sub (h : sd.a < sd.d) : sd.topVal ≤ S.rel sd.a sd.d - 2 := by
  unfold topVal
  have hne : sd.d ≠ sd.a := ne_of_gt h
  simp [hne]

lemma topVal_le_N : sd.topVal ≤ N := by
  have := S.le_N sd.a sd.c
  have := sd.topVal_le_k_sub
  omega

def emb (x : Fin S.size) : Fin (S.size + sd.q) :=
  if h : x.val < sd.d.val then ⟨x.val, by omega⟩ else ⟨x.val + sd.q, by omega⟩

def ins (i : Fin sd.q) : Fin (S.size + sd.q) :=
  ⟨sd.d.val + i.val, by omega⟩

lemma emb_strictMono {x y : Fin S.size} (h : x < y) : sd.emb x < sd.emb y := by
  change (sd.emb x).val < (sd.emb y).val
  unfold emb; split_ifs <;> simp <;> omega

lemma emb_mono {x y : Fin S.size} (h : x ≤ y) : sd.emb x ≤ sd.emb y := by
  rcases h.eq_or_lt with rfl | hlt
  · exact le_rfl
  · exact (sd.emb_strictMono hlt).le

lemma emb_lt_emb_iff {x y : Fin S.size} : sd.emb x < sd.emb y ↔ x < y := by
  constructor
  · intro h; by_contra hle; exact h.not_ge (sd.emb_mono (le_of_not_gt hle))
  · exact sd.emb_strictMono

lemma emb_le_emb_iff {x y : Fin S.size} : sd.emb x ≤ sd.emb y ↔ x ≤ y := by
  constructor
  · intro h; by_contra hlt; exact h.not_gt (sd.emb_strictMono (lt_of_not_ge hlt))
  · exact sd.emb_mono

lemma ins_lt_ins_iff {i j : Fin sd.q} : sd.ins i < sd.ins j ↔ i < j := by
  change sd.d.val + i.val < sd.d.val + j.val ↔ i.val < j.val; omega

lemma ins_le_ins_iff {i j : Fin sd.q} : sd.ins i ≤ sd.ins j ↔ i ≤ j := by
  change sd.d.val + i.val ≤ sd.d.val + j.val ↔ i.val ≤ j.val; omega

lemma emb_lt_ins_iff {x : Fin S.size} {i : Fin sd.q} : sd.emb x < sd.ins i ↔ x < sd.d := by
  change (sd.emb x).val < sd.d.val + i.val ↔ x.val < sd.d.val
  unfold emb; split_ifs <;> simp <;> omega

lemma ins_lt_emb_iff {i : Fin sd.q} {x : Fin S.size} : sd.ins i < sd.emb x ↔ sd.d ≤ x := by
  change sd.d.val + i.val < (sd.emb x).val ↔ sd.d.val ≤ x.val
  unfold emb; split_ifs <;> simp <;> omega

lemma emb_ne_ins (x : Fin S.size) (i : Fin sd.q) : sd.emb x ≠ sd.ins i := by
  intro h; have hv := congrArg Fin.val h; unfold emb ins at hv; split_ifs at hv <;> simp at hv <;> omega

def classify (p : Fin (S.size + sd.q)) : Fin S.size ⊕ Fin sd.q :=
  if h1 : p.val < sd.d.val then Sum.inl ⟨p.val, by omega⟩
  else if h2 : p.val < sd.d.val + sd.q then Sum.inr ⟨p.val - sd.d.val, by omega⟩
  else Sum.inl ⟨p.val - sd.q, by omega⟩

lemma classify_emb (x : Fin S.size) : sd.classify (sd.emb x) = Sum.inl x := by
  by_cases h : x.val < sd.d.val
  · simp [classify, emb, h]
  · have h1 : ¬ (x.val + sd.q < sd.d.val) := by omega
    have h2 : ¬ (x.val + sd.q < sd.d.val + sd.q) := by omega
    simp [classify, emb, h, h1, h2]

lemma classify_ins (i : Fin sd.q) : sd.classify (sd.ins i) = Sum.inr i := by
  have h1 : ¬ (sd.d.val + i.val < sd.d.val) := by omega
  have h2 : sd.d.val + i.val < sd.d.val + sd.q := by omega
  simp [classify, ins, h1, h2]

lemma classify_spec (p : Fin (S.size + sd.q)) :
    (∃ x, p = sd.emb x) ∨ (∃ i, p = sd.ins i) := by
  by_cases h1 : p.val < sd.d.val
  · left; refine ⟨⟨p.val, by omega⟩, ?_⟩; ext; simp [emb, h1]
  · by_cases h2 : p.val < sd.d.val + sd.q
    · right; refine ⟨⟨p.val - sd.d.val, by omega⟩, ?_⟩; ext; simp [ins]; omega
    · left; refine ⟨⟨p.val - sd.q, by omega⟩, ?_⟩
      have hnot : ¬ (p.val - sd.q < sd.d.val) := by omega
      ext; simp [emb, hnot]; omega

lemma emb_top : sd.emb S.top = ⟨S.size + sd.q - 1, by have := S.pos; omega⟩ := by
  have hd : ¬ (S.top.val < sd.d.val) := by change ¬ (S.size - 1 < sd.d.val); omega
  ext; unfold emb; rw [dif_neg hd]; change S.size - 1 + sd.q = S.size + sd.q - 1; have := S.pos; omega

def stepRel (p r : Fin (S.size + sd.q)) : ℕ :=
  match sd.classify p, sd.classify r with
  | Sum.inl x, Sum.inl y => S.rel x y
  | Sum.inr i, Sum.inr j => S.rel (sd.Y i) (sd.Y j)
  | Sum.inl z, Sum.inr i =>
      if z < sd.d then
        if z < sd.a then S.rel z (sd.Y i)
        else min (S.rel sd.a sd.d - 1) (min (S.rel sd.a (sd.Y i)) (S.rel z sd.d))
      else 0
  | Sum.inr i, Sum.inl w =>
      if sd.d ≤ w then
        min sd.topVal (min (S.rel (sd.Y i) sd.c) (S.rel sd.d w))
      else 0

lemma stepRel_emb_emb (x y : Fin S.size) : sd.stepRel (sd.emb x) (sd.emb y) = S.rel x y := by
  simp [stepRel, classify_emb]

lemma stepRel_ins_ins (i j : Fin sd.q) :
    sd.stepRel (sd.ins i) (sd.ins j) = S.rel (sd.Y i) (sd.Y j) := by
  simp [stepRel, classify_ins]

lemma stepRel_emb_ins_lt {z : Fin S.size} {i : Fin sd.q} (hz : z < sd.a) :
    sd.stepRel (sd.emb z) (sd.ins i) = S.rel z (sd.Y i) := by
  have hzd : z < sd.d := lt_of_lt_of_le hz sd.had
  simp [stepRel, classify_emb, classify_ins, hzd, hz]

lemma stepRel_emb_ins_ge {z : Fin S.size} {i : Fin sd.q} (hza : sd.a ≤ z) (hzd : z < sd.d) :
    sd.stepRel (sd.emb z) (sd.ins i) =
      min (S.rel sd.a sd.d - 1) (min (S.rel sd.a (sd.Y i)) (S.rel z sd.d)) := by
  have hnot : ¬ (z < sd.a) := not_lt.mpr hza
  simp [stepRel, classify_emb, classify_ins, hzd, hnot]

lemma stepRel_ins_emb {i : Fin sd.q} {w : Fin S.size} (hdw : sd.d ≤ w) :
    sd.stepRel (sd.ins i) (sd.emb w) =
      min sd.topVal (min (S.rel (sd.Y i) sd.c) (S.rel sd.d w)) := by
  simp [stepRel, classify_emb, classify_ins, hdw]

lemma stepRel_le_N (p r : Fin (S.size + sd.q)) : sd.stepRel p r ≤ N := by
  unfold stepRel
  rcases sd.classify p with x | i <;> rcases sd.classify r with y | j
  · exact S.le_N x y
  · dsimp only; split_ifs
    · exact S.le_N x (sd.Y j)
    · exact le_trans (min_le_right _ _) (le_trans (min_le_left _ _) (S.le_N sd.a (sd.Y j)))
    · exact Nat.zero_le N
  · dsimp only; split_ifs
    · exact le_trans (min_le_left _ _) sd.topVal_le_N
    · exact Nat.zero_le N
  · exact S.le_N (sd.Y i) (sd.Y j)

lemma stepRel_refl (p : Fin (S.size + sd.q)) : sd.stepRel p p = N := by
  rcases sd.classify_spec p with ⟨x, rfl⟩ | ⟨i, rfl⟩
  · rw [sd.stepRel_emb_emb]; exact S.refl x
  · rw [sd.stepRel_ins_ins]; exact S.refl (sd.Y i)

lemma Y_mono_le {i j : Fin sd.q} (h : i ≤ j) : sd.Y i ≤ sd.Y j := by
  rcases h.eq_or_lt with rfl | hlt
  · exact le_rfl
  · exact (sd.hY_mono hlt).le

theorem stepRel_trans {p r s : Fin (S.size + sd.q)} (hpr : p ≤ r) (hrs : r ≤ s) :
    min (sd.stepRel p r) (sd.stepRel r s) ≤ sd.stepRel p s := by
  rcases sd.classify_spec p with ⟨x, rfl⟩ | ⟨i, rfl⟩ <;>
  rcases sd.classify_spec r with ⟨y, rfl⟩ | ⟨j, rfl⟩ <;>
  rcases sd.classify_spec s with ⟨z, rfl⟩ | ⟨l, rfl⟩
  · rw [sd.stepRel_emb_emb, sd.stepRel_emb_emb, sd.stepRel_emb_emb]
    exact S.trans (sd.emb_le_emb_iff.mp hpr) (sd.emb_le_emb_iff.mp hrs)
  · have hxy : x ≤ y := sd.emb_le_emb_iff.mp hpr
    have hyd : y < sd.d := sd.emb_lt_ins_iff.mp (lt_of_le_of_ne hrs (sd.emb_ne_ins y l))
    have hxd : x < sd.d := lt_of_le_of_lt hxy hyd
    rw [sd.stepRel_emb_emb]
    by_cases hya : y < sd.a
    · have hxa : x < sd.a := lt_of_le_of_lt hxy hya
      rw [sd.stepRel_emb_ins_lt hya, sd.stepRel_emb_ins_lt hxa]
      exact S.trans hxy (le_trans hya.le (sd.hY_lo l))
    · have hay : sd.a ≤ y := le_of_not_gt hya
      rw [sd.stepRel_emb_ins_ge hay hyd]
      by_cases hxa : x < sd.a
      · rw [sd.stepRel_emb_ins_lt hxa]
        have had_lt : sd.a < sd.d := lt_of_le_of_lt hay hyd
        have h1 := S.trans hxy hyd.le
        have h2 := S.respect hxa.le had_lt.le
        have h3 := S.trans hxa.le (sd.hY_lo l)
        omega
      · have hax : sd.a ≤ x := le_of_not_gt hxa
        rw [sd.stepRel_emb_ins_ge hax hxd]
        have h1 := S.trans hxy hyd.le
        omega
  · have hxd : x < sd.d := sd.emb_lt_ins_iff.mp (lt_of_le_of_ne hpr (sd.emb_ne_ins x j))
    have hdz : sd.d ≤ z := sd.ins_lt_emb_iff.mp (lt_of_le_of_ne hrs (sd.emb_ne_ins z j).symm)
    rw [sd.stepRel_ins_emb hdz, sd.stepRel_emb_emb]
    by_cases hxa : x < sd.a
    · rw [sd.stepRel_emb_ins_lt hxa]
      have h1 := S.trans (le_trans hxa.le (sd.hY_lo j)) (sd.hY_hi j).le
      have h2 := S.respect hxa.le sd.hac.le
      have htop_k := sd.topVal_le_k_sub
      have h3 := S.trans hxd.le hdz
      by_cases hda : sd.d = sd.a
      · rw [hda] at h3 ⊢; omega
      · have had_lt : sd.a < sd.d := lt_of_le_of_ne sd.had (Ne.symm hda)
        have htop_h := sd.topVal_le_h_sub had_lt
        have h4 := S.trans hxa.le had_lt.le
        omega
    · have hax : sd.a ≤ x := le_of_not_gt hxa
      rw [sd.stepRel_emb_ins_ge hax hxd]
      have h1 := S.trans hxd.le hdz
      omega
  · have hxd : x < sd.d := sd.emb_lt_ins_iff.mp (lt_of_le_of_ne hpr (sd.emb_ne_ins x j))
    have hjl : j ≤ l := sd.ins_le_ins_iff.mp hrs
    rw [sd.stepRel_ins_ins]
    by_cases hxa : x < sd.a
    · rw [sd.stepRel_emb_ins_lt hxa, sd.stepRel_emb_ins_lt hxa]
      exact S.trans (le_trans hxa.le (sd.hY_lo j)) (sd.Y_mono_le hjl)
    · have hax : sd.a ≤ x := le_of_not_gt hxa
      rw [sd.stepRel_emb_ins_ge hax hxd, sd.stepRel_emb_ins_ge hax hxd]
      have h1 := S.trans (sd.hY_lo j) (sd.Y_mono_le hjl)
      omega
  · have hdy : sd.d ≤ y := sd.ins_lt_emb_iff.mp (lt_of_le_of_ne hpr (sd.emb_ne_ins y i).symm)
    have hyz : y ≤ z := sd.emb_le_emb_iff.mp hrs
    have hdz : sd.d ≤ z := le_trans hdy hyz
    rw [sd.stepRel_ins_emb hdy, sd.stepRel_emb_emb, sd.stepRel_ins_emb hdz]
    have h1 := S.trans hdy hyz
    omega
  · have hdy : sd.d ≤ y := sd.ins_lt_emb_iff.mp (lt_of_le_of_ne hpr (sd.emb_ne_ins y i).symm)
    have hyd : y < sd.d := sd.emb_lt_ins_iff.mp (lt_of_le_of_ne hrs (sd.emb_ne_ins y l))
    exact absurd (lt_of_le_of_lt hdy hyd) (lt_irrefl _)
  · have hij : i ≤ j := sd.ins_le_ins_iff.mp hpr
    have hdz : sd.d ≤ z := sd.ins_lt_emb_iff.mp (lt_of_le_of_ne hrs (sd.emb_ne_ins z j).symm)
    rw [sd.stepRel_ins_ins, sd.stepRel_ins_emb hdz, sd.stepRel_ins_emb hdz]
    have h1 := S.trans (sd.Y_mono_le hij) (sd.hY_hi j).le
    omega
  · rw [sd.stepRel_ins_ins, sd.stepRel_ins_ins, sd.stepRel_ins_ins]
    exact S.trans (sd.Y_mono_le (sd.ins_le_ins_iff.mp hpr)) (sd.Y_mono_le (sd.ins_le_ins_iff.mp hrs))

theorem stepRel_respect {p r s : Fin (S.size + sd.q)} (hpr : p ≤ r) (hrs : r ≤ s) :
    min (sd.stepRel p s) (sd.stepRel r s + 1) ≤ sd.stepRel p r := by
  rcases sd.classify_spec p with ⟨x, rfl⟩ | ⟨i, rfl⟩ <;>
  rcases sd.classify_spec r with ⟨y, rfl⟩ | ⟨j, rfl⟩ <;>
  rcases sd.classify_spec s with ⟨z, rfl⟩ | ⟨l, rfl⟩
  · rw [sd.stepRel_emb_emb, sd.stepRel_emb_emb, sd.stepRel_emb_emb]
    exact S.respect (sd.emb_le_emb_iff.mp hpr) (sd.emb_le_emb_iff.mp hrs)
  · have hxy : x ≤ y := sd.emb_le_emb_iff.mp hpr
    have hyd : y < sd.d := sd.emb_lt_ins_iff.mp (lt_of_le_of_ne hrs (sd.emb_ne_ins y l))
    have hxd : x < sd.d := lt_of_le_of_lt hxy hyd
    rw [sd.stepRel_emb_emb]
    by_cases hya : y < sd.a
    · have hxa : x < sd.a := lt_of_le_of_lt hxy hya
      rw [sd.stepRel_emb_ins_lt hxa, sd.stepRel_emb_ins_lt hya]
      exact S.respect hxy (le_trans hya.le (sd.hY_lo l))
    · have hay : sd.a ≤ y := le_of_not_gt hya
      rw [sd.stepRel_emb_ins_ge hay hyd]
      by_cases hxa : x < sd.a
      · rw [sd.stepRel_emb_ins_lt hxa]
        have had_lt : sd.a < sd.d := lt_of_le_of_lt hay hyd
        have h1 := S.respect hxa.le (sd.hY_lo l)
        have h2 := S.trans hxa.le had_lt.le
        have h3 := S.respect hxy hyd.le
        have hh := sd.hh had_lt
        omega
      · have hax : sd.a ≤ x := le_of_not_gt hxa
        rw [sd.stepRel_emb_ins_ge hax hxd]
        have h1 := S.respect hxy hyd.le
        omega
  · have hxd : x < sd.d := sd.emb_lt_ins_iff.mp (lt_of_le_of_ne hpr (sd.emb_ne_ins x j))
    have hdz : sd.d ≤ z := sd.ins_lt_emb_iff.mp (lt_of_le_of_ne hrs (sd.emb_ne_ins z j).symm)
    rw [sd.stepRel_emb_emb, sd.stepRel_ins_emb hdz]
    by_cases hxa : x < sd.a
    · rw [sd.stepRel_emb_ins_lt hxa]
      have h1 := S.respect hxd.le hdz
      have h2 := S.respect (le_trans hxa.le (sd.hY_lo j)) (sd.hY_hi j).le
      have htop_k := sd.topVal_le_k_sub
      have hk := sd.hk
      by_cases hda : sd.d = sd.a
      · rw [hda] at h1 ⊢
        have h3 := S.trans hxa.le sd.hac.le
        omega
      · have had_lt : sd.a < sd.d := lt_of_le_of_ne sd.had (Ne.symm hda)
        have htop_h := sd.topVal_le_h_sub had_lt
        have hh := sd.hh had_lt
        have h3 := S.respect hxa.le had_lt.le
        have h4 := S.trans hxa.le sd.hac.le
        omega
    · have hax : sd.a ≤ x := le_of_not_gt hxa
      rw [sd.stepRel_emb_ins_ge hax hxd]
      have had_lt : sd.a < sd.d := lt_of_le_of_lt hax hxd
      have htop_k := sd.topVal_le_k_sub
      have htop_h := sd.topVal_le_h_sub had_lt
      have hk := sd.hk
      have hh := sd.hh had_lt
      have h1 := S.respect hxd.le hdz
      have h2 := S.respect (sd.hY_lo j) (sd.hY_hi j).le
      omega
  · have hxd : x < sd.d := sd.emb_lt_ins_iff.mp (lt_of_le_of_ne hpr (sd.emb_ne_ins x j))
    have hjl : j ≤ l := sd.ins_le_ins_iff.mp hrs
    rw [sd.stepRel_ins_ins]
    by_cases hxa : x < sd.a
    · rw [sd.stepRel_emb_ins_lt hxa, sd.stepRel_emb_ins_lt hxa]
      exact S.respect (le_trans hxa.le (sd.hY_lo j)) (sd.Y_mono_le hjl)
    · have hax : sd.a ≤ x := le_of_not_gt hxa
      rw [sd.stepRel_emb_ins_ge hax hxd, sd.stepRel_emb_ins_ge hax hxd]
      have h1 := S.respect (sd.hY_lo j) (sd.Y_mono_le hjl)
      omega
  · have hdy : sd.d ≤ y := sd.ins_lt_emb_iff.mp (lt_of_le_of_ne hpr (sd.emb_ne_ins y i).symm)
    have hyz : y ≤ z := sd.emb_le_emb_iff.mp hrs
    have hdz : sd.d ≤ z := le_trans hdy hyz
    rw [sd.stepRel_ins_emb hdz, sd.stepRel_emb_emb, sd.stepRel_ins_emb hdy]
    have h1 := S.respect hdy hyz
    omega
  · have hdy : sd.d ≤ y := sd.ins_lt_emb_iff.mp (lt_of_le_of_ne hpr (sd.emb_ne_ins y i).symm)
    have hyd : y < sd.d := sd.emb_lt_ins_iff.mp (lt_of_le_of_ne hrs (sd.emb_ne_ins y l))
    exact absurd (lt_of_le_of_lt hdy hyd) (lt_irrefl _)
  · have hij : i ≤ j := sd.ins_le_ins_iff.mp hpr
    have hdz : sd.d ≤ z := sd.ins_lt_emb_iff.mp (lt_of_le_of_ne hrs (sd.emb_ne_ins z j).symm)
    rw [sd.stepRel_ins_emb hdz, sd.stepRel_ins_emb hdz, sd.stepRel_ins_ins]
    have h1 := S.respect (sd.Y_mono_le hij) (sd.hY_hi j).le
    have htop_k := sd.topVal_le_k_sub
    omega
  · rw [sd.stepRel_ins_ins, sd.stepRel_ins_ins, sd.stepRel_ins_ins]
    exact S.respect (sd.Y_mono_le (sd.ins_le_ins_iff.mp hpr)) (sd.Y_mono_le (sd.ins_le_ins_iff.mp hrs))

def apply (sd : StepData S) : Pat N where
  size := S.size + sd.q
  pos := by have := S.pos; omega
  rel := sd.stepRel
  le_N := sd.stepRel_le_N
  refl := sd.stepRel_refl
  trans := sd.stepRel_trans
  respect := sd.stepRel_respect

lemma apply_top : (sd.apply).top = sd.emb S.top := sd.emb_top.symm

end StepData

inductive Stage : Pat N → Pat N → Prop
  | refl (S : Pat N) : Stage S S
  | step {S₀ S : Pat N} (h : Stage S₀ S) (sd : StepData S) : Stage S₀ sd.apply

def Covered (Q S : Pat N) : Prop :=
  ∃ f : Fin Q.size → Fin S.size,
    (∀ {i j}, i < j → f i < f j) ∧
    (∀ {i j}, i < j → Q.rel i j ≤ S.rel (f i) (f j))

def StrictCovered (Q S : Pat N) : Prop :=
  ∃ f : Fin Q.size → Fin S.size,
    (∀ {i j}, i < j → f i < f j) ∧
    (∀ i, f i < S.top) ∧
    (∀ {i j}, i < j → Q.rel i j ≤ S.rel (f i) (f j))

end Pat

/-- Order-4 finite pattern `B₄` (3 points): `(0,1)=4, (1,2)=2, (0,2)=3`. -/
def B4 : Pat 4 where
  size := 3
  pos := by decide
  rel i j := match i.val, j.val with
    | 0, 0 => 4 | 0, 1 => 4 | 0, 2 => 3
    | 1, 1 => 4 | 1, 2 => 2
    | 2, 2 => 4
    | _, _ => 0
  le_N := by decide
  refl := by decide
  trans := by decide
  respect := by decide

/-- Order-4 finite pattern `Q₄` (5 points):
`(0,1)=3, (0,2)=3, (0,3)=4, (0,4)=3, (1,2)=4, (1,3)=2, (1,4)=3, (2,3)=2, (2,4)=2, (3,4)=1`. -/
def Q4 : Pat 4 where
  size := 5
  pos := by decide
  rel i j := match i.val, j.val with
    | 0, 0 => 4 | 0, 1 => 3 | 0, 2 => 3 | 0, 3 => 4 | 0, 4 => 3
    | 1, 1 => 4 | 1, 2 => 4 | 1, 3 => 2 | 1, 4 => 3
    | 2, 2 => 4 | 2, 3 => 2 | 2, 4 => 2
    | 3, 3 => 4 | 3, 4 => 1
    | 4, 4 => 4
    | _, _ => 0
  le_N := by decide
  refl := by decide
  trans := by decide
  respect := by decide

/-- `Q₄` covers `B₄` via `{1, 2, 4}`. -/
theorem Q4_covers_B4 : Pat.Covered B4 Q4 := by
  refine ⟨fun i => match i.val with | 0 => ⟨1, by decide⟩ | 1 => ⟨2, by decide⟩ | _ => ⟨4, by decide⟩,
    ?_, ?_⟩ <;> decide

/-! #### 4a. General Order-4 Structural Invariants -/

private def TopNot4 (S : Pat 4) : Prop :=
  ∀ u : Fin S.size, u < S.top → S.rel u S.top < 4

private def No43 (S : Pat 4) : Prop :=
  ∀ u v w : Fin S.size, u < v → v < w → ¬ (S.rel u v = 4 ∧ 3 ≤ S.rel v w)

private lemma topNot4_step {S : Pat 4} (h : TopNot4 S) (sd : Pat.StepData S) :
    TopNot4 sd.apply := by
  intro u hu
  rw [sd.apply_top] at hu ⊢
  change sd.stepRel u (sd.emb S.top) < 4
  rcases sd.classify_spec u with ⟨x, rfl⟩ | ⟨i, rfl⟩
  · rw [sd.stepRel_emb_emb]
    exact h x (sd.emb_lt_emb_iff.mp hu)
  · have hdt : sd.d ≤ S.top := S.le_top sd.d
    rw [sd.stepRel_ins_emb hdt]
    have h1 := sd.topVal_le_k_sub
    have h2 := S.le_N sd.a sd.c
    omega

private lemma no43_step {S : Pat 4} (h : No43 S) (sd : Pat.StepData S) :
    No43 sd.apply := by
  intro u v w huv hvw ⟨h4, h3⟩
  change sd.stepRel u v = 4 at h4
  change 3 ≤ sd.stepRel v w at h3
  have htop_le : sd.topVal ≤ 3 := by
    have := sd.topVal_le_k_sub; have := S.le_N sd.a sd.c; omega
  rcases sd.classify_spec u with ⟨x, rfl⟩ | ⟨i, rfl⟩ <;>
  rcases sd.classify_spec v with ⟨y, rfl⟩ | ⟨j, rfl⟩
  · -- emb x, emb y
    have hxy : x < y := sd.emb_lt_emb_iff.mp huv
    rw [sd.stepRel_emb_emb] at h4
    rcases sd.classify_spec w with ⟨z, rfl⟩ | ⟨l, rfl⟩
    · rw [sd.stepRel_emb_emb] at h3
      exact h x y z hxy (sd.emb_lt_emb_iff.mp hvw) ⟨h4, h3⟩
    · have hyd : y < sd.d := sd.emb_lt_ins_iff.mp hvw
      by_cases hya : y < sd.a
      · rw [sd.stepRel_emb_ins_lt hya] at h3
        exact h x y (sd.Y l) hxy (lt_of_lt_of_le hya (sd.hY_lo l)) ⟨h4, h3⟩
      · have hay : sd.a ≤ y := le_of_not_gt hya
        rw [sd.stepRel_emb_ins_ge hay hyd] at h3
        exact h x y sd.d hxy hyd ⟨h4, by omega⟩
  · -- emb x, ins j
    have hxd : x < sd.d := sd.emb_lt_ins_iff.mp huv
    by_cases hxa : x < sd.a
    · rw [sd.stepRel_emb_ins_lt hxa] at h4
      have hxYj : x < sd.Y j := lt_of_lt_of_le hxa (sd.hY_lo j)
      rcases sd.classify_spec w with ⟨z, rfl⟩ | ⟨l, rfl⟩
      · have hdz : sd.d ≤ z := sd.ins_lt_emb_iff.mp hvw
        rw [sd.stepRel_ins_emb hdz] at h3
        exact h x (sd.Y j) sd.c hxYj (sd.hY_hi j) ⟨h4, by omega⟩
      · have hjl : j < l := sd.ins_lt_ins_iff.mp hvw
        rw [sd.stepRel_ins_ins] at h3
        exact h x (sd.Y j) (sd.Y l) hxYj (sd.hY_mono hjl) ⟨h4, h3⟩
    · have hax : sd.a ≤ x := le_of_not_gt hxa
      rw [sd.stepRel_emb_ins_ge hax hxd] at h4
      have := S.le_N sd.a sd.d; omega
  · -- ins i, emb y
    have hdy : sd.d ≤ y := sd.ins_lt_emb_iff.mp huv
    rw [sd.stepRel_ins_emb hdy] at h4; omega
  · -- ins i, ins j
    have hij : i < j := sd.ins_lt_ins_iff.mp huv
    rw [sd.stepRel_ins_ins] at h4
    rcases sd.classify_spec w with ⟨z, rfl⟩ | ⟨l, rfl⟩
    · have hdz : sd.d ≤ z := sd.ins_lt_emb_iff.mp hvw
      rw [sd.stepRel_ins_emb hdz] at h3
      exact h (sd.Y i) (sd.Y j) sd.c (sd.hY_mono hij) (sd.hY_hi j) ⟨h4, by omega⟩
    · have hjl : j < l := sd.ins_lt_ins_iff.mp hvw
      rw [sd.stepRel_ins_ins] at h3
      exact h (sd.Y i) (sd.Y j) (sd.Y l) (sd.hY_mono hij) (sd.hY_mono hjl) ⟨h4, h3⟩

/-- Helper lemma (pure respect + `No43`): no `a` strictly between `x` and `y` can have
`3 ≤ S.rel a w` when `S.rel x y = 4` and `2 ≤ S.rel y w`. -/
private lemma no_mid_rel3_of_42 {S : Pat 4} (hNo43 : No43 S)
    {x a y w : Fin S.size} (hxa : x < a) (hay : a < y) (hyw : y < w)
    (hxy : S.rel x y = 4) (hyw2 : 2 ≤ S.rel y w) (haw3 : 3 ≤ S.rel a w) : False := by
  have hay3 : 3 ≤ S.rel a y := by
    have := S.respect hay.le hyw.le; omega
  have hxa4 : S.rel x a = 4 := by
    have := S.respect hxa.le hay.le
    have := S.le_N x a
    omega
  exact hNo43 x a w hxa (lt_trans hay hyw) ⟨hxa4, haw3⟩

/-! #### 4b. `Q₄ ⊬ B₄ ⊕ •`: No Stage from `Q₄` Strictly Covers `B₄` Below the Top -/

private def NoB4Below (S : Pat 4) : Prop :=
  ∀ u v w : Fin S.size, u < v → v < w → w < S.top →
    ¬ (S.rel u v = 4 ∧ 2 ≤ S.rel v w ∧ 3 ≤ S.rel u w)

private def InvQ4 (S : Pat 4) : Prop :=
  TopNot4 S ∧ No43 S ∧ NoB4Below S

private lemma invQ4_Q4 : InvQ4 Q4 := by
  refine ⟨?_, ?_, ?_⟩
  · intro u hu; fin_cases u <;> simp [Q4, Pat.top] at hu ⊢
  · intro u v w huv hvw; fin_cases u <;> fin_cases v <;> fin_cases w <;>
      simp [Q4] at huv hvw ⊢
  · intro u v w huv hvw hwt; fin_cases u <;> fin_cases v <;> fin_cases w <;>
      simp [Q4, Pat.top] at huv hvw hwt ⊢

private lemma invQ4_step {S : Pat 4} (h : InvQ4 S) (sd : Pat.StepData S) :
    InvQ4 sd.apply := by
  rcases h with ⟨hTop, hNo43, hNoB4⟩
  refine ⟨topNot4_step hTop sd, no43_step hNo43 sd, ?_⟩
  intro u v w huv hvw hwtop ⟨h4, h2, h3⟩
  rw [sd.apply_top] at hwtop
  change sd.stepRel u v = 4 at h4
  change 2 ≤ sd.stepRel v w at h2
  change 3 ≤ sd.stepRel u w at h3
  have htop_le : sd.topVal ≤ 3 := by
    have := sd.topVal_le_k_sub; have := S.le_N sd.a sd.c; omega
  rcases sd.classify_spec u with ⟨x, rfl⟩ | ⟨i, rfl⟩ <;>
  rcases sd.classify_spec v with ⟨y, rfl⟩ | ⟨j, rfl⟩
  · -- emb x, emb y
    have hxy : x < y := sd.emb_lt_emb_iff.mp huv
    rw [sd.stepRel_emb_emb] at h4
    rcases sd.classify_spec w with ⟨z, rfl⟩ | ⟨l, rfl⟩
    · rw [sd.stepRel_emb_emb] at h2 h3
      exact hNoB4 x y z hxy (sd.emb_lt_emb_iff.mp hvw) (sd.emb_lt_emb_iff.mp hwtop) ⟨h4, h2, h3⟩
    · have hyd : y < sd.d := sd.emb_lt_ins_iff.mp hvw
      by_cases hya : y < sd.a
      · have hxa : x < sd.a := lt_trans hxy hya
        rw [sd.stepRel_emb_ins_lt hya] at h2
        rw [sd.stepRel_emb_ins_lt hxa] at h3
        exact hNoB4 x y (sd.Y l) hxy (lt_of_lt_of_le hya (sd.hY_lo l))
          (lt_of_lt_of_le (sd.hY_hi l) (S.le_top sd.c)) ⟨h4, h2, h3⟩
      · have hay : sd.a ≤ y := le_of_not_gt hya
        rw [sd.stepRel_emb_ins_ge hay hyd] at h2
        have had3 : 3 ≤ S.rel sd.a sd.d := by omega
        by_cases hxa : x < sd.a
        · rcases hay.eq_or_lt with rfl | hay_lt
          · exact hNo43 x sd.a sd.d hxy hyd ⟨h4, had3⟩
          · exact no_mid_rel3_of_42 hNo43 hxa hay_lt hyd h4 (by omega) had3
        · have hax : sd.a ≤ x := le_of_not_gt hxa
          have hxd : x < sd.d := lt_trans hxy hyd
          rw [sd.stepRel_emb_ins_ge hax hxd] at h3
          have := S.le_N sd.a sd.d
          have had4 : S.rel sd.a sd.d = 4 := by omega
          have hd_lt_top : sd.d < S.top := by
            rcases (S.le_top sd.d).eq_or_lt with hdt | hlt
            · rw [hdt] at had4
              have := hTop sd.a (lt_of_lt_of_le sd.hac (S.le_top sd.c)); omega
            · exact hlt
          exact hNoB4 x y sd.d hxy hyd hd_lt_top ⟨h4, by omega, by omega⟩
  · -- emb x, ins j
    have hxd : x < sd.d := sd.emb_lt_ins_iff.mp huv
    by_cases hxa : x < sd.a
    · rw [sd.stepRel_emb_ins_lt hxa] at h4
      have hxYj : x < sd.Y j := lt_of_lt_of_le hxa (sd.hY_lo j)
      rcases sd.classify_spec w with ⟨z, rfl⟩ | ⟨l, rfl⟩
      · have hdz : sd.d ≤ z := sd.ins_lt_emb_iff.mp hvw
        rw [sd.stepRel_ins_emb hdz] at h2
        have hac3 : 3 ≤ S.rel sd.a sd.c := by have := sd.topVal_le_k_sub; omega
        rcases (sd.hY_lo j).eq_or_lt with haYj | haYj
        · rw [← haYj] at h4
          exact hNo43 x sd.a sd.c hxa sd.hac ⟨h4, hac3⟩
        · exact no_mid_rel3_of_42 hNo43 hxa haYj (sd.hY_hi j) h4 (by omega) hac3
      · have hjl : j < l := sd.ins_lt_ins_iff.mp hvw
        rw [sd.stepRel_ins_ins] at h2
        rw [sd.stepRel_emb_ins_lt hxa] at h3
        exact hNoB4 x (sd.Y j) (sd.Y l) hxYj (sd.hY_mono hjl)
          (lt_of_lt_of_le (sd.hY_hi l) (S.le_top sd.c)) ⟨h4, h2, h3⟩
    · have hax : sd.a ≤ x := le_of_not_gt hxa
      rw [sd.stepRel_emb_ins_ge hax hxd] at h4
      have := S.le_N sd.a sd.d; omega
  · -- ins i, emb y
    have hdy : sd.d ≤ y := sd.ins_lt_emb_iff.mp huv
    rw [sd.stepRel_ins_emb hdy] at h4; omega
  · -- ins i, ins j
    have hij : i < j := sd.ins_lt_ins_iff.mp huv
    rw [sd.stepRel_ins_ins] at h4
    rcases sd.classify_spec w with ⟨z, rfl⟩ | ⟨l, rfl⟩
    · have hdz : sd.d ≤ z := sd.ins_lt_emb_iff.mp hvw
      rw [sd.stepRel_ins_emb hdz] at h2 h3
      have hac4 : S.rel sd.a sd.c = 4 := by
        have := sd.topVal_le_k_sub; have := S.le_N sd.a sd.c; omega
      have hc_lt_top : sd.c < S.top := by
        rcases (S.le_top sd.c).eq_or_lt with hct | hlt
        · rw [hct] at hac4
          have := hTop sd.a (lt_of_lt_of_le sd.hac (S.le_top sd.c)); omega
        · exact hlt
      exact hNoB4 (sd.Y i) (sd.Y j) sd.c (sd.hY_mono hij) (sd.hY_hi j) hc_lt_top
        ⟨h4, by omega, by omega⟩
    · have hjl : j < l := sd.ins_lt_ins_iff.mp hvw
      rw [sd.stepRel_ins_ins] at h2 h3
      exact hNoB4 (sd.Y i) (sd.Y j) (sd.Y l) (sd.hY_mono hij) (sd.hY_mono hjl)
        (lt_of_lt_of_le (sd.hY_hi l) (S.le_top sd.c)) ⟨h4, h2, h3⟩

/-- **Main Theorem 4a (`Q₄ ⊬ B₄ ⊕ •` under `R, T⁺`).** -/
theorem Q4_not_strict_B4 {S : Pat 4} (hS : Pat.Stage Q4 S) : ¬ Pat.StrictCovered B4 S := by
  have hInv : InvQ4 S := by
    induction hS with
    | refl => exact invQ4_Q4
    | step _ sd ih => exact invQ4_step ih sd
  rintro ⟨f, hmono, hbelow, hrel⟩
  have h01 : f ⟨0, by decide⟩ < f ⟨1, by decide⟩ := hmono (by decide)
  have h12 : f ⟨1, by decide⟩ < f ⟨2, by decide⟩ := hmono (by decide)
  have h2t : f ⟨2, by decide⟩ < S.top := hbelow ⟨2, by decide⟩
  have hr01 : S.rel (f ⟨0, by decide⟩) (f ⟨1, by decide⟩) = 4 := by
    have h1 := hrel (i := ⟨0, by decide⟩) (j := ⟨1, by decide⟩) (by decide)
    have h2 := S.le_N (f ⟨0, by decide⟩) (f ⟨1, by decide⟩)
    change 4 ≤ _ at h1; omega
  have hr12 : 2 ≤ S.rel (f ⟨1, by decide⟩) (f ⟨2, by decide⟩) := by
    simpa [B4] using hrel (i := ⟨1, by decide⟩) (j := ⟨2, by decide⟩) (by decide)
  have hr02 : 3 ≤ S.rel (f ⟨0, by decide⟩) (f ⟨2, by decide⟩) := by
    simpa [B4] using hrel (i := ⟨0, by decide⟩) (j := ⟨2, by decide⟩) (by decide)
  exact hInv.2.2 _ _ _ h01 h12 h2t ⟨hr01, hr12, hr02⟩

/-! #### 4c. `B₄ ⊬ Q₄`: No Stage from `B₄` Covers `Q₄` -/

private def AboveA0Lt3 (S : Pat 4) (a₀ : Fin S.size) : Prop :=
  ∀ x : Fin S.size, a₀ < x → x < S.top → S.rel x S.top < 3

private def UniqB4 (S : Pat 4) (a₀ : Fin S.size) : Prop :=
  ∀ u v w : Fin S.size, u < v → v < w →
    S.rel u v = 4 → 2 ≤ S.rel v w → 3 ≤ S.rel u w → u = a₀ ∧ w = S.top

private def InvA (S : Pat 4) (a₀ : Fin S.size) : Prop :=
  ∀ u v w : Fin S.size, u < v → v ≤ a₀ → v ≤ w →
    S.rel u w = 4 → 2 ≤ S.rel v w → S.rel v a₀ < 3

private def InvB4At (S : Pat 4) (a₀ : Fin S.size) : Prop :=
  TopNot4 S ∧ No43 S ∧ AboveA0Lt3 S a₀ ∧ UniqB4 S a₀ ∧ InvA S a₀

private def InvB4 (S : Pat 4) : Prop := ∃ a₀ : Fin S.size, InvB4At S a₀

private lemma invB4_B4 : InvB4 B4 := by
  refine ⟨⟨0, by decide⟩, ?_, ?_, ?_, ?_, ?_⟩
  · intro u hu; fin_cases u <;> simp [B4, Pat.top] at hu ⊢
  · intro u v w huv hvw; fin_cases u <;> fin_cases v <;> fin_cases w <;>
      simp [B4] at huv hvw ⊢
  · intro x hx hxt; fin_cases x <;> simp [B4, Pat.top] at hx hxt ⊢
  · intro u v w huv hvw; fin_cases u <;> fin_cases v <;> fin_cases w <;>
      simp [B4, Pat.top] at huv hvw ⊢
  · intro u v w huv hva; fin_cases u <;> fin_cases v <;>
      simp [B4] at huv hva ⊢

private lemma aboveA0Lt3_step {S : Pat 4} {a₀ : Fin S.size}
    (hTop : TopNot4 S) (hAb : AboveA0Lt3 S a₀) (sd : Pat.StepData S) :
    AboveA0Lt3 sd.apply (sd.emb a₀) := by
  intro p hp hptop
  rw [sd.apply_top] at hptop ⊢
  change sd.stepRel p (sd.emb S.top) < 3
  rcases sd.classify_spec p with ⟨x, rfl⟩ | ⟨i, rfl⟩
  · rw [sd.stepRel_emb_emb]
    exact hAb x (sd.emb_lt_emb_iff.mp hp) (sd.emb_lt_emb_iff.mp hptop)
  · have ha0d : a₀ < sd.d := sd.emb_lt_ins_iff.mp hp
    have hdt : sd.d ≤ S.top := S.le_top sd.d
    rw [sd.stepRel_ins_emb hdt]
    rcases hdt.eq_or_lt with hdeq | hdlt
    · have had_lt : sd.a < sd.d := lt_of_lt_of_le sd.hac (hdeq ▸ S.le_top sd.c)
      have h1 := sd.topVal_le_h_sub had_lt
      have h2 := hTop sd.a (hdeq ▸ had_lt)
      rw [hdeq] at h1
      omega
    · have h3 := hAb sd.d ha0d hdlt
      omega

private lemma uniqB4_step {S : Pat 4} {a₀ : Fin S.size}
    (hTop : TopNot4 S) (hNo43 : No43 S) (hAb : AboveA0Lt3 S a₀) (hUniq : UniqB4 S a₀)
    (sd : Pat.StepData S) :
    UniqB4 sd.apply (sd.emb a₀) := by
  intro u v w huv hvw h4 h2 h3
  rw [sd.apply_top]
  change sd.stepRel u v = 4 at h4
  change 2 ≤ sd.stepRel v w at h2
  change 3 ≤ sd.stepRel u w at h3
  have htop_le : sd.topVal ≤ 3 := by
    have := sd.topVal_le_k_sub; have := S.le_N sd.a sd.c; omega
  rcases sd.classify_spec u with ⟨x, rfl⟩ | ⟨i, rfl⟩ <;>
  rcases sd.classify_spec v with ⟨y, rfl⟩ | ⟨j, rfl⟩
  · -- emb x, emb y
    have hxy : x < y := sd.emb_lt_emb_iff.mp huv
    rw [sd.stepRel_emb_emb] at h4
    rcases sd.classify_spec w with ⟨z, rfl⟩ | ⟨l, rfl⟩
    · rw [sd.stepRel_emb_emb] at h2 h3
      obtain ⟨rfl, rfl⟩ := hUniq x y z hxy (sd.emb_lt_emb_iff.mp hvw) h4 h2 h3
      exact ⟨rfl, rfl⟩
    · have hyd : y < sd.d := sd.emb_lt_ins_iff.mp hvw
      by_cases hya : y < sd.a
      · have hxa : x < sd.a := lt_trans hxy hya
        rw [sd.stepRel_emb_ins_lt hya] at h2
        rw [sd.stepRel_emb_ins_lt hxa] at h3
        obtain ⟨_, hYtop⟩ := hUniq x y (sd.Y l) hxy (lt_of_lt_of_le hya (sd.hY_lo l)) h4 h2 h3
        exact absurd (lt_of_lt_of_le (sd.hY_hi l) (S.le_top sd.c)) (by rw [hYtop]; exact lt_irrefl _)
      · have hay : sd.a ≤ y := le_of_not_gt hya
        rw [sd.stepRel_emb_ins_ge hay hyd] at h2
        have had3 : 3 ≤ S.rel sd.a sd.d := by omega
        by_cases hxa : x < sd.a
        · rcases hay.eq_or_lt with rfl | hay_lt
          · exact absurd ⟨h4, had3⟩ (hNo43 x sd.a sd.d hxy hyd)
          · exact absurd (no_mid_rel3_of_42 hNo43 hxa hay_lt hyd h4 (by omega) had3) id
        · have hax : sd.a ≤ x := le_of_not_gt hxa
          have hxd : x < sd.d := lt_trans hxy hyd
          rw [sd.stepRel_emb_ins_ge hax hxd] at h3
          have had4 : S.rel sd.a sd.d = 4 := by have := S.le_N sd.a sd.d; omega
          obtain ⟨_, hdtop⟩ := hUniq x y sd.d hxy hyd h4 (by omega) (by omega)
          rw [hdtop] at had4
          have := hTop sd.a (lt_of_lt_of_le sd.hac (S.le_top sd.c))
          omega
  · -- emb x, ins j
    have hxd : x < sd.d := sd.emb_lt_ins_iff.mp huv
    by_cases hxa : x < sd.a
    · rw [sd.stepRel_emb_ins_lt hxa] at h4
      have hxYj : x < sd.Y j := lt_of_lt_of_le hxa (sd.hY_lo j)
      rcases sd.classify_spec w with ⟨z, rfl⟩ | ⟨l, rfl⟩
      · have hdz : sd.d ≤ z := sd.ins_lt_emb_iff.mp hvw
        rw [sd.stepRel_ins_emb hdz] at h2
        have hac3 : 3 ≤ S.rel sd.a sd.c := by have := sd.topVal_le_k_sub; omega
        rcases (sd.hY_lo j).eq_or_lt with haYj | haYj
        · rw [← haYj] at h4
          exact absurd ⟨h4, hac3⟩ (hNo43 x sd.a sd.c hxa sd.hac)
        · exact absurd (no_mid_rel3_of_42 hNo43 hxa haYj (sd.hY_hi j) h4 (by omega) hac3) id
      · have hjl : j < l := sd.ins_lt_ins_iff.mp hvw
        rw [sd.stepRel_ins_ins] at h2
        rw [sd.stepRel_emb_ins_lt hxa] at h3
        obtain ⟨_, hYtop⟩ := hUniq x (sd.Y j) (sd.Y l) hxYj (sd.hY_mono hjl) h4 h2 h3
        exact absurd (lt_of_lt_of_le (sd.hY_hi l) (S.le_top sd.c)) (by rw [hYtop]; exact lt_irrefl _)
    · have hax : sd.a ≤ x := le_of_not_gt hxa
      rw [sd.stepRel_emb_ins_ge hax hxd] at h4
      have := S.le_N sd.a sd.d; omega
  · -- ins i, emb y
    have hdy : sd.d ≤ y := sd.ins_lt_emb_iff.mp huv
    rw [sd.stepRel_ins_emb hdy] at h4; omega
  · -- ins i, ins j
    have hij : i < j := sd.ins_lt_ins_iff.mp huv
    rw [sd.stepRel_ins_ins] at h4
    rcases sd.classify_spec w with ⟨z, rfl⟩ | ⟨l, rfl⟩
    · have hdz : sd.d ≤ z := sd.ins_lt_emb_iff.mp hvw
      rw [sd.stepRel_ins_emb hdz] at h2 h3
      have hac4 : S.rel sd.a sd.c = 4 := by
        have := sd.topVal_le_k_sub; have := S.le_N sd.a sd.c; omega
      obtain ⟨_, hctop⟩ := hUniq (sd.Y i) (sd.Y j) sd.c (sd.hY_mono hij) (sd.hY_hi j) h4 (by omega) (by omega)
      rw [hctop] at hac4
      have := hTop sd.a (lt_of_lt_of_le sd.hac (S.le_top sd.c))
      omega
    · have hjl : j < l := sd.ins_lt_ins_iff.mp hvw
      rw [sd.stepRel_ins_ins] at h2 h3
      obtain ⟨_, hYtop⟩ := hUniq (sd.Y i) (sd.Y j) (sd.Y l) (sd.hY_mono hij) (sd.hY_mono hjl) h4 h2 h3
      exact absurd (lt_of_lt_of_le (sd.hY_hi l) (S.le_top sd.c)) (by rw [hYtop]; exact lt_irrefl _)

private lemma ins_rel3_forces_eq_a {S : Pat 4} (hNo43 : No43 S) (sd : Pat.StepData S)
    {j : Fin sd.q} {z : Fin S.size} (hdz : sd.d ≤ z) (h3 : 3 ≤ sd.stepRel (sd.ins j) (sd.emb z)) :
    sd.d = sd.a ∧ sd.Y j = sd.a ∧ 3 ≤ S.rel sd.a z := by
  rw [sd.stepRel_ins_emb hdz] at h3
  have hda : sd.d = sd.a := by
    by_contra hne
    have had_lt : sd.a < sd.d := lt_of_le_of_ne sd.had (Ne.symm hne)
    have h1 := sd.topVal_le_h_sub had_lt
    have h2 := S.le_N sd.a sd.d
    omega
  have hac4 : S.rel sd.a sd.c = 4 := by
    have := sd.topVal_le_k_sub; have := S.le_N sd.a sd.c; omega
  have hYj_eq : sd.Y j = sd.a := by
    rcases (sd.hY_lo j).eq_or_lt with h | hlt
    · exact h.symm
    · have haYj4 : S.rel sd.a (sd.Y j) = 4 := by
        have := S.respect hlt.le (sd.hY_hi j).le
        have := S.le_N sd.a (sd.Y j)
        omega
      exact absurd ⟨haYj4, by omega⟩ (hNo43 sd.a (sd.Y j) sd.c hlt (sd.hY_hi j))
  refine ⟨hda, hYj_eq, ?_⟩
  rw [← hda]; omega

private lemma invA_step {S : Pat 4} {a₀ : Fin S.size}
    (hNo43 : No43 S) (hInvA : InvA S a₀) (sd : Pat.StepData S) :
    InvA sd.apply (sd.emb a₀) := by
  intro u v w huv hva0 hvw h4 h2
  by_contra hge
  have h3 : 3 ≤ sd.stepRel v (sd.emb a₀) := Nat.le_of_not_lt hge
  change sd.stepRel u w = 4 at h4
  change 2 ≤ sd.stepRel v w at h2
  have htop_le : sd.topVal ≤ 3 := by
    have := sd.topVal_le_k_sub; have := S.le_N sd.a sd.c; omega
  rcases sd.classify_spec u with ⟨x, rfl⟩ | ⟨i, rfl⟩ <;>
  rcases sd.classify_spec w with ⟨y, rfl⟩ | ⟨l, rfl⟩
  · -- Case 1: u = emb x, w = emb y
    rw [sd.stepRel_emb_emb] at h4
    rcases sd.classify_spec v with ⟨q, rfl⟩ | ⟨j, rfl⟩
    · rw [sd.stepRel_emb_emb] at h2 h3
      have := hInvA x q y (sd.emb_lt_emb_iff.mp huv) (sd.emb_le_emb_iff.mp hva0)
        (sd.emb_le_emb_iff.mp hvw) h4 h2
      omega
    · have hxd : x < sd.d := sd.emb_lt_ins_iff.mp huv
      have hda0 : sd.d ≤ a₀ := sd.ins_lt_emb_iff.mp (lt_of_le_of_ne hva0 (sd.emb_ne_ins a₀ j).symm)
      have hdy : sd.d ≤ y := sd.ins_lt_emb_iff.mp (lt_of_le_of_ne hvw (sd.emb_ne_ins y j).symm)
      obtain ⟨hda, hYj, haa0⟩ := ins_rel3_forces_eq_a hNo43 sd hda0 h3
      rw [sd.stepRel_ins_emb hdy] at h2
      rw [hda] at hxd hda0 hdy h2
      have := hInvA x sd.a y hxd hda0 hdy h4 (by omega)
      omega
  · -- Case 2: u = emb x, w = ins l
    have hxd : x < sd.d := sd.emb_lt_ins_iff.mp (lt_of_lt_of_le huv hvw)
    by_cases hxa : x < sd.a
    · rw [sd.stepRel_emb_ins_lt hxa] at h4
      rcases sd.classify_spec v with ⟨q, rfl⟩ | ⟨j, rfl⟩
      · have hxq : x < q := sd.emb_lt_emb_iff.mp huv
        have hqa0 : q ≤ a₀ := sd.emb_le_emb_iff.mp hva0
        have hqd : q < sd.d := sd.emb_lt_ins_iff.mp (lt_of_le_of_ne hvw (sd.emb_ne_ins q l))
        rw [sd.stepRel_emb_emb] at h3
        by_cases hqa : q < sd.a
        · rw [sd.stepRel_emb_ins_lt hqa] at h2
          have := hInvA x q (sd.Y l) hxq hqa0 (le_trans hqa.le (sd.hY_lo l)) h4 h2
          omega
        · have haq : sd.a ≤ q := le_of_not_gt hqa
          rw [sd.stepRel_emb_ins_ge haq hqd] at h2
          have haq3 : 3 ≤ S.rel sd.a q := by
            have := S.respect haq hqd.le; omega
          have haa03 : 3 ≤ S.rel sd.a a₀ := by
            have := S.trans haq hqa0; omega
          have := hInvA x sd.a (sd.Y l) hxa (le_trans haq hqa0) (sd.hY_lo l) h4 (by omega)
          omega
      · have hda0 : sd.d ≤ a₀ := sd.ins_lt_emb_iff.mp (lt_of_le_of_ne hva0 (sd.emb_ne_ins a₀ j).symm)
        obtain ⟨hda, hYj, haa0⟩ := ins_rel3_forces_eq_a hNo43 sd hda0 h3
        rw [sd.stepRel_ins_ins, hYj] at h2
        rw [hda] at hda0
        have := hInvA x sd.a (sd.Y l) hxa hda0 (sd.hY_lo l) h4 h2
        omega
    · have hax : sd.a ≤ x := le_of_not_gt hxa
      rw [sd.stepRel_emb_ins_ge hax hxd] at h4
      have := S.le_N sd.a sd.d; omega
  · -- Case 3: u = ins i, w = emb y (impossible since rel' ≤ topVal ≤ 3)
    have hdy : sd.d ≤ y := sd.ins_lt_emb_iff.mp (lt_of_lt_of_le huv hvw)
    rw [sd.stepRel_ins_emb hdy] at h4; omega
  · -- Case 4: u = ins i, w = ins l
    rcases sd.classify_spec v with ⟨q, rfl⟩ | ⟨j, rfl⟩
    · have hdq : sd.d ≤ q := sd.ins_lt_emb_iff.mp huv
      have hqd : q < sd.d := sd.emb_lt_ins_iff.mp (lt_of_le_of_ne hvw (sd.emb_ne_ins q l))
      exact absurd (lt_of_le_of_lt hdq hqd) (lt_irrefl _)
    · have hij : i < j := sd.ins_lt_ins_iff.mp huv
      have hda0 : sd.d ≤ a₀ := sd.ins_lt_emb_iff.mp (lt_of_le_of_ne hva0 (sd.emb_ne_ins a₀ j).symm)
      obtain ⟨_, hYj, _⟩ := ins_rel3_forces_eq_a hNo43 sd hda0 h3
      have hYi_lt : sd.Y i < sd.a := hYj ▸ sd.hY_mono hij
      exact absurd (sd.hY_lo i) (not_le.mpr hYi_lt)

private lemma invB4_step {S : Pat 4} (h : InvB4 S) (sd : Pat.StepData S) :
    InvB4 sd.apply := by
  rcases h with ⟨a₀, hTop, hNo43, hAb, hUniq, hInvA⟩
  exact ⟨sd.emb a₀, topNot4_step hTop sd, no43_step hNo43 sd,
    aboveA0Lt3_step hTop hAb sd, uniqB4_step hTop hNo43 hAb hUniq sd,
    invA_step hNo43 hInvA sd⟩

/-- **Main Theorem 4b (`B₄ ⊬ Q₄` under `R, T⁺`).** -/
theorem B4_not_covers_Q4 {S : Pat 4} (hS : Pat.Stage B4 S) : ¬ Pat.Covered Q4 S := by
  have hInv : InvB4 S := by
    induction hS with
    | refl => exact invB4_B4
    | step _ sd ih => exact invB4_step ih sd
  rcases hInv with ⟨a₀, _, _, _, hUniq, hInvA⟩
  rintro ⟨f, hmono, hrel⟩
  have h01 : f ⟨0, by decide⟩ < f ⟨1, by decide⟩ := hmono (by decide)
  have h12 : f ⟨1, by decide⟩ < f ⟨2, by decide⟩ := hmono (by decide)
  have h24 : f ⟨2, by decide⟩ < f ⟨4, by decide⟩ := hmono (by decide)
  have h13 : f ⟨1, by decide⟩ < f ⟨3, by decide⟩ := hmono (by decide)
  have hr12 : S.rel (f ⟨1, by decide⟩) (f ⟨2, by decide⟩) = 4 := by
    have h1 := hrel (i := ⟨1, by decide⟩) (j := ⟨2, by decide⟩) (by decide)
    have h2 := S.le_N (f ⟨1, by decide⟩) (f ⟨2, by decide⟩)
    change 4 ≤ _ at h1; omega
  have hr24 : 2 ≤ S.rel (f ⟨2, by decide⟩) (f ⟨4, by decide⟩) := by
    simpa [Q4] using hrel (i := ⟨2, by decide⟩) (j := ⟨4, by decide⟩) (by decide)
  have hr14 : 3 ≤ S.rel (f ⟨1, by decide⟩) (f ⟨4, by decide⟩) := by
    simpa [Q4] using hrel (i := ⟨1, by decide⟩) (j := ⟨4, by decide⟩) (by decide)
  obtain ⟨hf1, _⟩ := hUniq _ _ _ h12 h24 hr12 hr24 hr14
  have hr03 : S.rel (f ⟨0, by decide⟩) (f ⟨3, by decide⟩) = 4 := by
    have h1 := hrel (i := ⟨0, by decide⟩) (j := ⟨3, by decide⟩) (by decide)
    have h2 := S.le_N (f ⟨0, by decide⟩) (f ⟨3, by decide⟩)
    change 4 ≤ _ at h1; omega
  have hr13 : 2 ≤ S.rel (f ⟨1, by decide⟩) (f ⟨3, by decide⟩) := by
    simpa [Q4] using hrel (i := ⟨1, by decide⟩) (j := ⟨3, by decide⟩) (by decide)
  have hlt := hInvA _ _ _ h01 hf1.le h13.le hr03 hr13
  rw [hf1, S.refl a₀] at hlt
  omega

end SyntacticC4

#print axioms limit_source_reflection_general
#print axioms limit_source_reflection_rowOne
#print axioms limit_source_reflection_rowTwo
#print axioms limit_source_reflection_rowThree_tower
#print axioms hasCoverTop_Q_iff_B
#print axioms canonicalValue_Q_eq_B
#print axioms Q4_covers_B4
#print axioms Q4_not_strict_B4
#print axioms B4_not_covers_Q4

end LogicUnity.CrossRepo.GeminiPatOrdHigherLSR
