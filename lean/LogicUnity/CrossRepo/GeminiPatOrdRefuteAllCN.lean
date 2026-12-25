import LogicUnity.CrossRepo.RoadPatMatRefl
import LogicUnity.CrossRepo.RnGeneralCoreHierarchy
import LogicUnity.CrossRepo.GeminiPatOrdLimitThreeAdditive

/-!
# Row 35 (`pattern-order`, §8): Uniform All-Order `CofChain` Elimination and Refutation of `C_N` for All `N ≥ 3`

Resolves the open all-order question from `2026-12-25-0642-gemini-patord-higher-lsr.md`:
1. **Automatic `CofChain` Elimination at Every Order `r ≥ 0` (`cofChain_of_tower`, `limit_source_reflection_tower`)**:
   A finite descending reflection tower of `⌊r/2⌋ + 2` points with edges `r+1, r-1, r-3, …`
   discharges `CofChain R r (t 1) (t 0)` automatically in every pure or additive presentation
   `presents A b R`, yielding all-order Limit-Source Reflection for all `r ≥ 0` and `m ≥ r + 3`
   with no `CofChain` hypothesis.
2. **All-Order Respect Law (`row_respect_pred`)**:
   In every presentation `presents A b R`, `x ≤ y ≤ z ∧ R (k + 1) x z ∧ R k y z → R (k + 1) x y`
   for every `k ≥ 0`.
3. **Uniform Finite Pattern Pair `(Q_N, B_N)` for Every `N ≥ 3`**:
   With `t = (N - 3) / 2`, `B_N` has `t + 3` points and `Q_N` has `t + 5` points.
   - `hasCoverTop_QN_iff_BN`: for all `3 ≤ N ≤ m` and every presentation `presents A b R`,
     `HasCoverTop R m (patternQ N m) γ ↔ HasCoverTop R m (patternB N m) γ`.
   - `canonicalValue_QN_eq_BN`: for all `3 ≤ N ≤ m`,
     `canonicalValue m (patternQ N m) = canonicalValue m (patternB N m)`.
4. **Uniform Syntactic Refutation of `C_N` under `(D, W, R, T⁺)` for Every `N ≥ 3`**:
   - `QN_covers_BN`: `Pat.Covered (BPat N) (QPat N)`.
   - `QN_not_strict_BN`: `∀ S, Pat.Stage (QPat N) S → ¬ Pat.StrictCovered (BPat N) S`.
   - `BN_not_covers_QN`: `∀ S, Pat.Stage (BPat N) S → ¬ Pat.Covered (QPat N) S`.
-/

namespace LogicUnity.CrossRepo.GeminiPatOrdRefuteAllCN

open Classical OriginalProblems.Patterns Ordinal Proofs.N27
open Proofs.N61 hiding push
open LogicUnity.CrossRepo.RnFirstPairWitness (push)

private abbrev O := Ordinal.{0}
private abbrev PatMatrix := OriginalProblems.Patterns.Matrix

/-! ### 1. Limit Closure, `CofChain`, and All-Order Tower Elimination -/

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

/-- **All-Order Respect Law (`row_respect_pred`)**:
In any pure or additive presentation `presents A b R`, for every `k ≥ 0`,
if `x ≤ y ≤ z`, `R (k + 1) x z`, and `R k y z`, then `R (k + 1) x y`. -/
theorem row_respect_pred {R : Rows} {A : ℕ → Prop} {b : Bool}
    (hR : presents A b R) {k : ℕ} (hAk1 : A (k + 1)) (hAk : 1 ≤ k → A k)
    {x y z : O} (hxy : x ≤ y) (hyz : y ≤ z) (hxz : R (k + 1) x z) (hyzk : R k y z) :
    R (k + 1) x y := by
  have Hxz := (hR.2 (k + 1) (by omega) hAk1 x z).1 hxz
  refine (hR.2 (k + 1) (by omega) hAk1 x y).2 ⟨hxy, fun bs hbs n p hs v hv => ?_⟩
  rcases bs with _ | ⟨k₁, rest⟩
  · simp [sigma]
  · have hrest_len : rest.length ≤ k := by simp at hbs; omega
    have hs1 : p.inScope (rest.sum + (k₁ + n)) := by
      have : rest.sum + (k₁ + n) = (k₁ :: rest).sum + n := by simp; omega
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
      have hz1 : sigma R A b z p rest (push k₁ w₁ v) :=
        (sigma_equiv_of_row_or_zero hR hAk hyzk hrest_len hs1 hpw₁y).1 hy1
      exact (Hxz.2 rest (by omega) (k₁ + n) p hs1 (push k₁ w₁ v) hpw₁x).2 hz1
    · rintro ⟨w₁, hw₁, hnot⟩
      have hpw₁y : ∀ i < k₁ + n, push k₁ w₁ v i < y := fun i hi => by
        unfold push; split
        · exact hw₁ _
        · exact (hv _ (by omega)).trans_le hxy
      have hz : sigma R A b z p (k₁ :: rest) v := by
        refine ⟨w₁, fun j => (hw₁ j).trans_le hyz, fun hz1 => hnot ?_⟩
        exact (sigma_equiv_of_row_or_zero hR hAk hyzk hrest_len hs1 hpw₁y).2 hz1
      exact (Hxz.2 (k₁ :: rest) hbs n p hs v hv).2 hz

/-- Hereditary cofinal chain of depth `r` inside `L` starting at `δ`. -/
def CofChain (R : Rows) : ℕ → O → O → Prop
  | 0, _, _ => True
  | 1, L, δ => ∀ δ' < L, δ < δ' → R 1 δ δ'
  | r + 2, L, δ => ∀ q' < L, ∃ δ' < L, q' < δ' ∧ R (r + 2) δ δ' ∧ CofChain R r L δ'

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
          have hw0 : w r = δ' := by rw [hw r le_rfl]; simp [push]
          have hw1 : w (r + 1) = q' := by rw [hw (r + 1) (by omega)]; simp [push]
          have hw2 : w (r + 2) = v 0 := by rw [hw (r + 2) (by omega)]; simp [push]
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
          have hw0 : w r = δ' := by rw [hw r le_rfl]; simp [push]
          have hw1 : w (r + 1) = q' := by rw [hw (r + 1) (by omega)]; simp [push]
          have hw2 : w (r + 2) = v 0 := by rw [hw (r + 2) (by omega)]; simp [push]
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

private def step1Mat (m r : ℕ) : PatMatrix :=
  conjWithParity r (.conj (.neg (.le r (r + 1))) (.row m (r + 2) r)) (cofMat r)

private lemma step1Mat_inScope (m r : ℕ) : (step1Mat m r).inScope (r + 3) := by
  unfold step1Mat
  apply conjWithParity_inScope
  · simp only [OriginalProblems.Patterns.Matrix.inScope]; omega
  · exact cofMat_inScope r (r + 3) (by omega)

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

/-- **Main Theorem 1 (All-Order Automatic `CofChain` Elimination from a Finite Descending Tower)**:
For every `r ≥ 0`, a strictly increasing tower `t : Fin (r / 2 + 2) → O` with `0 < t 0` and
`R (r + 1 - 2 * s) (t s) (t (s + 1))` for all `s < r / 2 + 1` automatically discharges
`CofChain R r (t 1) (t 0)` in every presentation `presents A b R`. -/
theorem cofChain_of_tower {R : Rows} {A : ℕ → Prop} {b : Bool}
    (hR : presents A b R) :
    ∀ (r : ℕ) (_ : ∀ j, 1 ≤ j → j ≤ r + 1 → A j)
      (t : Fin (r / 2 + 2) → O) (_ : StrictMono t) (_ : 0 < t ⟨0, by omega⟩)
      (_ : ∀ (s : ℕ) (hs : s < r / 2 + 1),
        R (r + 1 - 2 * s) (t ⟨s, by omega⟩) (t ⟨s + 1, by omega⟩)),
      CofChain R r (t ⟨1, by omega⟩) (t ⟨0, by omega⟩)
  | 0, _, _, _, _, _ => trivial
  | 1, hA, t, _, _, htower => by
    have hA1 : A 1 := hA 1 le_rfl (by omega)
    have hA2 : A 2 := hA 2 (by omega) (by omega)
    have hR2 : R 2 (t ⟨0, by omega⟩) (t ⟨1, by omega⟩) := htower 0 (by omega)
    have hR1 : R 1 (t ⟨0, by omega⟩) (t ⟨1, by omega⟩) :=
      presented_row_down hR hA1 hA2 (by decide) hR2
    exact fun δ' hδ' hlt => rowOne_between hR hA1 hlt.le hδ'.le hR1
  | r + 2, hA, t, hsm, hpos, htower => by
    have hAr : ∀ j, 1 ≤ j → j ≤ r + 1 → A j := fun j hj1 hjr => hA j hj1 (by omega)
    have hAr_only : ∀ j, 1 ≤ j → j ≤ r → A j := fun j hj1 hjr => hA j hj1 (by omega)
    have hAr1 : A (r + 1) := hA (r + 1) (by omega) (by omega)
    have hAr2 : A (r + 2) := hA (r + 2) (by omega) (by omega)
    have hAr3 : A (r + 3) := hA (r + 3) (by omega) (by omega)
    have h01 : t ⟨0, by omega⟩ < t ⟨1, by omega⟩ := hsm (Fin.mk_lt_mk.mpr (by omega))
    have h12 : t ⟨1, by omega⟩ < t ⟨2, by omega⟩ := hsm (Fin.mk_lt_mk.mpr (by omega))
    have h1pos : 0 < t ⟨1, by omega⟩ := hpos.trans h01
    have h2pos : 0 < t ⟨2, by omega⟩ := h1pos.trans h12
    have hR01_3 : R (r + 3) (t ⟨0, by omega⟩) (t ⟨1, by omega⟩) := by
      simpa using htower 0 (by omega)
    have hR01_2 : R (r + 2) (t ⟨0, by omega⟩) (t ⟨1, by omega⟩) :=
      presented_row_down hR hAr2 hAr3 (by omega) hR01_3
    have hR12_1 : R (r + 1) (t ⟨1, by omega⟩) (t ⟨2, by omega⟩) := by
      have h := htower 1 (by omega)
      have heq : r + 2 + 1 - 2 * 1 = r + 1 := by omega
      rwa [heq] at h
    let t' : Fin (r / 2 + 2) → O := fun i => t ⟨i.val + 1, by omega⟩
    have ht'_sm : StrictMono t' := fun i j hij =>
      hsm (Fin.mk_lt_mk.mpr (Nat.add_lt_add_right hij 1))
    have ht'_tower : ∀ (s : ℕ) (hs : s < r / 2 + 1),
        R (r + 1 - 2 * s) (t' ⟨s, by omega⟩) (t' ⟨s + 1, by omega⟩) := fun s hs => by
      have h := htower (s + 1) (by omega)
      have heq : r + 2 + 1 - 2 * (s + 1) = r + 1 - 2 * s := by omega
      rw [heq] at h
      exact h
    have hcof_sub : CofChain R r (t ⟨2, by omega⟩) (t ⟨1, by omega⟩) :=
      cofChain_of_tower hR r hAr t' ht'_sm h1pos ht'_tower
    intro q' hq'
    have hsat2 : sigma R A b (t ⟨2, by omega⟩) (step1Mat (r + 2) r) (List.replicate (r + 1) 1)
        (fun i => if i = 0 then q' else t ⟨0, by omega⟩) :=
      (sigma_step1Mat_iff h2pos hAr2 hAr_only q' (t ⟨0, by omega⟩)).2
        ⟨t ⟨1, by omega⟩, h12, hq', hR01_2, hcof_sub⟩
    have hs : (step1Mat (r + 2) r).inScope ((List.replicate (r + 1) 1).sum + 2) := by
      have : (List.replicate (r + 1) 1).sum + 2 = r + 3 := by simp
      rw [this]; exact step1Mat_inScope (r + 2) r
    have hsat1 : sigma R A b (t ⟨1, by omega⟩) (step1Mat (r + 2) r) (List.replicate (r + 1) 1)
        (fun i => if i = 0 then q' else t ⟨0, by omega⟩) :=
      (((hR.2 (r + 1) (by omega) hAr1 (t ⟨1, by omega⟩) (t ⟨2, by omega⟩)).1 hR12_1).2
        (List.replicate (r + 1) 1) (by simp) 2 (step1Mat (r + 2) r) hs
        (fun i => if i = 0 then q' else t ⟨0, by omega⟩)
        (fun i _ => by split_ifs <;> assumption)).2 hsat2
    exact (sigma_step1Mat_iff h1pos hAr2 hAr_only q' (t ⟨0, by omega⟩)).1 hsat1

/-- **Main Theorem 2 (All-Order Limit-Source Reflection from a Finite Tower, No `CofChain` Hypothesis)**:
In every pure or additive presentation `presents A b R`, for all `r ≥ 0` and `m ≥ r + 3`,
given `bnd < a₀ < t 0 < t 1 < … < t (r/2 + 1)` with `R m a₀ (t 0)` and the descending tower
`R (r + 1 - 2 * s) (t s) (t (s + 1))`, there exists `p₀` with `bnd < p₀ < a₀`, `R (r + 2) p₀ a₀`,
and cofinal `δ < d` with `R m p₀ δ ∧ R r δ d` below every `d` satisfying `R (r + 2) a₀ d`. -/
theorem limit_source_reflection_tower {R : Rows} {A : ℕ → Prop} {b : Bool}
    (hR : presents A b R) {r m : ℕ} (hm : r + 3 ≤ m)
    (hA : ∀ j, 1 ≤ j → j ≤ m → A j)
    {bnd a₀ : O} (hbnd : bnd < a₀)
    (t : Fin (r / 2 + 2) → O) (ht_sm : StrictMono t) (ha0t : a₀ < t ⟨0, by omega⟩)
    (hRm : R m a₀ (t ⟨0, by omega⟩))
    (htower : ∀ (s : ℕ) (hs : s < r / 2 + 1),
      R (r + 1 - 2 * s) (t ⟨s, by omega⟩) (t ⟨s + 1, by omega⟩)) :
    ∃ p₀, bnd < p₀ ∧ p₀ < a₀ ∧ R (r + 2) p₀ a₀ ∧
      (∀ d, R (r + 2) a₀ d → ∀ q < d, ∃ δ < d, q < δ ∧ R m p₀ δ ∧ R r δ d) := by
  have ht0pos : 0 < t ⟨0, by omega⟩ := ((zero_le : (0 : O) ≤ bnd).trans_lt hbnd).trans ha0t
  have h12 : t ⟨0, by omega⟩ < t ⟨1, by omega⟩ := ht_sm (by simp)
  have hR12 : R (r + 1) (t ⟨0, by omega⟩) (t ⟨1, by omega⟩) := by
    simpa using htower 0 (by omega)
  have hcof : CofChain R r (t ⟨1, by omega⟩) (t ⟨0, by omega⟩) :=
    cofChain_of_tower hR r (fun j hj1 hjr => hA j hj1 (by omega)) t ht_sm ht0pos htower
  obtain ⟨p₀, hbndp₀, hp₀a₀, _, hRr2, hup⟩ :=
    limit_source_reflection_general hR hm hA hbnd ha0t h12 hRm hR12 hcof
  refine ⟨p₀, hbndp₀, hp₀a₀, hRr2, fun d hRd q hq => ?_⟩
  have hdlim : ∀ q' < d, ∃ y < d, q' < y := fun q' hq' => by
    obtain ⟨δ', hδ'd, hq'δ', _, _⟩ := hup d hRd q' hq'
    exact ⟨δ', hδ'd, hq'δ'⟩
  obtain ⟨δ, hδd, hqδ, hRmδ, hcr⟩ := hup d hRd q hq
  exact ⟨δ, hδd, hqδ, hRmδ,
    cofChain_implies_row hR hdlim r (fun j hj1 hjr => hA j hj1 (by omega)) hδd hcr⟩

/-! ### 2. Uniform Order-`N` Finite Pattern Pair `(Q_N, B_N)` (`3 ≤ N ≤ m`): Exact Semantic Equality -/

/-- Tail length `t = (N - 3) / 2`: `0` for `N = 3, 4`; `1` for `N = 5, 6`; `2` for `N = 7, 8`; etc. -/
def tailLen (N : ℕ) : ℕ := (N - 3) / 2

def sizeB (N : ℕ) : ℕ := tailLen N + 3
def sizeQ (N : ℕ) : ℕ := tailLen N + 5

/-- Edge-weight function for `B_N` at order `m ≥ N` on `tailLen N + 3` points. -/
def valB (N m i j : ℕ) : ℕ :=
  if i = j then m
  else if i < j then
    if j = 1 then m
    else if j = 2 then if i = 0 then N - 1 else N - 2
    else N - 2 - 2 * (j - 2)
  else 0

/-- Edge-weight function for `Q_N` at order `m ≥ N` on `tailLen N + 5` points. -/
def valQ (N m i j : ℕ) : ℕ :=
  if i = j then m
  else if i < j then
    if (i = 0 ∧ j = 3) ∨ (i = 1 ∧ j = 2) then m
    else if j ≤ 4 then
      if i = 0 ∨ (i = 1 ∧ j = 4) then N - 1
      else if i = 3 ∧ j = 4 then N - 3
      else N - 2
    else N - 2 - 2 * (j - 4)
  else 0

lemma valB_le {N m : ℕ} (hNm : N ≤ m) (i j : ℕ) : valB N m i j ≤ m := by
  unfold valB; split_ifs <;> omega

lemma valB_refl (N m i : ℕ) : valB N m i i = m := by
  simp [valB]

lemma valB_trans {N m : ℕ} (hN : 3 ≤ N) (_hNm : N ≤ m) {i j k : ℕ}
    (hij : i ≤ j) (hjk : j ≤ k) :
    min (valB N m i j) (valB N m j k) ≤ valB N m i k := by
  rcases hij.eq_or_lt with rfl | hij'
  · rw [valB_refl]; exact min_le_right _ _
  rcases hjk.eq_or_lt with rfl | hjk'
  · rw [valB_refl]; exact min_le_left _ _
  have hik' : i < k := lt_trans hij' hjk'
  by_cases hk2 : k = 2
  · have hi0 : i = 0 := by omega
    have hj1 : j = 1 := by omega
    subst hi0; subst hj1; subst hk2
    simp [valB]; omega
  · have hk3 : 3 ≤ k := by omega
    have h1 : valB N m j k = N - 2 - 2 * (k - 2) := by
      unfold valB; split_ifs <;> omega
    have h2 : valB N m i k = N - 2 - 2 * (k - 2) := by
      unfold valB; split_ifs <;> omega
    rw [h1, h2]; exact min_le_right _ _

lemma valB_respect {N m : ℕ} (hN : 3 ≤ N) (hNm : N ≤ m) {i j k : ℕ}
    (hij : i ≤ j) (hjk : j ≤ k) :
    min (valB N m i k) (valB N m j k + 1) ≤ valB N m i j := by
  rcases hij.eq_or_lt with rfl | hij'
  · rw [valB_refl]; exact le_trans (min_le_left _ _) (valB_le hNm i k)
  rcases hjk.eq_or_lt with rfl | hjk'
  · exact min_le_left _ _
  have hik' : i < k := lt_trans hij' hjk'
  by_cases hk2 : k = 2
  · have hi0 : i = 0 := by omega
    have hj1 : j = 1 := by omega
    subst hi0; subst hj1; subst hk2
    simp [valB]; omega
  · have hk3 : 3 ≤ k := by omega
    have h1 : valB N m i k = N - 2 - 2 * (k - 2) := by
      unfold valB; split_ifs <;> omega
    have hle : N - 2 - 2 * (k - 2) ≤ valB N m i j := by
      unfold valB; split_ifs <;> omega
    exact le_trans (min_le_left _ _) (h1 ▸ hle)

lemma valQ_le {N m : ℕ} (hNm : N ≤ m) (i j : ℕ) : valQ N m i j ≤ m := by
  unfold valQ; split_ifs <;> omega

lemma valQ_refl (N m i : ℕ) : valQ N m i i = m := by
  simp [valQ]

lemma valQ_trans {N m : ℕ} (hN : 3 ≤ N) (hNm : N ≤ m) {i j k : ℕ}
    (hij : i ≤ j) (hjk : j ≤ k) :
    min (valQ N m i j) (valQ N m j k) ≤ valQ N m i k := by
  rcases hij.eq_or_lt with rfl | hij'
  · rw [valQ_refl]; exact min_le_right _ _
  rcases hjk.eq_or_lt with rfl | hjk'
  · rw [valQ_refl]; exact min_le_left _ _
  have hik' : i < k := lt_trans hij' hjk'
  by_cases hk4 : k ≤ 4
  · have hi4 : i < 4 := by omega
    have hj4 : j < 4 := by omega
    interval_cases i <;> interval_cases j <;> interval_cases k <;>
      simp [valQ] at * <;> omega
  · have hk5 : 5 ≤ k := by omega
    have h1 : valQ N m j k = N - 2 - 2 * (k - 4) := by
      unfold valQ; split_ifs <;> omega
    have h2 : valQ N m i k = N - 2 - 2 * (k - 4) := by
      unfold valQ; split_ifs <;> omega
    rw [h1, h2]; exact min_le_right _ _

lemma valQ_respect {N m : ℕ} (hN : 3 ≤ N) (hNm : N ≤ m) {i j k : ℕ}
    (hij : i ≤ j) (hjk : j ≤ k) :
    min (valQ N m i k) (valQ N m j k + 1) ≤ valQ N m i j := by
  rcases hij.eq_or_lt with rfl | hij'
  · rw [valQ_refl]; exact le_trans (min_le_left _ _) (valQ_le hNm i k)
  rcases hjk.eq_or_lt with rfl | hjk'
  · exact min_le_left _ _
  have hik' : i < k := lt_trans hij' hjk'
  by_cases hk4 : k ≤ 4
  · have hi4 : i < 4 := by omega
    have hj4 : j < 4 := by omega
    interval_cases i <;> interval_cases j <;> interval_cases k <;>
      simp [valQ] at * <;> omega
  · have hk5 : 5 ≤ k := by omega
    have h1 : valQ N m i k = N - 2 - 2 * (k - 4) := by
      unfold valQ; split_ifs <;> omega
    have hle : N - 2 - 2 * (k - 4) ≤ valQ N m i j := by
      unfold valQ; split_ifs <;> omega
    exact le_trans (min_le_left _ _) (h1 ▸ hle)

def idxBQ (i : ℕ) : ℕ :=
  if i = 0 then 1 else if i = 1 then 2 else i + 2

lemma idxBQ_strictMono {i j : ℕ} (h : i < j) : idxBQ i < idxBQ j := by
  unfold idxBQ; split_ifs <;> omega

lemma valB_le_valQ_idxBQ {N m i j : ℕ} :
    valB N m i j ≤ valQ N m (idxBQ i) (idxBQ j) := by
  by_cases hij : i = j
  · subst hij; simp [valB, valQ]
  by_cases hlt : i < j
  · by_cases hj1 : j = 1
    · have hi0 : i = 0 := by omega
      subst hi0; subst hj1; simp [valB, valQ, idxBQ]
    · by_cases hj2 : j = 2
      · subst hj2
        have hi2 : i = 0 ∨ i = 1 := by omega
        rcases hi2 with rfl | rfl <;> simp [valB, valQ, idxBQ]
      · have hj3 : 3 ≤ j := by omega
        have hB : valB N m i j = N - 2 - 2 * (j - 2) := by
          unfold valB; split_ifs; omega
        have hQ : valQ N m (idxBQ i) (idxBQ j) = N - 2 - 2 * (j - 2) := by
          have hij' : idxBQ i < idxBQ j := idxBQ_strictMono hlt
          have hj5 : idxBQ j = j + 2 := by unfold idxBQ; split_ifs <;> omega
          unfold valQ; split_ifs <;> omega
        omega
  · have hB : valB N m i j = 0 := by unfold valB; split_ifs; omega
    omega

private lemma pattern_of_valFn (m n : ℕ) (hn : 0 < n) (val : ℕ → ℕ → ℕ)
    (hrefl : ∀ i, val i i = m)
    (hzero : ∀ i j, j < i → val i j = 0)
    (htrans : ∀ {i j k}, i ≤ j → j ≤ k → min (val i j) (val j k) ≤ val i k)
    (hresp : ∀ {i j k}, i ≤ j → j ≤ k → min (val i k) (val j k + 1) ≤ val i j) :
    pattern m (encodeMatrix m n (fun k i j => decide (k ≤ val i j))) := by
  refine ⟨by rw [size_encodeMatrix]; exact hn, ?_⟩
  intro r hr x hx y hy z hz
  rw [size_encodeMatrix] at hx hy hz
  have h1r : 1 ≤ r + 1 := by omega
  have hrm : r + 1 ≤ m := by omega
  rw [rel_encodeMatrix m n _ h1r hrm hx hx,
      rel_encodeMatrix m n _ h1r hrm hx hy,
      rel_encodeMatrix m n _ h1r hrm hy hz,
      rel_encodeMatrix m n _ h1r hrm hx hz]
  simp only [decide_eq_true_eq]
  have hle_of_pos : ∀ {a b}, r + 1 ≤ val a b → a ≤ b := fun {a b} h => by
    by_contra hlt
    have := hzero a b (Nat.lt_of_not_ge hlt)
    omega
  rcases Nat.eq_or_lt_of_le (Nat.zero_le r) with rfl | hrpos
  · simp only [rel, ↓reduceIte]
    refine ⟨by rw [hrefl]; exact hrm, hle_of_pos, fun hxy hyz => ?_, fun hxy hyz hxz => ?_⟩
    · have := htrans (hle_of_pos hxy) (hle_of_pos hyz); omega
    · have := hresp hxy hyz; omega
  · rw [rel_encodeMatrix m n _ hrpos (by omega) hx hy,
        rel_encodeMatrix m n _ hrpos (by omega) hy hz]
    simp only [decide_eq_true_eq]
    have hle_r : ∀ {a b}, r ≤ val a b → a ≤ b := fun {a b} h => by
      by_contra hlt
      have := hzero a b (Nat.lt_of_not_ge hlt)
      omega
    refine ⟨by rw [hrefl]; exact hrm, fun h => by omega, fun hxy hyz => ?_, fun hxy hyz hxz => ?_⟩
    · have := htrans (hle_of_pos hxy) (hle_of_pos hyz); omega
    · have := hresp (hle_r hxy) (hle_r hyz); omega

def patternB (N m : ℕ) : ℕ :=
  encodeMatrix m (sizeB N) (fun k i j => decide (k ≤ valB N m i j))

def patternQ (N m : ℕ) : ℕ :=
  encodeMatrix m (sizeQ N) (fun k i j => decide (k ≤ valQ N m i j))

theorem patternB_valid {N m : ℕ} (hN : 3 ≤ N) (hNm : N ≤ m) :
    pattern m (patternB N m) :=
  pattern_of_valFn m (sizeB N) (by unfold sizeB; omega) (valB N m)
    (valB_refl N m) (fun i j h => by unfold valB; split_ifs <;> omega)
    (valB_trans hN hNm) (valB_respect hN hNm)

theorem patternQ_valid {N m : ℕ} (hN : 3 ≤ N) (hNm : N ≤ m) :
    pattern m (patternQ N m) :=
  pattern_of_valFn m (sizeQ N) (by unfold sizeQ; omega) (valQ N m)
    (valQ_refl N m) (fun i j h => by unfold valQ; split_ifs <;> omega)
    (valQ_trans hN hNm) (valQ_respect hN hNm)

def HasCoverTop (R : Rows) (m c : ℕ) (γ : O) : Prop :=
  ∃ f : Fin (size c) → O, covers R m c f ∧ IsGreatest (Set.range f) γ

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

private lemma top_eq_last {c : ℕ} {f : Fin (size c) → O} {γ : O} (hc : 0 < size c)
    (hsm : StrictMono f) (hgr : IsGreatest (Set.range f) γ) :
    f ⟨size c - 1, by omega⟩ = γ := by
  apply le_antisymm
  · exact hgr.2 ⟨_, rfl⟩
  · rcases hgr.1 with ⟨i, rfl⟩
    exact hsm.monotone (Fin.mk_le_mk.2 (by have := i.isLt; omega))

private lemma isGreatest_of_strictMono {n : ℕ} (hn : 0 < n) {f : Fin n → O} (hsm : StrictMono f) :
    IsGreatest (Set.range f) (f ⟨n - 1, by omega⟩) := by
  refine ⟨⟨⟨n - 1, by omega⟩, rfl⟩, ?_⟩
  rintro _ ⟨i, rfl⟩
  exact hsm.monotone (Fin.mk_le_mk.2 (by have := i.isLt; omega))

private lemma cov_rel_val {R : Rows} {m n : ℕ} {val : ℕ → ℕ → ℕ}
    {f : Fin (size (encodeMatrix m n (fun k i j => decide (k ≤ val i j)))) → O}
    (hcov : covers R m (encodeMatrix m n (fun k i j => decide (k ≤ val i j))) f)
    {k : ℕ} (hk1 : 1 ≤ k) (hkm : k ≤ m) {a b : ℕ} (ha : a < n) (hb : b < n)
    (hrel : k ≤ val a b) :
    R k (f ⟨a, by rw [size_encodeMatrix]; exact ha⟩)
        (f ⟨b, by rw [size_encodeMatrix]; exact hb⟩) :=
  hcov.2 k hkm ⟨a, by rw [size_encodeMatrix]; exact ha⟩
    ⟨b, by rw [size_encodeMatrix]; exact hb⟩
    ((rel_encodeMatrix m n _ hk1 hkm ha hb).2 (decide_eq_true hrel))

private lemma covers_of_val_check {R : Rows} {A : ℕ → Prop} {b : Bool}
    (hR : presents A b R) {m n : ℕ} {val : ℕ → ℕ → ℕ}
    {f : Fin (size (encodeMatrix m n (fun k i j => decide (k ≤ val i j)))) → O}
    (hsm : StrictMono f)
    (hcheck : ∀ k, 1 ≤ k → k ≤ m → ∀ (iv jv : ℕ) (hi : iv < n) (hj : jv < n),
      k ≤ val iv jv →
      R k (f ⟨iv, by rw [size_encodeMatrix]; exact hi⟩)
          (f ⟨jv, by rw [size_encodeMatrix]; exact hj⟩)) :
    covers R m (encodeMatrix m n (fun k i j => decide (k ≤ val i j))) f := by
  refine ⟨hsm, fun k hkm i j hij => ?_⟩
  rcases Nat.eq_or_lt_of_le (Nat.zero_le k) with rfl | hk1
  · simp only [rel, ↓reduceIte] at hij
    exact (hR.1 _ _).2 (hsm.monotone hij)
  · have hi : i.val < n := lt_of_lt_of_eq i.isLt (size_encodeMatrix m n _)
    have hj : j.val < n := lt_of_lt_of_eq j.isLt (size_encodeMatrix m n _)
    have hrel := of_decide_eq_true ((rel_encodeMatrix m n _ hk1 hkm hi hj).1 hij)
    exact hcheck k hk1 hkm i.val j.val hi hj hrel

/-- **Main Theorem 3 (Exact Covering-Top Equivalence for `(Q_N, B_N)` at Every Order `3 ≤ N ≤ m`)**:
In every pure or additive presentation `presents A b R` with `∀ j, 1 ≤ j → j ≤ m → A j`,
`HasCoverTop R m (patternQ N m) γ ↔ HasCoverTop R m (patternB N m) γ`. -/
theorem hasCoverTop_QN_iff_BN {R : Rows} {A : ℕ → Prop} {b : Bool}
    (hR : presents A b R) {N m : ℕ} (hN : 3 ≤ N) (hNm : N ≤ m)
    (hA : ∀ j, 1 ≤ j → j ≤ m → A j) (γ : O) :
    HasCoverTop R m (patternQ N m) γ ↔ HasCoverTop R m (patternB N m) γ := by
  have hszB : size (patternB N m) = sizeB N := size_encodeMatrix m (sizeB N) _
  have hszQ : size (patternQ N m) = sizeQ N := size_encodeMatrix m (sizeQ N) _
  have hA1 : A 1 := hA 1 le_rfl (by omega)
  have hAm : A m := hA m (by omega) le_rfl
  constructor
  · -- Forward: restrict `f` on `Q_N` to `{1, 2, 4, 5, ..., tailLen N + 4}`
    rintro ⟨f, hcov, hgr⟩
    let g : Fin (size (patternB N m)) → O := fun i =>
      f ⟨idxBQ i.val, by
        have hi : i.val < sizeB N := lt_of_lt_of_eq i.isLt hszB
        rw [hszQ]; unfold sizeB sizeQ idxBQ at *; split_ifs <;> omega⟩
    have hg_sm : StrictMono g := fun i j hij =>
      hcov.1 (Fin.mk_lt_mk.mpr (idxBQ_strictMono hij))
    have htop_f : f ⟨sizeQ N - 1, by rw [hszQ]; unfold sizeQ; omega⟩ = γ := by
      have := top_eq_last (by rw [hszQ]; unfold sizeQ; omega) hcov.1 hgr
      simpa [hszQ] using this
    have hgr_g : IsGreatest (Set.range g) γ := by
      have h := isGreatest_of_strictMono (by rw [hszB]; unfold sizeB; omega) hg_sm
      have hlast : g ⟨size (patternB N m) - 1, by rw [hszB]; unfold sizeB; omega⟩ = γ := by
        dsimp only [g, idxBQ]
        have h1 : size (patternB N m) - 1 ≠ 0 := by rw [hszB]; unfold sizeB; omega
        have h2 : size (patternB N m) - 1 ≠ 1 := by rw [hszB]; unfold sizeB; omega
        simp only [h1, h2, ↓reduceIte]
        convert htop_f using 2
        ext; simp only [hszB]; unfold sizeB sizeQ; omega
      rwa [hlast] at h
    refine ⟨g, ?_, hgr_g⟩
    unfold patternB
    refine covers_of_val_check hR hg_sm fun k hk1 hkm iv jv hi hj hle => ?_
    exact cov_rel_val hcov hk1 hkm
      (by unfold idxBQ sizeB sizeQ at *; split_ifs <;> omega)
      (by unfold idxBQ sizeB sizeQ at *; split_ifs <;> omega)
      (le_trans hle valB_le_valQ_idxBQ)
  · -- Backward: apply `limit_source_reflection_tower` to `B_N` to build `Q_N`
    rintro ⟨f, hcov, hgr⟩
    let r : ℕ := N - 3
    have hr3 : r + 3 = N := by omega
    have hrm : r + 3 ≤ m := by omega
    have htlen : r / 2 = tailLen N := rfl
    have htop_f : f ⟨sizeB N - 1, by rw [hszB]; unfold sizeB; omega⟩ = γ := by
      have := top_eq_last (by rw [hszB]; unfold sizeB; omega) hcov.1 hgr
      simpa [hszB] using this
    let a0 : O := f ⟨0, by rw [hszB]; unfold sizeB; omega⟩
    let a1 : O := f ⟨1, by rw [hszB]; unfold sizeB; omega⟩
    let a2 : O := f ⟨2, by rw [hszB]; unfold sizeB; omega⟩
    have h01 : a0 < a1 := hcov.1 (show (⟨0, _⟩ : Fin _) < ⟨1, _⟩ by simp [Fin.lt_def])
    have h12 : a1 < a2 := hcov.1 (show (⟨1, _⟩ : Fin _) < ⟨2, _⟩ by simp [Fin.lt_def])
    have hRm01 : R m a0 a1 := cov_rel_val hcov (by omega) le_rfl
      (by unfold sizeB; omega) (by unfold sizeB; omega) (by simp [valB])
    have hRN1_02 : R (N - 1) a0 a2 := cov_rel_val hcov (by omega) (by omega)
      (by unfold sizeB; omega) (by unfold sizeB; omega) (by simp [valB])
    have hRN2_12 : R (N - 2) a1 a2 := cov_rel_val hcov (by omega) (by omega)
      (by unfold sizeB; omega) (by unfold sizeB; omega) (by simp [valB])
    have hR101 : R 1 a0 a1 := presented_row_down hR hA1 hAm (by omega) hRm01
    have ha0_pos : 0 < a0 := (strict_row_source_isLimit hR (by omega) hA1 h01 hR101).bot_lt
    -- Build the descending reflection tower `t : Fin (r / 2 + 2) → O` from `f 1, f 2, ..., f (t + 2)`
    let t : Fin (r / 2 + 2) → O := fun i =>
      f ⟨i.val + 1, by rw [hszB]; unfold sizeB; omega⟩
    have ht_sm : StrictMono t := fun i j hij =>
      hcov.1 (Fin.mk_lt_mk.mpr (Nat.add_lt_add_right hij 1))
    have ht_tower : ∀ (s : ℕ) (hs : s < r / 2 + 1),
        R (r + 1 - 2 * s) (t ⟨s, by omega⟩) (t ⟨s + 1, by omega⟩) := fun s hs => by
      have hk1 : 1 ≤ r + 1 - 2 * s := by omega
      have hkm : r + 1 - 2 * s ≤ m := by omega
      have hle : r + 1 - 2 * s ≤ valB N m (s + 1) (s + 2) := by
        unfold valB; split_ifs <;> omega
      exact cov_rel_val hcov hk1 hkm
        (by unfold sizeB; omega) (by unfold sizeB; omega) hle
    obtain ⟨p0, _, hp0a0, hRp0a0_r, hup⟩ :=
      limit_source_reflection_tower hR hrm hA ha0_pos t ht_sm h01 hRm01 ht_tower
    have hRp0a0 : R (N - 1) p0 a0 := by
      have : r + 2 = N - 1 := by omega
      rwa [← this]
    have hRN1_02_r : R (r + 2) a0 a2 := by
      have : r + 2 = N - 1 := by omega
      rwa [this]
    obtain ⟨δ, hδa2, ha1δ, hRmp0δ, hRrδa2⟩ := hup a2 hRN1_02_r a1 h12
    -- Derive `R (N - 2) a1 δ` via `row_respect_pred`
    have hRN2_a1δ : R (N - 2) a1 δ := by
      have hN2 : N - 2 = r + 1 := by omega
      rw [hN2] at hRN2_12 ⊢
      exact row_respect_pred hR (hA (r + 1) (by omega) (by omega))
        (fun hr1 => hA r hr1 (by omega)) ha1δ.le hδa2.le hRN2_12 hRrδa2
    -- Helper: `R (N - 1)` and `R (N - 2)` edges on `{p0, a0, a1, δ, a2}`
    have hAN1 : A (N - 1) := hA (N - 1) (by omega) (by omega)
    have hAN2 : A (N - 2) := hA (N - 2) (by omega) (by omega)
    have hRN1_01 : R (N - 1) a0 a1 := presented_row_down hR hAN1 hAm (by omega) hRm01
    have hRN2_01 : R (N - 2) a0 a1 := presented_row_down hR hAN2 hAm (by omega) hRm01
    have hRN1_p0a1 : R (N - 1) p0 a1 := row_trans_local hR (by omega) hAN1 hRp0a0 hRN1_01
    have hRN1_p0δ : R (N - 1) p0 δ := presented_row_down hR hAN1 hAm (by omega) hRmp0δ
    have hRN1_p0a2 : R (N - 1) p0 a2 := row_trans_local hR (by omega) hAN1 hRp0a0 hRN1_02
    have hRN2_a0δ : R (N - 2) a0 δ := row_trans_local hR (by omega) hAN2 hRN2_01 hRN2_a1δ
    -- Assemble the `sizeQ N`-point covering `g` of `Q_N`
    let g : Fin (size (patternQ N m)) → O := fun i =>
      if i.val = 0 then p0
      else if i.val = 1 then a0
      else if i.val = 2 then a1
      else if i.val = 3 then δ
      else f ⟨i.val - 2, by
        have hi : i.val < sizeQ N := lt_of_lt_of_eq i.isLt hszQ
        rw [hszB]; unfold sizeB sizeQ at *; omega⟩
    have hg_sm : StrictMono g := by
      intro i j hij
      have hlt : i.val < j.val := hij
      have hge4 : ∀ (k : Fin (size (patternQ N m))), 4 ≤ k.val → a2 ≤ g k := fun k hk => by
        dsimp only [g]
        have hne : k.val ≠ 0 ∧ k.val ≠ 1 ∧ k.val ≠ 2 ∧ k.val ≠ 3 := by omega
        simp only [hne.1, hne.2.1, hne.2.2.1, hne.2.2.2, ↓reduceIte]
        exact hcov.1.monotone (Fin.mk_le_mk.mpr (by omega))
      by_cases hi4 : 4 ≤ i.val
      · have hj4 : 4 ≤ j.val := by omega
        dsimp only [g]
        have hine : i.val ≠ 0 ∧ i.val ≠ 1 ∧ i.val ≠ 2 ∧ i.val ≠ 3 := by omega
        have hjne : j.val ≠ 0 ∧ j.val ≠ 1 ∧ j.val ≠ 2 ∧ j.val ≠ 3 := by omega
        simp only [hine.1, hine.2.1, hine.2.2.1, hine.2.2.2,
                   hjne.1, hjne.2.1, hjne.2.2.1, hjne.2.2.2, ↓reduceIte]
        exact hcov.1 (Fin.mk_lt_mk.mpr (by omega))
      · by_cases hj4 : 4 ≤ j.val
        · have hle := hge4 j hj4
          have hi_lt : g i < a2 := by
            have hi' : i.val < 4 := by omega
            dsimp only [g]
            split_ifs with h0 h1 h2 h3
            · exact (hp0a0.trans h01).trans (ha1δ.trans hδa2)
            · exact h01.trans (ha1δ.trans hδa2)
            · exact ha1δ.trans hδa2
            · exact hδa2
            · omega
          exact hi_lt.trans_le hle
        · have hi' : i.val < 4 := by omega
          have hj' : j.val < 4 := by omega
          have hijv : i.val < j.val := hij
          dsimp only [g]
          split_ifs <;>
          first | omega | assumption | exact hp0a0.trans h01
                | exact (hp0a0.trans h01).trans ha1δ | exact h01.trans ha1δ
    have hgr_g : IsGreatest (Set.range g) γ := by
      have h := isGreatest_of_strictMono (by rw [hszQ]; unfold sizeQ; omega) hg_sm
      have hlast : g ⟨size (patternQ N m) - 1, by rw [hszQ]; unfold sizeQ; omega⟩ = γ := by
        dsimp only [g]
        have h0 : size (patternQ N m) - 1 ≠ 0 := by rw [hszQ]; unfold sizeQ; omega
        have h1 : size (patternQ N m) - 1 ≠ 1 := by rw [hszQ]; unfold sizeQ; omega
        have h2 : size (patternQ N m) - 1 ≠ 2 := by rw [hszQ]; unfold sizeQ; omega
        have h3 : size (patternQ N m) - 1 ≠ 3 := by rw [hszQ]; unfold sizeQ; omega
        simp only [h0, h1, h2, h3, ↓reduceIte]
        convert htop_f using 2
        ext; simp only [hszQ]; unfold sizeB sizeQ; omega
      rwa [hlast] at h
    refine ⟨g, ?_, hgr_g⟩
    unfold patternQ
    refine covers_of_val_check hR hg_sm fun k hk1 hkm iv jv hi hj hle => ?_
    have hAk : A k := hA k hk1 hkm
    by_cases heq : iv = jv
    · subst heq; exact row_refl_local hR hk1 hAk _
    have hiv_lt : iv < jv := by
      by_contra hge
      have h0 : valQ N m iv jv = 0 := by unfold valQ; split_ifs; omega
      omega
    -- Check edges by whether `jv ≤ 4` (core) or `5 ≤ jv` (tail)
    by_cases hj4 : jv ≤ 4
    · have hi4 : iv < 4 := by omega
      dsimp only [g]
      interval_cases iv <;> interval_cases jv
      · -- (0, 1): N - 1
        have hkN1 : k ≤ N - 1 := by simp [valQ] at hle; omega
        exact presented_row_down hR hAk hAN1 hkN1 hRp0a0
      · -- (0, 2): N - 1
        have hkN1 : k ≤ N - 1 := by simp [valQ] at hle; omega
        exact presented_row_down hR hAk hAN1 hkN1 hRN1_p0a1
      · -- (0, 3): m
        exact presented_row_down hR hAk hAm hkm hRmp0δ
      · -- (0, 4): N - 1
        have hkN1 : k ≤ N - 1 := by simp [valQ] at hle; omega
        exact presented_row_down hR hAk hAN1 hkN1 hRN1_p0a2
      · -- (1, 2): m
        exact presented_row_down hR hAk hAm hkm hRm01
      · -- (1, 3): N - 2
        have hkN2 : k ≤ N - 2 := by simp [valQ] at hle; omega
        exact presented_row_down hR hAk hAN2 hkN2 hRN2_a0δ
      · -- (1, 4): N - 1
        have hkN1 : k ≤ N - 1 := by simp [valQ] at hle; omega
        exact presented_row_down hR hAk hAN1 hkN1 hRN1_02
      · -- (2, 3): N - 2
        have hkN2 : k ≤ N - 2 := by simp [valQ] at hle; omega
        exact presented_row_down hR hAk hAN2 hkN2 hRN2_a1δ
      · -- (2, 4): N - 2
        have hkN2 : k ≤ N - 2 := by simp [valQ] at hle; omega
        exact presented_row_down hR hAk hAN2 hkN2 hRN2_12
      · -- (3, 4): N - 3 = r
        have hkr : k ≤ r := by simp [valQ] at hle; omega
        have hr1 : 1 ≤ r := by omega
        exact presented_row_down hR hAk (hA r hr1 (by omega)) hkr hRrδa2
    · -- Tail edge: `5 ≤ jv`, weight `N - 2 - 2 * (jv - 4)`
      have hj5 : 5 ≤ jv := by omega
      have hktail : k ≤ N - 2 - 2 * (jv - 4) := by
        have hv : valQ N m iv jv = N - 2 - 2 * (jv - 4) := by unfold valQ; split_ifs <;> omega
        omega
      have hk_a2_jv : R k a2 (f ⟨jv - 2, by rw [hszB]; unfold sizeB sizeQ at *; omega⟩) := by
        have hv : valB N m 2 (jv - 2) = N - 2 - 2 * (jv - 4) := by
          unfold valB; split_ifs <;> omega
        exact cov_rel_val hcov hk1 hkm (by unfold sizeB; omega)
          (by unfold sizeB sizeQ at *; omega) (by omega)
      have hj_ne : jv ≠ 0 ∧ jv ≠ 1 ∧ jv ≠ 2 ∧ jv ≠ 3 := by omega
      dsimp only [g]
      simp only [hj_ne.1, hj_ne.2.1, hj_ne.2.2.1, hj_ne.2.2.2, ↓reduceIte]
      split_ifs with hi0 hi1 hi2 hi3
      · exact row_trans_local hR hk1 hAk (presented_row_down hR hAk hAN1 (by omega) hRN1_p0a2) hk_a2_jv
      · exact row_trans_local hR hk1 hAk (presented_row_down hR hAk hAN1 (by omega) hRN1_02) hk_a2_jv
      · exact row_trans_local hR hk1 hAk (presented_row_down hR hAk hAN2 (by omega) hRN2_12) hk_a2_jv
      · have hkr : k ≤ r := by omega
        have hr1 : 1 ≤ r := by omega
        exact row_trans_local hR hk1 hAk
          (presented_row_down hR hAk (hA r hr1 (by omega)) hkr hRrδa2) hk_a2_jv
      · have hv : valB N m (iv - 2) (jv - 2) = N - 2 - 2 * (jv - 4) := by
          unfold valB; split_ifs <;> omega
        exact cov_rel_val hcov hk1 hkm
          (by unfold sizeB sizeQ at *; omega) (by unfold sizeB sizeQ at *; omega) (by omega)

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

/-- **Main Theorem 4 (Exact Canonical Value Equality `e(Q_N) = e(B_N)` for All `3 ≤ N ≤ m`)**. -/
theorem canonicalValue_QN_eq_BN {N m : ℕ} (hN : 3 ≤ N) (hNm : N ≤ m) :
    canonicalValue m (patternQ N m) = canonicalValue m (patternB N m) :=
  canonicalValue_eq_of_hasCoverTop_iff (patternQ_valid hN hNm) (patternB_valid hN hNm)
    (hasCoverTop_QN_iff_BN (presents_canon (fun _ => True) false) hN hNm (fun _ _ _ => trivial))

/-! ### 3. Uniform Syntactic Refutation of `C_N` on `(Q_N, B_N)` under `(D, W, R, T⁺)` for All `N ≥ 3` -/

section SyntacticAllCN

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
    rw [sd.stepRel_ins_emb hdy, sd.stepRel_ins_emb hdz, sd.stepRel_emb_emb]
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

/-- Order-`N` finite pattern `B_N` (`N ≥ 3`, `size = (N - 3) / 2 + 3`). -/
def BPat (N : ℕ) (hN : 3 ≤ N) : Pat N where
  size := sizeB N
  pos := by unfold sizeB; omega
  rel i j := valB N N i.val j.val
  le_N i j := valB_le le_rfl i.val j.val
  refl i := valB_refl N N i.val
  trans hij hjk := valB_trans hN le_rfl hij hjk
  respect hij hjk := valB_respect hN le_rfl hij hjk

/-- Order-`N` finite pattern `Q_N` (`N ≥ 3`, `size = (N - 3) / 2 + 5`). -/
def QPat (N : ℕ) (hN : 3 ≤ N) : Pat N where
  size := sizeQ N
  pos := by unfold sizeQ; omega
  rel i j := valQ N N i.val j.val
  le_N i j := valQ_le le_rfl i.val j.val
  refl i := valQ_refl N N i.val
  trans hij hjk := valQ_trans hN le_rfl hij hjk
  respect hij hjk := valQ_respect hN le_rfl hij hjk

/-- **Main Theorem 5a (`Q_N ⊢ B_N` for all `N ≥ 3`)**: `Q_N` covers `B_N` via `{1, 2, 4, 5, …}`. -/
theorem QN_covers_BN {N : ℕ} (hN : 3 ≤ N) : Pat.Covered (BPat N hN) (QPat N hN) := by
  refine ⟨fun i => ⟨idxBQ i.val, by
      have hi : i.val < sizeB N := i.isLt
      change idxBQ i.val < sizeQ N
      unfold idxBQ sizeB sizeQ at *; split_ifs <;> omega⟩,
    fun {i j} hij => Fin.mk_lt_mk.mpr (idxBQ_strictMono hij),
    fun {i j} _ => valB_le_valQ_idxBQ⟩

/-! #### 3a. Uniform All-Order Structural Invariants (`N ≥ 3`) -/

private def HasBN (N : ℕ) (S : Pat N) : ℕ → Fin S.size → Prop
  | 0, w => ∃ u v, u < v ∧ v < w ∧ S.rel u v = N ∧ N - 2 ≤ S.rel v w ∧ N - 1 ≤ S.rel u w
  | s + 1, z => ∃ w, w < z ∧ HasBN N S s w ∧ N - 4 - 2 * s ≤ S.rel w z

private def HasBNFrom (N : ℕ) (S : Pat N) (u : Fin S.size) : ℕ → Fin S.size → Prop
  | 0, w => ∃ v, u < v ∧ v < w ∧ S.rel u v = N ∧ N - 2 ≤ S.rel v w ∧ N - 1 ≤ S.rel u w
  | s + 1, z => ∃ w, w < z ∧ HasBNFrom N S u s w ∧ N - 4 - 2 * s ≤ S.rel w z

private lemma hasBN_of_hasBNFrom {N : ℕ} {S : Pat N} {u : Fin S.size} :
    ∀ {s : ℕ} {z : Fin S.size}, HasBNFrom N S u s z → HasBN N S s z
  | 0, _, ⟨v, huv, hvw, h1, h2, h3⟩ => ⟨u, v, huv, hvw, h1, h2, h3⟩
  | _ + 1, _, ⟨w, hwz, hw, hr⟩ => ⟨w, hwz, hasBN_of_hasBNFrom hw, hr⟩

private def inBoundVal (N s : ℕ) : ℕ :=
  if s = 0 then N - 1 else N - 2 - 2 * s

private def outBoundVal (N s : ℕ) : ℕ := N - 4 - 2 * s

private def NoN_N1 (N : ℕ) (S : Pat N) : Prop :=
  ∀ u v w : Fin S.size, u < v → v < w → ¬ (S.rel u v = N ∧ N - 1 ≤ S.rel v w)

private def InBound (N : ℕ) (S : Pat N) : Prop :=
  ∀ s, s ≤ tailLen N → ∀ w, HasBN N S s w → ∀ a, a < w → S.rel a w ≤ inBoundVal N s

private def OutBound (N : ℕ) (S : Pat N) : Prop :=
  ∀ s, s ≤ tailLen N → ∀ w, HasBN N S s w → ∀ y, w < y → S.rel w y ≤ outBoundVal N s

private def NoBNBelow (N : ℕ) (S : Pat N) : Prop :=
  ∀ w, HasBN N S (tailLen N) w → w = S.top

private def InvQ (N : ℕ) (S : Pat N) : Prop :=
  NoN_N1 N S ∧ InBound N S ∧ OutBound N S ∧ NoBNBelow N S

private lemma noN_N1_step {N : ℕ} (hN : 3 ≤ N) {S : Pat N} (h : NoN_N1 N S)
    (sd : Pat.StepData S) : NoN_N1 N sd.apply := by
  intro u v w huv hvw ⟨hN_uv, hN1_vw⟩
  change sd.stepRel u v = N at hN_uv
  change N - 1 ≤ sd.stepRel v w at hN1_vw
  have htop_le : sd.topVal ≤ N - 1 := by
    have := sd.topVal_le_k_sub; have := S.le_N sd.a sd.c; omega
  rcases sd.classify_spec u with ⟨x, rfl⟩ | ⟨i, rfl⟩ <;>
  rcases sd.classify_spec v with ⟨y, rfl⟩ | ⟨j, rfl⟩
  · have hxy : x < y := sd.emb_lt_emb_iff.mp huv
    rw [sd.stepRel_emb_emb] at hN_uv
    rcases sd.classify_spec w with ⟨z, rfl⟩ | ⟨l, rfl⟩
    · rw [sd.stepRel_emb_emb] at hN1_vw
      exact h x y z hxy (sd.emb_lt_emb_iff.mp hvw) ⟨hN_uv, hN1_vw⟩
    · have hyd : y < sd.d := sd.emb_lt_ins_iff.mp hvw
      by_cases hya : y < sd.a
      · rw [sd.stepRel_emb_ins_lt hya] at hN1_vw
        exact h x y (sd.Y l) hxy (lt_of_lt_of_le hya (sd.hY_lo l)) ⟨hN_uv, hN1_vw⟩
      · have hay : sd.a ≤ y := le_of_not_gt hya
        rw [sd.stepRel_emb_ins_ge hay hyd] at hN1_vw
        exact h x y sd.d hxy hyd ⟨hN_uv, by omega⟩
  · have hxd : x < sd.d := sd.emb_lt_ins_iff.mp huv
    by_cases hxa : x < sd.a
    · rw [sd.stepRel_emb_ins_lt hxa] at hN_uv
      have hxYj : x < sd.Y j := lt_of_lt_of_le hxa (sd.hY_lo j)
      rcases sd.classify_spec w with ⟨z, rfl⟩ | ⟨l, rfl⟩
      · have hdz : sd.d ≤ z := sd.ins_lt_emb_iff.mp hvw
        rw [sd.stepRel_ins_emb hdz] at hN1_vw
        exact h x (sd.Y j) sd.c hxYj (sd.hY_hi j) ⟨hN_uv, by omega⟩
      · have hjl : j < l := sd.ins_lt_ins_iff.mp hvw
        rw [sd.stepRel_ins_ins] at hN1_vw
        exact h x (sd.Y j) (sd.Y l) hxYj (sd.hY_mono hjl) ⟨hN_uv, hN1_vw⟩
    · have hax : sd.a ≤ x := le_of_not_gt hxa
      rw [sd.stepRel_emb_ins_ge hax hxd] at hN_uv
      have := S.le_N sd.a sd.d; omega
  · have hdy : sd.d ≤ y := sd.ins_lt_emb_iff.mp huv
    rw [sd.stepRel_ins_emb hdy] at hN_uv; omega
  · have hij : i < j := sd.ins_lt_ins_iff.mp huv
    rw [sd.stepRel_ins_ins] at hN_uv
    rcases sd.classify_spec w with ⟨z, rfl⟩ | ⟨l, rfl⟩
    · have hdz : sd.d ≤ z := sd.ins_lt_emb_iff.mp hvw
      rw [sd.stepRel_ins_emb hdz] at hN1_vw
      exact h (sd.Y i) (sd.Y j) sd.c (sd.hY_mono hij) (sd.hY_hi j) ⟨hN_uv, by omega⟩
    · have hjl : j < l := sd.ins_lt_ins_iff.mp hvw
      rw [sd.stepRel_ins_ins] at hN1_vw
      exact h (sd.Y i) (sd.Y j) (sd.Y l) (sd.hY_mono hij) (sd.hY_mono hjl) ⟨hN_uv, hN1_vw⟩

private lemma no_mid_relN1_of_N_N2 {N : ℕ} {S : Pat N} (hNo : NoN_N1 N S)
    {x a y w : Fin S.size} (hxa : x < a) (hay : a < y) (hyw : y < w)
    (hxy : S.rel x y = N) (hyw2 : N - 2 ≤ S.rel y w) (haw1 : N - 1 ≤ S.rel a w) : False := by
  have hay1 : N - 1 ≤ S.rel a y := by
    have := S.respect hay.le hyw.le; omega
  have hxaN : S.rel x a = N := by
    have := S.respect hxa.le hay.le
    have := S.le_N x a
    omega
  exact hNo x a w hxa (lt_trans hay hyw) ⟨hxaN, haw1⟩

private def proj {N : ℕ} {S : Pat N} (sd : Pat.StepData S) (p : Fin (S.size + sd.q)) :
    Fin S.size :=
  match sd.classify p with
  | Sum.inl x => x
  | Sum.inr i => sd.Y i

private lemma proj_emb {N : ℕ} {S : Pat N} (sd : Pat.StepData S) (x : Fin S.size) :
    proj sd (sd.emb x) = x := by
  simp [proj, sd.classify_emb]

private lemma proj_ins {N : ℕ} {S : Pat N} (sd : Pat.StepData S) (i : Fin sd.q) :
    proj sd (sd.ins i) = sd.Y i := by
  simp [proj, sd.classify_ins]

private lemma hasBN_zero_proj {N : ℕ} (hN : 3 ≤ N) {S : Pat N}
    (hNo : NoN_N1 N S) (hIn : InBound N S) (sd : Pat.StepData S)
    {p : Fin sd.apply.size} (hp : HasBN N sd.apply 0 p) :
    HasBN N S 0 (proj sd p) := by
  rcases hp with ⟨u, v, huv, hvp, hN_uv, hN2_vp, hN1_up⟩
  change sd.stepRel u v = N at hN_uv
  change N - 2 ≤ sd.stepRel v p at hN2_vp
  change N - 1 ≤ sd.stepRel u p at hN1_up
  have htop_le : sd.topVal ≤ N - 1 := by
    have := sd.topVal_le_k_sub; have := S.le_N sd.a sd.c; omega
  rcases sd.classify_spec u with ⟨x, rfl⟩ | ⟨i, rfl⟩ <;>
  rcases sd.classify_spec v with ⟨y, rfl⟩ | ⟨j, rfl⟩
  · have hxy : x < y := sd.emb_lt_emb_iff.mp huv
    rw [sd.stepRel_emb_emb] at hN_uv
    rcases sd.classify_spec p with ⟨z, rfl⟩ | ⟨l, rfl⟩
    · rw [sd.stepRel_emb_emb] at hN2_vp hN1_up
      rw [proj_emb]
      exact ⟨x, y, hxy, sd.emb_lt_emb_iff.mp hvp, hN_uv, hN2_vp, hN1_up⟩
    · have hyd : y < sd.d := sd.emb_lt_ins_iff.mp hvp
      by_cases hya : y < sd.a
      · have hxa : x < sd.a := lt_trans hxy hya
        rw [sd.stepRel_emb_ins_lt hya] at hN2_vp
        rw [sd.stepRel_emb_ins_lt hxa] at hN1_up
        rw [proj_ins]
        exact ⟨x, y, hxy, lt_of_lt_of_le hya (sd.hY_lo l), hN_uv, hN2_vp, hN1_up⟩
      · have hay : sd.a ≤ y := le_of_not_gt hya
        rw [sd.stepRel_emb_ins_ge hay hyd] at hN2_vp
        have had1 : N - 1 ≤ S.rel sd.a sd.d := by omega
        by_cases hxa : x < sd.a
        · rcases hay.eq_or_lt with rfl | hay_lt
          · exact absurd ⟨hN_uv, had1⟩ (hNo x sd.a sd.d hxy hyd)
          · exact absurd (no_mid_relN1_of_N_N2 hNo hxa hay_lt hyd hN_uv (by omega) had1) id
        · have hax : sd.a ≤ x := le_of_not_gt hxa
          have hxd : x < sd.d := lt_trans hxy hyd
          rw [sd.stepRel_emb_ins_ge hax hxd] at hN1_up
          have hadN : S.rel sd.a sd.d = N := by have := S.le_N sd.a sd.d; omega
          have hBNd : HasBN N S 0 sd.d := ⟨x, y, hxy, hyd, hN_uv, by omega, by omega⟩
          have hle := hIn 0 (Nat.zero_le _) sd.d hBNd sd.a (lt_of_le_of_lt hax hxd)
          simp [inBoundVal] at hle; omega
  · have hxd : x < sd.d := sd.emb_lt_ins_iff.mp huv
    by_cases hxa : x < sd.a
    · rw [sd.stepRel_emb_ins_lt hxa] at hN_uv
      have hxYj : x < sd.Y j := lt_of_lt_of_le hxa (sd.hY_lo j)
      rcases sd.classify_spec p with ⟨z, rfl⟩ | ⟨l, rfl⟩
      · have hdz : sd.d ≤ z := sd.ins_lt_emb_iff.mp hvp
        rw [sd.stepRel_ins_emb hdz] at hN2_vp
        have hac1 : N - 1 ≤ S.rel sd.a sd.c := by have := sd.topVal_le_k_sub; omega
        rcases (sd.hY_lo j).eq_or_lt with haYj | haYj
        · rw [← haYj] at hN_uv
          exact absurd ⟨hN_uv, hac1⟩ (hNo x sd.a sd.c hxa sd.hac)
        · exact absurd (no_mid_relN1_of_N_N2 hNo hxa haYj (sd.hY_hi j) hN_uv (by omega) hac1) id
      · have hjl : j < l := sd.ins_lt_ins_iff.mp hvp
        rw [sd.stepRel_ins_ins] at hN2_vp
        rw [sd.stepRel_emb_ins_lt hxa] at hN1_up
        rw [proj_ins]
        exact ⟨x, sd.Y j, hxYj, sd.hY_mono hjl, hN_uv, hN2_vp, hN1_up⟩
    · have hax : sd.a ≤ x := le_of_not_gt hxa
      rw [sd.stepRel_emb_ins_ge hax hxd] at hN_uv
      have := S.le_N sd.a sd.d; omega
  · have hdy : sd.d ≤ y := sd.ins_lt_emb_iff.mp huv
    rw [sd.stepRel_ins_emb hdy] at hN_uv; omega
  · have hij : i < j := sd.ins_lt_ins_iff.mp huv
    rw [sd.stepRel_ins_ins] at hN_uv
    rcases sd.classify_spec p with ⟨z, rfl⟩ | ⟨l, rfl⟩
    · have hdz : sd.d ≤ z := sd.ins_lt_emb_iff.mp hvp
      rw [sd.stepRel_ins_emb hdz] at hN2_vp hN1_up
      have hacN : S.rel sd.a sd.c = N := by
        have := sd.topVal_le_k_sub; have := S.le_N sd.a sd.c; omega
      have hBNc : HasBN N S 0 sd.c :=
        ⟨sd.Y i, sd.Y j, sd.hY_mono hij, sd.hY_hi j, hN_uv, by omega, by omega⟩
      have hle := hIn 0 (Nat.zero_le _) sd.c hBNc sd.a sd.hac
      simp [inBoundVal] at hle; omega
    · have hjl : j < l := sd.ins_lt_ins_iff.mp hvp
      rw [sd.stepRel_ins_ins] at hN2_vp hN1_up
      rw [proj_ins]
      exact ⟨sd.Y i, sd.Y j, sd.hY_mono hij, sd.hY_mono hjl, hN_uv, hN2_vp, hN1_up⟩

private lemma hasBN_proj {N : ℕ} (hN : 3 ≤ N) {S : Pat N}
    (hNo : NoN_N1 N S) (hIn : InBound N S) (sd : Pat.StepData S) :
    ∀ {s : ℕ}, s ≤ tailLen N → ∀ {p : Fin sd.apply.size},
      HasBN N sd.apply s p → HasBN N S s (proj sd p)
  | 0, _, _, hp => hasBN_zero_proj hN hNo hIn sd hp
  | s + 1, hs, q, ⟨p, hpq, hp, hrel⟩ => by
    have hps : HasBN N S s (proj sd p) := hasBN_proj hN hNo hIn sd (by omega) hp
    change N - 4 - 2 * s ≤ sd.stepRel p q at hrel
    have hk_pos : 1 ≤ N - 4 - 2 * s := by unfold tailLen at hs; omega
    have hinB : inBoundVal N (s + 1) = N - 4 - 2 * s := by
      unfold inBoundVal; simp; omega
    rcases sd.classify_spec p with ⟨x, rfl⟩ | ⟨i, rfl⟩ <;>
    rcases sd.classify_spec q with ⟨y, rfl⟩ | ⟨j, rfl⟩
    · rw [proj_emb] at hps ⊢
      rw [sd.stepRel_emb_emb] at hrel
      exact ⟨x, sd.emb_lt_emb_iff.mp hpq, hps, hrel⟩
    · rw [proj_emb] at hps; rw [proj_ins]
      have hxd : x < sd.d := sd.emb_lt_ins_iff.mp hpq
      by_cases hxa : x < sd.a
      · rw [sd.stepRel_emb_ins_lt hxa] at hrel
        exact ⟨x, lt_of_lt_of_le hxa (sd.hY_lo j), hps, hrel⟩
      · have hax : sd.a ≤ x := le_of_not_gt hxa
        rw [sd.stepRel_emb_ins_ge hax hxd] at hrel
        have hBNd : HasBN N S (s + 1) sd.d := ⟨x, hxd, hps, by omega⟩
        have hle := hIn (s + 1) hs sd.d hBNd sd.a (lt_of_le_of_lt hax hxd)
        rw [hinB] at hle; omega
    · rw [proj_ins] at hps
      have hdy : sd.d ≤ y := sd.ins_lt_emb_iff.mp hpq
      rw [sd.stepRel_ins_emb hdy] at hrel
      have hBNc : HasBN N S (s + 1) sd.c := ⟨sd.Y i, sd.hY_hi i, hps, by omega⟩
      have hle := hIn (s + 1) hs sd.c hBNc sd.a sd.hac
      have htk := sd.topVal_le_k_sub
      rw [hinB] at hle; omega
    · rw [proj_ins] at hps ⊢
      rw [sd.stepRel_ins_ins] at hrel
      exact ⟨sd.Y i, sd.hY_mono (sd.ins_lt_ins_iff.mp hpq), hps, hrel⟩

private lemma inBound_step {N : ℕ} (hN : 3 ≤ N) {S : Pat N}
    (hNo : NoN_N1 N S) (hIn : InBound N S) (hOut : OutBound N S) (sd : Pat.StepData S) :
    InBound N sd.apply := by
  intro s hs w hw a haw
  have hwS : HasBN N S s (proj sd w) := hasBN_proj hN hNo hIn sd hs hw
  change sd.stepRel a w ≤ inBoundVal N s
  rcases sd.classify_spec w with ⟨z, rfl⟩ | ⟨j, rfl⟩
  · rw [proj_emb] at hwS
    rcases sd.classify_spec a with ⟨x, rfl⟩ | ⟨i, rfl⟩
    · rw [sd.stepRel_emb_emb]
      exact hIn s hs z hwS x (sd.emb_lt_emb_iff.mp haw)
    · have hdz : sd.d ≤ z := sd.ins_lt_emb_iff.mp haw
      rw [sd.stepRel_ins_emb hdz]
      rcases hdz.eq_or_lt with rfl | hlt
      · rcases sd.had.eq_or_lt with had_eq | had_lt
        · have h1 := sd.topVal_le_k_sub
          have h2 := hOut s hs sd.a (had_eq ▸ hwS) sd.c sd.hac
          unfold outBoundVal inBoundVal at *; split_ifs at * <;> omega
        · have h1 := sd.topVal_le_h_sub had_lt
          have h2 := hIn s hs sd.d hwS sd.a had_lt
          omega
      · exact le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (hIn s hs z hwS sd.d hlt))
  · rw [proj_ins] at hwS
    rcases sd.classify_spec a with ⟨x, rfl⟩ | ⟨i, rfl⟩
    · have hxd : x < sd.d := sd.emb_lt_ins_iff.mp haw
      by_cases hxa : x < sd.a
      · rw [sd.stepRel_emb_ins_lt hxa]
        exact hIn s hs (sd.Y j) hwS x (lt_of_lt_of_le hxa (sd.hY_lo j))
      · have hax : sd.a ≤ x := le_of_not_gt hxa
        rw [sd.stepRel_emb_ins_ge hax hxd]
        rcases (sd.hY_lo j).eq_or_lt with haYj | haYj
        · have h2 := hOut s hs (sd.Y j) hwS sd.d (haYj ▸ lt_of_le_of_lt hax hxd)
          rw [← haYj] at h2
          unfold outBoundVal inBoundVal at *; split_ifs at * <;> omega
        · have h2 := hIn s hs (sd.Y j) hwS sd.a haYj
          omega
    · rw [sd.stepRel_ins_ins]
      exact hIn s hs (sd.Y j) hwS (sd.Y i) (sd.hY_mono (sd.ins_lt_ins_iff.mp haw))

private lemma outBound_step {N : ℕ} (hN : 3 ≤ N) {S : Pat N}
    (hNo : NoN_N1 N S) (hIn : InBound N S) (hOut : OutBound N S) (sd : Pat.StepData S) :
    OutBound N sd.apply := by
  intro s hs w hw y hwy
  have hwS : HasBN N S s (proj sd w) := hasBN_proj hN hNo hIn sd hs hw
  change sd.stepRel w y ≤ outBoundVal N s
  rcases sd.classify_spec w with ⟨x, rfl⟩ | ⟨i, rfl⟩
  · rw [proj_emb] at hwS
    rcases sd.classify_spec y with ⟨z, rfl⟩ | ⟨j, rfl⟩
    · rw [sd.stepRel_emb_emb]
      exact hOut s hs x hwS z (sd.emb_lt_emb_iff.mp hwy)
    · have hxd : x < sd.d := sd.emb_lt_ins_iff.mp hwy
      by_cases hxa : x < sd.a
      · rw [sd.stepRel_emb_ins_lt hxa]
        exact hOut s hs x hwS (sd.Y j) (lt_of_lt_of_le hxa (sd.hY_lo j))
      · have hax : sd.a ≤ x := le_of_not_gt hxa
        rw [sd.stepRel_emb_ins_ge hax hxd]
        exact le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (hOut s hs x hwS sd.d hxd))
  · rw [proj_ins] at hwS
    rcases sd.classify_spec y with ⟨z, rfl⟩ | ⟨j, rfl⟩
    · have hdz : sd.d ≤ z := sd.ins_lt_emb_iff.mp hwy
      rw [sd.stepRel_ins_emb hdz]
      exact le_trans (min_le_right _ _)
        (le_trans (min_le_left _ _) (hOut s hs (sd.Y i) hwS sd.c (sd.hY_hi i)))
    · rw [sd.stepRel_ins_ins]
      exact hOut s hs (sd.Y i) hwS (sd.Y j) (sd.hY_mono (sd.ins_lt_ins_iff.mp hwy))

private lemma noBNBelow_step {N : ℕ} (hN : 3 ≤ N) {S : Pat N}
    (hNo : NoN_N1 N S) (hIn : InBound N S) (hNoB : NoBNBelow N S) (sd : Pat.StepData S) :
    NoBNBelow N sd.apply := by
  intro w hw
  have hwS : HasBN N S (tailLen N) (proj sd w) := hasBN_proj hN hNo hIn sd le_rfl hw
  rcases sd.classify_spec w with ⟨z, rfl⟩ | ⟨i, rfl⟩
  · rw [proj_emb] at hwS
    rw [sd.apply_top, hNoB z hwS]
  · rw [proj_ins] at hwS
    have htop := hNoB (sd.Y i) hwS
    exact absurd (lt_of_lt_of_le (sd.hY_hi i) (S.le_top sd.c)) (by rw [htop]; exact lt_irrefl _)

private lemma invQ_step {N : ℕ} (hN : 3 ≤ N) {S : Pat N} (h : InvQ N S) (sd : Pat.StepData S) :
    InvQ N sd.apply :=
  ⟨noN_N1_step hN h.1 sd, inBound_step hN h.1 h.2.1 h.2.2.1 sd,
   outBound_step hN h.1 h.2.1 h.2.2.1 sd, noBNBelow_step hN h.1 h.2.1 h.2.2.2 sd⟩

private lemma hasBN_QPat_ge {N : ℕ} (hN : 3 ≤ N) :
    ∀ {s : ℕ}, s ≤ tailLen N → ∀ {w : Fin (QPat N hN).size},
      HasBN N (QPat N hN) s w → 4 + s ≤ w.val
  | 0, _, w, ⟨u, v, huv, hvw, hN_uv, hN2_vw, hN1_uw⟩ => by
    change valQ N N u.val v.val = N at hN_uv
    change N - 2 ≤ valQ N N v.val w.val at hN2_vw
    change N - 1 ≤ valQ N N u.val w.val at hN1_uw
    have huv' : u.val < v.val := huv
    have hvw' : v.val < w.val := hvw
    unfold valQ at hN_uv hN2_vw hN1_uw
    split_ifs at hN_uv <;> try omega
    all_goals split_ifs at hN2_vw <;> try omega
    all_goals split_ifs at hN1_uw <;> try omega
  | s + 1, hs, z, ⟨w, hwz, hw, hrel⟩ => by
    have hw_ge : 4 + s ≤ w.val := hasBN_QPat_ge hN (by omega) hw
    have hwz' : w.val < z.val := hwz
    omega

private lemma hasBN_QPat_eq {N : ℕ} (hN : 3 ≤ N) :
    ∀ {s : ℕ}, s ≤ tailLen N → ∀ {w : Fin (QPat N hN).size},
      HasBN N (QPat N hN) s w → w.val = 4 + s
  | 0, _, w, ⟨u, v, huv, hvw, hN_uv, hN2_vw, hN1_uw⟩ => by
    change valQ N N u.val v.val = N at hN_uv
    change N - 2 ≤ valQ N N v.val w.val at hN2_vw
    change N - 1 ≤ valQ N N u.val w.val at hN1_uw
    have huv' : u.val < v.val := huv
    have hvw' : v.val < w.val := hvw
    unfold valQ at hN_uv hN2_vw hN1_uw
    split_ifs at hN_uv <;> try omega
    all_goals split_ifs at hN2_vw <;> try omega
    all_goals split_ifs at hN1_uw <;> try omega
  | s + 1, hs, z, ⟨w, hwz, hw, hrel⟩ => by
    have hw_eq : w.val = 4 + s := hasBN_QPat_eq hN (by omega) hw
    have hwz' : w.val < z.val := hwz
    change N - 4 - 2 * s ≤ valQ N N w.val z.val at hrel
    have hk_pos : 1 ≤ N - 4 - 2 * s := by unfold tailLen at hs; omega
    have hzv : valQ N N w.val z.val = N - 2 - 2 * (z.val - 4) := by
      unfold valQ; split_ifs <;> omega
    omega

private lemma invQ_QPat {N : ℕ} (hN : 3 ≤ N) : InvQ N (QPat N hN) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- NoN_N1
    intro u v w huv hvw ⟨h1, h2⟩
    change valQ N N u.val v.val = N at h1
    change N - 1 ≤ valQ N N v.val w.val at h2
    have huv' : u.val < v.val := huv
    have hvw' : v.val < w.val := hvw
    unfold valQ at h1 h2
    split_ifs at h1 <;> try omega
    all_goals split_ifs at h2 <;> try omega
  · -- InBound
    intro s hs w hw a haw
    have hweq := hasBN_QPat_eq hN hs hw
    have haw' : a.val < w.val := haw
    change valQ N N a.val w.val ≤ inBoundVal N s
    unfold valQ inBoundVal; split_ifs <;> omega
  · -- OutBound
    intro s hs w hw y hwy
    have hweq := hasBN_QPat_eq hN hs hw
    have hwy' : w.val < y.val := hwy
    change valQ N N w.val y.val ≤ outBoundVal N s
    unfold valQ outBoundVal; split_ifs <;> omega
  · -- NoBNBelow
    intro w hw
    have hweq := hasBN_QPat_eq hN le_rfl hw
    ext
    change w.val = sizeQ N - 1
    unfold sizeQ; omega

private lemma hasBN_of_covered_BPat {N : ℕ} (hN : 3 ≤ N) {S : Pat N}
    {f : Fin (BPat N hN).size → Fin S.size}
    (hmono : ∀ {i j}, i < j → f i < f j)
    (hrel : ∀ {i j}, i < j → (BPat N hN).rel i j ≤ S.rel (f i) (f j)) :
    ∀ (s : ℕ) (hs : s ≤ tailLen N),
      HasBNFrom N S (f ⟨0, by change 0 < sizeB N; unfold sizeB; omega⟩) s
        (f ⟨2 + s, by change 2 + s < sizeB N; unfold sizeB; omega⟩)
  | 0, _ => by
    refine ⟨f ⟨1, by change 1 < sizeB N; unfold sizeB; omega⟩,
      hmono (by simp [Fin.lt_def]), hmono (by simp [Fin.lt_def]), ?_, ?_, ?_⟩
    · have h1 := hrel (i := ⟨0, by change 0 < sizeB N; unfold sizeB; omega⟩)
        (j := ⟨1, by change 1 < sizeB N; unfold sizeB; omega⟩) (by simp [Fin.lt_def])
      have h2 := S.le_N (f ⟨0, by change 0 < sizeB N; unfold sizeB; omega⟩)
        (f ⟨1, by change 1 < sizeB N; unfold sizeB; omega⟩)
      change valB N N 0 1 ≤ _ at h1
      simp [valB] at h1; omega
    · have h1 := hrel (i := ⟨1, by change 1 < sizeB N; unfold sizeB; omega⟩)
        (j := ⟨2, by change 2 < sizeB N; unfold sizeB; omega⟩) (by simp [Fin.lt_def])
      change valB N N 1 2 ≤ _ at h1
      simpa [valB] using h1
    · have h1 := hrel (i := ⟨0, by change 0 < sizeB N; unfold sizeB; omega⟩)
        (j := ⟨2, by change 2 < sizeB N; unfold sizeB; omega⟩) (by simp [Fin.lt_def])
      change valB N N 0 2 ≤ _ at h1
      simpa [valB] using h1
  | s + 1, hs => by
    refine ⟨f ⟨2 + s, by change 2 + s < sizeB N; unfold sizeB; omega⟩,
      hmono (by simp [Fin.lt_def]), hasBN_of_covered_BPat hN hmono hrel s (by omega), ?_⟩
    have h1 := hrel (i := ⟨2 + s, by change 2 + s < sizeB N; unfold sizeB; omega⟩)
      (j := ⟨2 + (s + 1), by change 2 + (s + 1) < sizeB N; unfold sizeB; omega⟩)
      (by simp [Fin.lt_def])
    change valB N N (2 + s) (2 + (s + 1)) ≤ _ at h1
    have hv : valB N N (2 + s) (2 + (s + 1)) = N - 4 - 2 * s := by
      unfold valB; split_ifs <;> omega
    rwa [hv] at h1

/-- **Main Theorem 5b (`Q_N ⊬ B_N ⊕ •` for all `N ≥ 3`)**:
No finite sequence of `R, T⁺` steps from `Q_N` strictly covers `B_N` below the top. -/
theorem QN_not_strict_BN {N : ℕ} (hN : 3 ≤ N) {S : Pat N} (hS : Pat.Stage (QPat N hN) S) :
    ¬ Pat.StrictCovered (BPat N hN) S := by
  have hInv : InvQ N S := by
    induction hS with
    | refl => exact invQ_QPat hN
    | step _ sd ih => exact invQ_step hN ih sd
  rintro ⟨f, hmono, hlt_top, hrel⟩
  have hBN := hasBN_of_hasBNFrom (hasBN_of_covered_BPat hN hmono hrel (tailLen N) le_rfl)
  have heq := hInv.2.2.2 _ hBN
  exact absurd (hlt_top ⟨2 + tailLen N, by change 2 + tailLen N < sizeB N; unfold sizeB; omega⟩)
    (by rw [heq]; exact lt_irrefl _)

/-! #### 3b. `B_N ⊬ Q_N` for All `N ≥ 3` -/

private def UniqFullBN (N : ℕ) (S : Pat N) (a₀ : Fin S.size) : Prop :=
  ∀ u z, HasBNFrom N S u (tailLen N) z → u = a₀

private def InvA (N : ℕ) (S : Pat N) (a₀ : Fin S.size) : Prop :=
  ∀ u v w : Fin S.size, u < v → v ≤ a₀ → v ≤ w →
    S.rel u w = N → N - 2 ≤ S.rel v w → S.rel v a₀ < N - 1

private def InvBAt (N : ℕ) (S : Pat N) (a₀ : Fin S.size) : Prop :=
  InvQ N S ∧ UniqFullBN N S a₀ ∧ InvA N S a₀

private def InvB (N : ℕ) (S : Pat N) : Prop := ∃ a₀ : Fin S.size, InvBAt N S a₀

private lemma hasBNFrom_emb_of_emb {N : ℕ} (hN : 3 ≤ N) {S : Pat N}
    (hNo : NoN_N1 N S) (hIn : InBound N S) (sd : Pat.StepData S) :
    ∀ {s : ℕ}, s ≤ tailLen N → ∀ {u : Fin sd.apply.size} {z : Fin S.size},
      HasBNFrom N sd.apply u s (sd.emb z) → ∃ u', u = sd.emb u' ∧ HasBNFrom N S u' s z
  | 0, _, u, z, ⟨v, huv, hvz, hN_uv, hN2_vz, hN1_uz⟩ => by
    change sd.stepRel u v = N at hN_uv
    change N - 2 ≤ sd.stepRel v (sd.emb z) at hN2_vz
    change N - 1 ≤ sd.stepRel u (sd.emb z) at hN1_uz
    have htop_le : sd.topVal ≤ N - 1 := by
      have := sd.topVal_le_k_sub; have := S.le_N sd.a sd.c; omega
    rcases sd.classify_spec u with ⟨x, rfl⟩ | ⟨i, rfl⟩ <;>
    rcases sd.classify_spec v with ⟨y, rfl⟩ | ⟨j, rfl⟩
    · rw [sd.stepRel_emb_emb] at hN_uv hN2_vz hN1_uz
      exact ⟨x, rfl, y, sd.emb_lt_emb_iff.mp huv, sd.emb_lt_emb_iff.mp hvz, hN_uv, hN2_vz, hN1_uz⟩
    · have hxd : x < sd.d := sd.emb_lt_ins_iff.mp huv
      by_cases hxa : x < sd.a
      · rw [sd.stepRel_emb_ins_lt hxa] at hN_uv
        have hdz : sd.d ≤ z := sd.ins_lt_emb_iff.mp hvz
        rw [sd.stepRel_ins_emb hdz] at hN2_vz
        have hac1 : N - 1 ≤ S.rel sd.a sd.c := by have := sd.topVal_le_k_sub; omega
        rcases (sd.hY_lo j).eq_or_lt with haYj | haYj
        · rw [← haYj] at hN_uv
          exact absurd ⟨hN_uv, hac1⟩ (hNo x sd.a sd.c hxa sd.hac)
        · exact absurd (no_mid_relN1_of_N_N2 hNo hxa haYj (sd.hY_hi j) hN_uv (by omega) hac1) id
      · have hax : sd.a ≤ x := le_of_not_gt hxa
        rw [sd.stepRel_emb_ins_ge hax hxd] at hN_uv
        have := S.le_N sd.a sd.d; omega
    · have hdy : sd.d ≤ y := sd.ins_lt_emb_iff.mp huv
      rw [sd.stepRel_ins_emb hdy] at hN_uv; omega
    · have hij : i < j := sd.ins_lt_ins_iff.mp huv
      rw [sd.stepRel_ins_ins] at hN_uv
      have hdz : sd.d ≤ z := sd.ins_lt_emb_iff.mp hvz
      rw [sd.stepRel_ins_emb hdz] at hN2_vz hN1_uz
      have hacN : S.rel sd.a sd.c = N := by
        have := sd.topVal_le_k_sub; have := S.le_N sd.a sd.c; omega
      have hBNc : HasBN N S 0 sd.c :=
        ⟨sd.Y i, sd.Y j, sd.hY_mono hij, sd.hY_hi j, hN_uv, by omega, by omega⟩
      have hle := hIn 0 (Nat.zero_le _) sd.c hBNc sd.a sd.hac
      simp [inBoundVal] at hle; omega
  | s + 1, hs, u, z, ⟨w, hwz, hw, hrel⟩ => by
    change N - 4 - 2 * s ≤ sd.stepRel w (sd.emb z) at hrel
    have hk_pos : 1 ≤ N - 4 - 2 * s := by unfold tailLen at hs; omega
    have hinB : inBoundVal N (s + 1) = N - 4 - 2 * s := by
      unfold inBoundVal; simp; omega
    rcases sd.classify_spec w with ⟨y, rfl⟩ | ⟨i, rfl⟩
    · rw [sd.stepRel_emb_emb] at hrel
      obtain ⟨u', rfl, hu'⟩ := hasBNFrom_emb_of_emb hN hNo hIn sd (by omega) hw
      exact ⟨u', rfl, y, sd.emb_lt_emb_iff.mp hwz, hu', hrel⟩
    · have hps : HasBN N S s (sd.Y i) := by
        simpa [proj_ins] using hasBN_proj hN hNo hIn sd (by omega) (hasBN_of_hasBNFrom hw)
      have hdz : sd.d ≤ z := sd.ins_lt_emb_iff.mp hwz
      rw [sd.stepRel_ins_emb hdz] at hrel
      have hBNc : HasBN N S (s + 1) sd.c := ⟨sd.Y i, sd.hY_hi i, hps, by omega⟩
      have hle := hIn (s + 1) hs sd.c hBNc sd.a sd.hac
      have htk := sd.topVal_le_k_sub
      rw [hinB] at hle; omega

private lemma uniqFullBN_step {N : ℕ} (hN : 3 ≤ N) {S : Pat N} {a₀ : Fin S.size}
    (hQ : InvQ N S) (hUniq : UniqFullBN N S a₀) (sd : Pat.StepData S) :
    UniqFullBN N sd.apply (sd.emb a₀) := by
  intro u z hFull
  have hQ' := invQ_step hN hQ sd
  have hz_top : z = sd.emb S.top := by
    rw [← sd.apply_top]
    exact hQ'.2.2.2 z (hasBN_of_hasBNFrom hFull)
  rw [hz_top] at hFull
  obtain ⟨u', rfl, hu'⟩ := hasBNFrom_emb_of_emb hN hQ.1 hQ.2.1 sd le_rfl hFull
  rw [hUniq u' S.top hu']

private lemma ins_relN1_forces_eq_a {N : ℕ} (hN : 3 ≤ N) {S : Pat N}
    (hNo : NoN_N1 N S) (sd : Pat.StepData S)
    {j : Fin sd.q} {z : Fin S.size} (hdz : sd.d ≤ z)
    (hN1 : N - 1 ≤ sd.stepRel (sd.ins j) (sd.emb z)) :
    sd.d = sd.a ∧ sd.Y j = sd.a ∧ N - 1 ≤ S.rel sd.a z := by
  rw [sd.stepRel_ins_emb hdz] at hN1
  have hda : sd.d = sd.a := by
    by_contra hne
    have had_lt : sd.a < sd.d := lt_of_le_of_ne sd.had (Ne.symm hne)
    have h1 := sd.topVal_le_h_sub had_lt
    have h2 := S.le_N sd.a sd.d
    omega
  have hacN : S.rel sd.a sd.c = N := by
    have := sd.topVal_le_k_sub; have := S.le_N sd.a sd.c; omega
  have hYj_eq : sd.Y j = sd.a := by
    rcases (sd.hY_lo j).eq_or_lt with h | hlt
    · exact h.symm
    · have haYjN : S.rel sd.a (sd.Y j) = N := by
        have := S.respect hlt.le (sd.hY_hi j).le
        have := S.le_N sd.a (sd.Y j)
        omega
      exact absurd ⟨haYjN, by omega⟩ (hNo sd.a (sd.Y j) sd.c hlt (sd.hY_hi j))
  refine ⟨hda, hYj_eq, ?_⟩
  rw [← hda]; omega

private lemma invA_step {N : ℕ} (hN : 3 ≤ N) {S : Pat N} {a₀ : Fin S.size}
    (hNo : NoN_N1 N S) (hInvA : InvA N S a₀) (sd : Pat.StepData S) :
    InvA N sd.apply (sd.emb a₀) := by
  intro u v w huv hva0 hvw hN_uw hN2_vw
  by_contra hge
  have hN1 : N - 1 ≤ sd.stepRel v (sd.emb a₀) := Nat.le_of_not_lt hge
  change sd.stepRel u w = N at hN_uw
  change N - 2 ≤ sd.stepRel v w at hN2_vw
  have htop_le : sd.topVal ≤ N - 1 := by
    have := sd.topVal_le_k_sub; have := S.le_N sd.a sd.c; omega
  rcases sd.classify_spec u with ⟨x, rfl⟩ | ⟨i, rfl⟩ <;>
  rcases sd.classify_spec w with ⟨y, rfl⟩ | ⟨l, rfl⟩
  · rw [sd.stepRel_emb_emb] at hN_uw
    rcases sd.classify_spec v with ⟨q, rfl⟩ | ⟨j, rfl⟩
    · rw [sd.stepRel_emb_emb] at hN2_vw hN1
      have := hInvA x q y (sd.emb_lt_emb_iff.mp huv) (sd.emb_le_emb_iff.mp hva0)
        (sd.emb_le_emb_iff.mp hvw) hN_uw hN2_vw
      omega
    · have hxd : x < sd.d := sd.emb_lt_ins_iff.mp huv
      have hda0 : sd.d ≤ a₀ := sd.ins_lt_emb_iff.mp (lt_of_le_of_ne hva0 (sd.emb_ne_ins a₀ j).symm)
      have hdy : sd.d ≤ y := sd.ins_lt_emb_iff.mp (lt_of_le_of_ne hvw (sd.emb_ne_ins y j).symm)
      obtain ⟨hda, hYj, haa0⟩ := ins_relN1_forces_eq_a hN hNo sd hda0 hN1
      rw [sd.stepRel_ins_emb hdy] at hN2_vw
      rw [hda] at hxd hda0 hdy hN2_vw
      have := hInvA x sd.a y hxd hda0 hdy hN_uw (by omega)
      omega
  · have hxd : x < sd.d := sd.emb_lt_ins_iff.mp (lt_of_lt_of_le huv hvw)
    by_cases hxa : x < sd.a
    · rw [sd.stepRel_emb_ins_lt hxa] at hN_uw
      rcases sd.classify_spec v with ⟨q, rfl⟩ | ⟨j, rfl⟩
      · have hxq : x < q := sd.emb_lt_emb_iff.mp huv
        have hqa0 : q ≤ a₀ := sd.emb_le_emb_iff.mp hva0
        have hqd : q < sd.d := sd.emb_lt_ins_iff.mp (lt_of_le_of_ne hvw (sd.emb_ne_ins q l))
        rw [sd.stepRel_emb_emb] at hN1
        by_cases hqa : q < sd.a
        · rw [sd.stepRel_emb_ins_lt hqa] at hN2_vw
          have := hInvA x q (sd.Y l) hxq hqa0 (le_trans hqa.le (sd.hY_lo l)) hN_uw hN2_vw
          omega
        · have haq : sd.a ≤ q := le_of_not_gt hqa
          rw [sd.stepRel_emb_ins_ge haq hqd] at hN2_vw
          have haq1 : N - 1 ≤ S.rel sd.a q := by
            have := S.respect haq hqd.le; omega
          have haa01 : N - 1 ≤ S.rel sd.a a₀ := by
            have := S.trans haq hqa0; omega
          have := hInvA x sd.a (sd.Y l) hxa (le_trans haq hqa0) (sd.hY_lo l) hN_uw (by omega)
          omega
      · have hda0 : sd.d ≤ a₀ := sd.ins_lt_emb_iff.mp (lt_of_le_of_ne hva0 (sd.emb_ne_ins a₀ j).symm)
        obtain ⟨hda, hYj, haa0⟩ := ins_relN1_forces_eq_a hN hNo sd hda0 hN1
        rw [sd.stepRel_ins_ins, hYj] at hN2_vw
        rw [hda] at hda0
        have := hInvA x sd.a (sd.Y l) hxa hda0 (sd.hY_lo l) hN_uw hN2_vw
        omega
    · have hax : sd.a ≤ x := le_of_not_gt hxa
      rw [sd.stepRel_emb_ins_ge hax hxd] at hN_uw
      have := S.le_N sd.a sd.d; omega
  · have hdy : sd.d ≤ y := sd.ins_lt_emb_iff.mp (lt_of_lt_of_le huv hvw)
    rw [sd.stepRel_ins_emb hdy] at hN_uw; omega
  · rcases sd.classify_spec v with ⟨q, rfl⟩ | ⟨j, rfl⟩
    · have hdq : sd.d ≤ q := sd.ins_lt_emb_iff.mp huv
      have hqd : q < sd.d := sd.emb_lt_ins_iff.mp (lt_of_le_of_ne hvw (sd.emb_ne_ins q l))
      exact absurd (lt_of_le_of_lt hdq hqd) (lt_irrefl _)
    · have hij : i < j := sd.ins_lt_ins_iff.mp huv
      have hda0 : sd.d ≤ a₀ := sd.ins_lt_emb_iff.mp (lt_of_le_of_ne hva0 (sd.emb_ne_ins a₀ j).symm)
      obtain ⟨_, hYj, _⟩ := ins_relN1_forces_eq_a hN hNo sd hda0 hN1
      have hYi_lt : sd.Y i < sd.a := hYj ▸ sd.hY_mono hij
      exact absurd (sd.hY_lo i) (not_le.mpr hYi_lt)

private lemma hasBN_BPat_eq {N : ℕ} (hN : 3 ≤ N) :
    ∀ {s : ℕ}, s ≤ tailLen N → ∀ {w : Fin (BPat N hN).size},
      HasBN N (BPat N hN) s w → w.val = 2 + s
  | 0, _, w, ⟨u, v, huv, hvw, hN_uv, hN2_vw, hN1_uw⟩ => by
    change valB N N u.val v.val = N at hN_uv
    change N - 2 ≤ valB N N v.val w.val at hN2_vw
    change N - 1 ≤ valB N N u.val w.val at hN1_uw
    have huv' : u.val < v.val := huv
    have hvw' : v.val < w.val := hvw
    unfold valB at hN_uv hN2_vw hN1_uw
    split_ifs at hN_uv <;> try omega
    all_goals split_ifs at hN2_vw <;> try omega
  | s + 1, hs, z, ⟨w, hwz, hw, hrel⟩ => by
    have hw_eq : w.val = 2 + s := hasBN_BPat_eq hN (by omega) hw
    have hwz' : w.val < z.val := hwz
    change N - 4 - 2 * s ≤ valB N N w.val z.val at hrel
    have hk_pos : 1 ≤ N - 4 - 2 * s := by unfold tailLen at hs; omega
    have hzv : valB N N w.val z.val = N - 2 - 2 * (z.val - 2) := by
      unfold valB; split_ifs <;> omega
    omega

private lemma hasBNFrom_BPat_u {N : ℕ} (hN : 3 ≤ N) :
    ∀ {s : ℕ}, s ≤ tailLen N → ∀ {u z : Fin (BPat N hN).size},
      HasBNFrom N (BPat N hN) u s z → u.val = 0
  | 0, _, u, z, ⟨v, huv, hvz, hN_uv, _, _⟩ => by
    change valB N N u.val v.val = N at hN_uv
    have huv' : u.val < v.val := huv
    unfold valB at hN_uv
    split_ifs at hN_uv <;> omega
  | s + 1, hs, u, z, ⟨w, _, hw, _⟩ => hasBNFrom_BPat_u hN (by omega) hw

private lemma invB_BPat {N : ℕ} (hN : 3 ≤ N) : InvB N (BPat N hN) := by
  refine ⟨⟨0, by change 0 < sizeB N; unfold sizeB; omega⟩, ⟨?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · -- NoN_N1
    intro u v w huv hvw ⟨h1, h2⟩
    change valB N N u.val v.val = N at h1
    change N - 1 ≤ valB N N v.val w.val at h2
    have huv' : u.val < v.val := huv
    have hvw' : v.val < w.val := hvw
    unfold valB at h1 h2
    split_ifs at h1 <;> try omega
    all_goals split_ifs at h2 <;> try omega
  · -- InBound
    intro s hs w hw a haw
    have hweq := hasBN_BPat_eq hN hs hw
    have haw' : a.val < w.val := haw
    change valB N N a.val w.val ≤ inBoundVal N s
    unfold valB inBoundVal; split_ifs <;> omega
  · -- OutBound
    intro s hs w hw y hwy
    have hweq := hasBN_BPat_eq hN hs hw
    have hwy' : w.val < y.val := hwy
    change valB N N w.val y.val ≤ outBoundVal N s
    unfold valB outBoundVal; split_ifs <;> omega
  · -- NoBNBelow
    intro w hw
    have hweq := hasBN_BPat_eq hN le_rfl hw
    ext
    change w.val = sizeB N - 1
    unfold sizeB; omega
  · -- UniqFullBN
    intro u z hFull
    ext
    exact hasBNFrom_BPat_u hN le_rfl hFull
  · -- InvA (vacuous since `u < v ≤ 0`)
    intro u v _ huv hva0
    have : u.val < v.val := huv
    have : v.val ≤ 0 := hva0
    omega

private lemma invB_step {N : ℕ} (hN : 3 ≤ N) {S : Pat N} (h : InvB N S) (sd : Pat.StepData S) :
    InvB N sd.apply := by
  rcases h with ⟨a₀, hQ, hUniq, hInvA⟩
  exact ⟨sd.emb a₀, invQ_step hN hQ sd, uniqFullBN_step hN hQ hUniq sd,
    invA_step hN hQ.1 hInvA sd⟩

/-- **Main Theorem 5c (`B_N ⊬ Q_N` for all `N ≥ 3`)**:
No finite sequence of `R, T⁺` steps from `B_N` covers `Q_N`. -/
theorem BN_not_covers_QN {N : ℕ} (hN : 3 ≤ N) {S : Pat N} (hS : Pat.Stage (BPat N hN) S) :
    ¬ Pat.Covered (QPat N hN) S := by
  have hInv : InvB N S := by
    induction hS with
    | refl => exact invB_BPat hN
    | step _ sd ih => exact invB_step hN ih sd
  rcases hInv with ⟨a₀, _, hUniq, hInvA⟩
  rintro ⟨f, hmono, hrel⟩
  -- Restrict `f` along `{1, 2, 4, 5, ...}` to get a covering of `BPat N hN` starting at `f 1`
  let g : Fin (BPat N hN).size → Fin (QPat N hN).size := fun i =>
    ⟨idxBQ i.val, by
      have hi : i.val < sizeB N := i.isLt
      change idxBQ i.val < sizeQ N
      unfold idxBQ sizeB sizeQ at *; split_ifs <;> omega⟩
  have hg_mono : ∀ {i j : Fin (BPat N hN).size}, i < j → g i < g j := fun {i j} hij =>
    Fin.mk_lt_mk.mpr (idxBQ_strictMono hij)
  have hg_rel : ∀ {i j : Fin (BPat N hN).size}, i < j →
      (BPat N hN).rel i j ≤ (QPat N hN).rel (g i) (g j) := fun {i j} _ =>
    valB_le_valQ_idxBQ
  have hfg_mono : ∀ {i j : Fin (BPat N hN).size}, i < j → f (g i) < f (g j) :=
    fun hij => hmono (hg_mono hij)
  have hfg_rel : ∀ {i j : Fin (BPat N hN).size}, i < j →
      (BPat N hN).rel i j ≤ S.rel (f (g i)) (f (g j)) :=
    fun hij => le_trans (hg_rel hij) (hrel (hg_mono hij))
  have hFull := hasBN_of_covered_BPat hN hfg_mono hfg_rel (tailLen N) le_rfl
  have hf1_eq : f ⟨1, by change 1 < sizeQ N; unfold sizeQ; omega⟩ = a₀ := by
    have h0 := hUniq _ _ hFull
    simpa [g, idxBQ] using h0
  have h01 : f ⟨0, by change 0 < sizeQ N; unfold sizeQ; omega⟩ <
      f ⟨1, by change 1 < sizeQ N; unfold sizeQ; omega⟩ := hmono (by simp [Fin.lt_def])
  have h13 : f ⟨1, by change 1 < sizeQ N; unfold sizeQ; omega⟩ <
      f ⟨3, by change 3 < sizeQ N; unfold sizeQ; omega⟩ := hmono (by simp [Fin.lt_def])
  have hr03 : S.rel (f ⟨0, by change 0 < sizeQ N; unfold sizeQ; omega⟩)
      (f ⟨3, by change 3 < sizeQ N; unfold sizeQ; omega⟩) = N := by
    have h1 := hrel (i := ⟨0, by change 0 < sizeQ N; unfold sizeQ; omega⟩)
      (j := ⟨3, by change 3 < sizeQ N; unfold sizeQ; omega⟩) (by simp [Fin.lt_def])
    have h2 := S.le_N (f ⟨0, by change 0 < sizeQ N; unfold sizeQ; omega⟩)
      (f ⟨3, by change 3 < sizeQ N; unfold sizeQ; omega⟩)
    change valQ N N 0 3 ≤ _ at h1
    simp [valQ] at h1; omega
  have hr13 : N - 2 ≤ S.rel (f ⟨1, by change 1 < sizeQ N; unfold sizeQ; omega⟩)
      (f ⟨3, by change 3 < sizeQ N; unfold sizeQ; omega⟩) := by
    have h1 := hrel (i := ⟨1, by change 1 < sizeQ N; unfold sizeQ; omega⟩)
      (j := ⟨3, by change 3 < sizeQ N; unfold sizeQ; omega⟩) (by simp [Fin.lt_def])
    change valQ N N 1 3 ≤ _ at h1
    simpa [valQ] using h1
  have hlt := hInvA _ _ _ h01 hf1_eq.le h13.le hr03 hr13
  rw [hf1_eq, S.refl a₀] at hlt
  omega

end SyntacticAllCN

#print axioms row_respect_pred
#print axioms cofChain_of_tower
#print axioms limit_source_reflection_tower
#print axioms hasCoverTop_QN_iff_BN
#print axioms canonicalValue_QN_eq_BN
#print axioms QN_covers_BN
#print axioms QN_not_strict_BN
#print axioms BN_not_covers_QN

end LogicUnity.CrossRepo.GeminiPatOrdRefuteAllCN
