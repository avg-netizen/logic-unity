import LogicUnity.CrossRepo.GeminiPatOrdLimitThreeAdditive

/-!
# Row 35 (`pattern-order` §8): Exact Threshold `r = m - 2` for Right Limit-Closure of `≤_m`

Settles the exact threshold question behind `lanes/main/agents-2026-12-23/pattern-order/NOTE.md`
section 8 (*"if `z ≤₃ δᵢ` and the `δᵢ` tend to `δ`, a `Π₂` statement true in `δ` need not hold
in the `δᵢ`, unless `δᵢ ≤₁ δ`"*), generalized to all rows `m ≥ 2`, all sub-row strengths
`0 ≤ r ≤ m`, and every pure or additive presentation `presents A b R` (`b : Bool`):

- **Positive law (`rowM_closed_right_of_cofinal_sub`)**: for every `m ≥ 2` and `r` with
  `m ≤ r + 2`, if `a < β` and `β` is a limit of points `δ < β` with `R m a δ ∧ R r δ β`,
  then `R m a β`. In particular, for `m = 3`, `R 3 a δ ∧ R 1 δ β` cofinally below `β`
  implies `R 3 a β` (`rowThree_closed_right_of_cofinal_rowOne`), confirming the `δᵢ ≤₁ δ`
  condition of `NOTE.md` §8 in both pure and additive presentations.
- **Negative sharpness law (`rowM_limit_with_rowR_sub_false_all`)**: for every `m ≥ 3`,
  `r + 3 ≤ m`, and `1 ≤ k ≤ m`, there exist `a < β < γ` with `β < ω₁` such that `β` is a
  limit of points `δ < β` with `R m a δ ∧ R r δ β`, `R k β γ`, and `¬ R m a β`.
  In particular, `r = m - 2` is sharp for every `m ≥ 3` (at `m = 4`, `δ ≤₁ β` does not
  suffice even with `R 4 β γ`).
- **Exact threshold equivalence (`limit_closure_threshold_iff`,
  `limit_closure_with_succ_threshold_iff`)**: in every presentation `presents A b R` with
  `A 1, …, A m` (`m ≥ 2`, `r ≤ m`), right limit-closure of `R m` along `R r`-cofinal
  sequences holds (with or without an `R m`-successor `γ > β`) if and only if `m ≤ r + 2`.
-/

namespace LogicUnity.CrossRepo.GeminiPatOrdLimitClosureThreshold

open Classical OriginalProblems.Patterns Ordinal Proofs.N27
open Proofs.N61 hiding push
open LogicUnity.CrossRepo.RnFirstPairWitness (push)
open LogicUnity.CrossRepo.GeminiPatOrdLimitThreeAdditive
  (row_left_of_both row_iSup_of_chain exists_row_between_alephOne)

private abbrev O := Ordinal.{0}
private abbrev PatMatrix := OriginalProblems.Patterns.Matrix
private noncomputable abbrev omegaOne : O := (Cardinal.aleph 1).ord

/-! ### 1. Positive Law: Right Limit-Closure of `R m` Along `R r`-Cofinal Sequences (`m ≤ r + 2`) -/

private lemma exists_bound_lt {k : ℕ} {β : O} (hβ : 0 < β) (w : Fin k → O) (hw : ∀ j, w j < β) :
    ∃ M < β, ∀ j, w j ≤ M := by
  induction k with
  | zero => exact ⟨0, hβ, fun j => j.elim0⟩
  | succ k ih =>
    obtain ⟨M, hMβ, hM⟩ := ih (fun j => w j.castSucc) (fun j => hw j.castSucc)
    refine ⟨max M (w (Fin.last k)), max_lt hMβ (hw (Fin.last k)), fun j => ?_⟩
    refine Fin.lastCases (le_max_right _ _) (fun i => (hM i).trans (le_max_left _ _)) j

/-- Right limit-closure of `R 1` (both pure and additive presentations). -/
theorem rowOne_closed_right_of_cofinal {R : Rows} {A : ℕ → Prop} {b : Bool}
    (hR : presents A b R) (hA1 : A 1) {a β : O} (hab : a < β)
    (hcof : ∀ q < β, ∃ δ, q < δ ∧ δ < β ∧ R 1 a δ) :
    R 1 a β := by
  have hβ0 : 0 < β := (zero_le : (0 : O) ≤ a).trans_lt hab
  refine (hR.2 1 Nat.zero_lt_one hA1 a β).mpr ⟨hab.le, fun blocks hlen n p hs v hv => ?_⟩
  rcases blocks with _ | ⟨k₁, bs⟩
  · simp [sigma]
  · have hbs : bs = [] := by
      simp at hlen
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
      exact (((hR.2 1 Nat.zero_lt_one hA1 a δ).1 hRaδ).2 [k₁] (by simp) n p hs v hv).2 ⟨w, hwδ, hnot⟩

private lemma sigma_equiv_of_row_or_zero {R : Rows} {A : ℕ → Prop} {b : Bool}
    (hR : presents A b R) {r : ℕ} (hAr : 1 ≤ r → A r) {δ β : O}
    (hRδβ : R r δ β) {rest : List ℕ} (hlen : rest.length ≤ r)
    {n : ℕ} {p : PatMatrix} (hs : p.inScope (rest.sum + n))
    {u : ℕ → O} (hu : ∀ i < n, u i < δ) :
    sigma R A b δ p rest u ↔ sigma R A b β p rest u := by
  rcases Nat.eq_or_lt_of_le (Nat.zero_le r) with rfl | hrpos
  · have hnil : rest = [] := List.eq_nil_of_length_eq_zero (Nat.le_zero.mp hlen)
    subst hnil
    simp [sigma]
  · exact ((hR.2 r hrpos (hAr hrpos) δ β).1 hRδβ).2 rest hlen n p hs u hu

/-- **General Positive Limit-Closure Law (`m ≥ 2`, `m ≤ r + 2`, pure or additive):**
If `a < β` and `β` is a limit of points `δ < β` with `R m a δ` and `R r δ β`, then `R m a β`. -/
theorem rowM_closed_right_of_cofinal_sub {R : Rows} {A : ℕ → Prop} {b : Bool}
    (hR : presents A b R) {m r : ℕ} (hm : 2 ≤ m) (hrm : m ≤ r + 2)
    (hAm : A m) (hAr : 1 ≤ r → A r)
    {a β : O} (hab : a < β)
    (hcof : ∀ q < β, ∃ δ, q < δ ∧ δ < β ∧ R m a δ ∧ R r δ β) :
    R m a β := by
  have hm1 : 1 ≤ m := by omega
  have hβ0 : 0 < β := (zero_le : (0 : O) ≤ a).trans_lt hab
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
      simp only [List.length_cons] at hlen
      omega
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
      have hδ1 : sigma R A b δ p (k₂ :: rest) (push k₁ w₁ v) := ⟨w₂, hw₂δ, hnot₂δ⟩
      have hlen1 : (k₂ :: rest).length ≤ m := by simp at hlen ⊢; omega
      exact hnot ((((hR.2 m hm1 hAm a δ).1 hRaδ).2 (k₂ :: rest) hlen1 (k₁ + n) p hs1
        (push k₁ w₁ v) hpw₁a).2 hδ1)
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

/-- **Row 35 (`pattern-order/NOTE.md` §8) positive confirmation:**
In every pure or additive presentation with `A 1, A 3`, if `β` is a limit of points `δ < β`
with `R 3 a δ` and `R 1 δ β`, then `R 3 a β`. -/
theorem rowThree_closed_right_of_cofinal_rowOne {R : Rows} {A : ℕ → Prop} {b : Bool}
    (hR : presents A b R) (hA1 : A 1) (hA3 : A 3) {a β : O} (hab : a < β)
    (hcof : ∀ q < β, ∃ δ, q < δ ∧ δ < β ∧ R 3 a δ ∧ R 1 δ β) :
    R 3 a β :=
  rowM_closed_right_of_cofinal_sub hR (by decide) (by decide) hA3 (fun _ => hA1) hab hcof

/-! ### 2. Hereditary Cofinal Chains `CofChain R r L δ` and Their `Π_r`-Encoding -/

/-- Hereditary cofinal chain of depth `r` inside `L` starting at `δ`:
- `r = 0`: `True`,
- `r = 1`: `∀ δ' < L, δ < δ' → R 1 δ δ'`,
- `r + 2`: `∀ q' < L, ∃ δ' < L, q' < δ' ∧ R (r + 2) δ δ' ∧ CofChain R r L δ'`. -/
def CofChain (R : Rows) : ℕ → O → O → Prop
  | 0, _, _ => True
  | 1, L, δ => ∀ δ' < L, δ < δ' → R 1 δ δ'
  | r + 2, L, δ => ∀ q' < L, ∃ δ' < L, q' < δ' ∧ R (r + 2) δ δ' ∧ CofChain R r L δ'

/-- In any limit ordinal `L` (`0 < L` and no largest element below `L`),
`CofChain R r L δ` implies `R r δ L`. -/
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

/-- Along any strictly increasing `ω`-chain with `∀ t, R m (δ t) (⨆ s, δ s)`,
every node satisfies `CofChain R r (⨆ s, δ s) (δ t)` for all `r ≤ m`. -/
private lemma cofChain_of_chain {R : Rows} {A : ℕ → Prop} {b : Bool}
    (hR : presents A b R) {m : ℕ} (hA : ∀ j, 1 ≤ j → j ≤ m → A j)
    {δ : ℕ → O} (hmono : StrictMono δ) (hrow : ∀ t, R m (δ t) (⨆ s, δ s)) :
    ∀ (r : ℕ), r ≤ m → ∀ t : ℕ, CofChain R r (⨆ s, δ s) (δ t)
  | 0, _, _ => trivial
  | 1, hrm, t => fun δ' hδ' hlt => by
    have hR1 : R 1 (δ t) (⨆ s, δ s) :=
      presented_row_down hR (hA 1 le_rfl hrm) (hA m (by omega) le_rfl) hrm (hrow t)
    exact rowOne_between hR (hA 1 le_rfl hrm) hlt.le hδ'.le hR1
  | r + 2, hrm, t => fun q' hq' => by
    obtain ⟨s, hs⟩ := Ordinal.lt_iSup_iff.mp hq'
    let u := max (t + 1) s
    have htu : t < u := Nat.lt_of_lt_of_le (Nat.lt_succ_self t) (le_max_left _ _)
    have hsu : s ≤ u := le_max_right _ _
    have hqu : q' < δ u := hs.trans_le (hmono.monotone hsu)
    have huβ : δ u < ⨆ i, δ i :=
      (hmono (Nat.lt_succ_self u)).trans_le (Ordinal.le_iSup δ (u + 1))
    have hRtu : R (r + 2) (δ t) (δ u) := by
      have hRtβ : R (r + 2) (δ t) (⨆ i, δ i) :=
        presented_row_down hR (hA (r + 2) (by omega) hrm) (hA m (by omega) le_rfl) hrm (hrow t)
      have hRuβ : R (r + 2) (δ u) (⨆ i, δ i) :=
        presented_row_down hR (hA (r + 2) (by omega) hrm) (hA m (by omega) le_rfl) hrm (hrow u)
      exact row_left_of_both hR (by omega) (hA (r + 2) (by omega) hrm)
        (hmono htu).le hRtβ hRuβ
    exact ⟨δ u, huβ, hqu, hRtu, cofChain_of_chain hR hA hmono hrow r (by omega) u⟩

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

/-- Combine a constant-above-`r` condition `C` with a `Π_r`-matrix `q` according to parity of `r`. -/
private def conjWithParity (r : ℕ) (C q : PatMatrix) : PatMatrix :=
  if r % 2 = 0 then .neg (.conj C (.neg q)) else .conj C q

private lemma conjWithParity_inScope {r n : ℕ} {C q : PatMatrix}
    (hC : C.inScope n) (hq : q.inScope n) : (conjWithParity r C q).inScope n := by
  unfold conjWithParity
  split <;> simp [OriginalProblems.Patterns.Matrix.inScope, hC, hq]

/-- Recursive `Π_r`-matrix for `CofChain R r L δ` (with `δ` at index `r` after `r` pushes). -/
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

/-- Full `Σ_{r+3}`-matrix for `∃ x < L, ∀ q < L, ∃ δ < L, q < δ ∧ R m x δ ∧ CofChain R r L δ`. -/
private def fullMat (m r : ℕ) : PatMatrix :=
  conjWithParity r (.conj (.neg (.le r (r + 1))) (.row m (r + 2) r)) (cofMat r)

private lemma fullMat_inScope (m r : ℕ) :
    (fullMat m r).inScope ((List.replicate (r + 3) 1).sum + 0) := by
  have hsum : (List.replicate (r + 3) 1).sum + 0 = r + 3 := by simp
  rw [hsum]
  unfold fullMat
  apply conjWithParity_inScope
  · simp only [OriginalProblems.Patterns.Matrix.inScope]; omega
  · exact cofMat_inScope r (r + 3) (by omega)

/-- Helper: `push 1` iterated `r` times shifts indices `≥ r` by `r`. -/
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
        refine eval_shift_const hL P p q r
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
    simp [cofMat, CofChain, sigma, OriginalProblems.Patterns.Matrix.eval]
  | 1, hA, v => by
    simp only [List.replicate_succ, List.replicate_zero]
    rw [sigma_one_iff]
    simp only [sigma, cofMat, CofChain, OriginalProblems.Patterns.Matrix.eval,
      not_exists, not_and, not_not, hA 1 le_rfl le_rfl, true_and]
    refine forall_congr' fun δ' => imp_congr_right fun _ => ?_
    have h0 : push 1 (fun _ : Fin 1 => δ') v 0 = δ' := by simp [push]
    have h1 : push 1 (fun _ : Fin 1 => δ') v 1 = v 0 := by simp [push]
    rw [h0, h1]
    simp only [not_le]
  | r + 2, hA, v => by
    have hrep : List.replicate (r + 2) 1 = 1 :: 1 :: List.replicate r 1 := rfl
    rw [hrep, sigma_one_iff]
    simp only [not_exists, not_and, not_not, CofChain]
    refine forall_congr' fun q' => imp_congr_right fun _ => ?_
    rw [sigma_one_iff]
    refine exists_congr fun δ' => and_congr_right fun _ => ?_
    let v' := push 1 (fun _ : Fin 1 => δ') (push 1 (fun _ : Fin 1 => q') v)
    have hv'0 : v' 0 = δ' := by simp [v', push]
    have hv'1 : v' 1 = q' := by simp [v', push]
    have hv'2 : v' 2 = v 0 := by simp [v', push]
    have hP : ¬ sigma R A b L (cofMat (r + 2)) (List.replicate r 1) v' ↔
        (q' < δ' ∧ R (r + 2) (v 0) δ') ∧ ¬ sigma R A b L (cofMat r) (List.replicate r 1) v' := by
      refine eval_shift_const hL (q' < δ' ∧ R (r + 2) (v 0) δ') (cofMat (r + 2)) (cofMat r) r v' ?_
      intro w hw
      have hwr : w r = δ' := by simpa [hv'0] using hw r le_rfl
      have hwr1 : w (r + 1) = q' := by simpa [hv'1] using hw (r + 1) (by omega)
      have hwr2 : w (r + 2) = v 0 := by simpa [hv'2] using hw (r + 2) (by omega)
      constructor
      · intro hev
        simp only [cofMat, conjWithParity, hev, ↓reduceIte,
          OriginalProblems.Patterns.Matrix.eval, not_not, hwr, hwr1, hwr2,
          hA (r + 2) (by omega) le_rfl, true_and, not_le]
      · intro hodd
        have hne : ¬ (r % 2 = 0) := by omega
        simp only [cofMat, conjWithParity, hne, ↓reduceIte,
          OriginalProblems.Patterns.Matrix.eval, hwr, hwr1, hwr2,
          hA (r + 2) (by omega) le_rfl, true_and, not_le]
    rw [hP, sigma_cofMat_iff hL r (fun j hj1 hjr => hA j hj1 (by omega)) v', hv'0]
    tauto

private lemma sigma_fullMat_iff {R : Rows} {A : ℕ → Prop} {b : Bool} {L : O} (hL : 0 < L)
    {m r : ℕ} (hrm : r + 3 ≤ m) (hA : ∀ j, 1 ≤ j → j ≤ m → A j) :
    sigma R A b L (fullMat m r) (List.replicate (r + 3) 1) (fun _ => 0) ↔
      ∃ x < L, ∀ q < L, ∃ δ < L, q < δ ∧ R m x δ ∧ CofChain R r L δ := by
  have hrep : List.replicate (r + 3) 1 = 1 :: 1 :: 1 :: List.replicate r 1 := rfl
  rw [hrep, sigma_one_iff]
  refine exists_congr fun x => and_congr_right fun _ => ?_
  rw [sigma_one_iff]
  simp only [not_exists, not_and, not_not]
  refine forall_congr' fun q => imp_congr_right fun _ => ?_
  rw [sigma_one_iff]
  refine exists_congr fun δ => and_congr_right fun _ => ?_
  let v' := push 1 (fun _ : Fin 1 => δ) (push 1 (fun _ : Fin 1 => q) (push 1 (fun _ : Fin 1 => x) (fun _ => 0)))
  have hv'0 : v' 0 = δ := by simp [v', push]
  have hv'1 : v' 1 = q := by simp [v', push]
  have hv'2 : v' 2 = x := by simp [v', push]
  have hP : ¬ sigma R A b L (fullMat m r) (List.replicate r 1) v' ↔
      (q < δ ∧ R m x δ) ∧ ¬ sigma R A b L (cofMat r) (List.replicate r 1) v' := by
    refine eval_shift_const hL (q < δ ∧ R m x δ) (fullMat m r) (cofMat r) r v' ?_
    intro w hw
    have hwr : w r = δ := by simpa [hv'0] using hw r le_rfl
    have hwr1 : w (r + 1) = q := by simpa [hv'1] using hw (r + 1) (by omega)
    have hwr2 : w (r + 2) = x := by simpa [hv'2] using hw (r + 2) (by omega)
    constructor
    · intro hev
      simp only [fullMat, conjWithParity, hev, ↓reduceIte,
        OriginalProblems.Patterns.Matrix.eval, not_not, hwr, hwr1, hwr2,
        hA m (by omega) le_rfl, true_and, not_le]
    · intro hodd
      have hne : ¬ (r % 2 = 0) := by omega
      simp only [fullMat, conjWithParity, hne, ↓reduceIte,
        OriginalProblems.Patterns.Matrix.eval, hwr, hwr1, hwr2,
        hA m (by omega) le_rfl, true_and, not_le]
  rw [hP, sigma_cofMat_iff hL r (fun j hj1 hjr => hA j hj1 (by omega)) v', hv'0]
  tauto

/-! ### 3. Negative Sharpness Law (`r + 3 ≤ m`) and Exact Threshold Equivalence -/

/-- Ordinals `β` that are limits of `R m`-successors of some `a < β` carrying a hereditary
`CofChain R r β δ`, and have a strict `R k`-successor `γ > β`. -/
def LimitOfRowMWithSubChain (R : Rows) (m r k : ℕ) : Set O :=
  {β | (∃ a < β, ∀ q < β, ∃ δ < β, q < δ ∧ R m a δ ∧ CofChain R r β δ) ∧
       (∃ γ, β < γ ∧ R k β γ)}

private lemma iSup_lt_omegaOne {f : ℕ → O} (hf : ∀ t, f t < omegaOne) :
    (⨆ t, f t) < omegaOne := by
  apply Ordinal.lift_iSup_lt_of_lt_cof
  · have hreg : (Cardinal.aleph 1).IsRegular := Cardinal.isRegular_aleph_one
    rw [← Ordinal.lift_cof, hreg.cof_ord]
    simp
  · exact hf

/-- Unconditional non-emptiness of `LimitOfRowMWithSubChain R m r k` below `ω₁`
for every pure or additive presentation `presents A b R` (`r ≤ m`, `1 ≤ k ≤ m`). -/
theorem limitOfRowMWithSubChain_nonempty_all {R : Rows} {A : ℕ → Prop} {b : Bool}
    (hR : presents A b R) {m r k : ℕ} (hm : 1 ≤ m) (hrm : r ≤ m) (hk1 : 1 ≤ k) (hkm : k ≤ m)
    (hA : ∀ j, 1 ≤ j → j ≤ m → A j) :
    ∃ β < omegaOne, LimitOfRowMWithSubChain R m r k β := by
  have hAm : A m := hA m hm le_rfl
  have hAk : A k := hA k hk1 hkm
  have h0 : (0 : O) < omegaOne := Cardinal.ord_pos.mpr (Cardinal.aleph_pos 1)
  obtain ⟨a, _, ha_lt, hRa⟩ := exists_row_between_alephOne hR hm hAm h0
  let step : {x : O // x < omegaOne} → {x : O // x < omegaOne ∧ R m x omegaOne} :=
    fun x =>
      let h := exists_row_between_alephOne hR hm hAm x.2
      ⟨Classical.choose h, (Classical.choose_spec h).2.1, (Classical.choose_spec h).2.2⟩
  let seq : ℕ → {x : O // x < omegaOne ∧ R m x omegaOne} :=
    Nat.rec (step ⟨a, ha_lt⟩) (fun _ prev => step ⟨prev.1, prev.2.1⟩)
  let δ : ℕ → O := fun t => (seq t).1
  have hδ_lt : ∀ t, δ t < omegaOne := fun t => (seq t).2.1
  have hδ_row : ∀ t, R m (δ t) omegaOne := fun t => (seq t).2.2
  have ha_lt_δ0 : a < δ 0 :=
    (Classical.choose_spec (exists_row_between_alephOne hR hm hAm ha_lt)).1
  have hδ_mono : StrictMono δ := strictMono_nat_of_lt_succ fun t =>
    (Classical.choose_spec (exists_row_between_alephOne hR hm hAm (hδ_lt t))).1
  let β : O := ⨆ t, δ t
  have hβ_lt : β < omegaOne := iSup_lt_omegaOne hδ_lt
  have hRβ : R m β omegaOne := row_iSup_of_chain hR hm hAm hδ_mono hδ_lt hδ_row
  have hδ_to_β : ∀ t, R m (δ t) β := fun t =>
    row_left_of_both hR hm hAm (Ordinal.le_iSup δ t) (hδ_row t) hRβ
  have ha_lt_β : a < β := ha_lt_δ0.trans_le (Ordinal.le_iSup δ 0)
  refine ⟨β, hβ_lt, ⟨a, ha_lt_β, fun q hq => ?_⟩,
    ⟨omegaOne, hβ_lt, presented_row_down hR hAk hAm hkm hRβ⟩⟩
  obtain ⟨t, ht⟩ := Ordinal.lt_iSup_iff.mp hq
  have hδt_lt_β : δ t < β := (hδ_mono (Nat.lt_succ_self t)).trans_le (Ordinal.le_iSup δ (t + 1))
  have ha_le_δt : a ≤ δ t := ha_lt_δ0.le.trans (hδ_mono.monotone (Nat.zero_le t))
  exact ⟨δ t, hδt_lt_β, ht, row_left_of_both hR hm hAm ha_le_δt hRa (hδ_row t),
    cofChain_of_chain hR hA hδ_mono hδ_to_β r hrm t⟩

/-- **General Negative Sharpness Law (`r + 3 ≤ m`, pure or additive):**
In every presentation `presents A b R` with `A 1, …, A m`, for all `r + 3 ≤ m` and `1 ≤ k ≤ m`,
there exist `a < β < γ` with `β < ω₁` such that `β` is a limit of points `δ < β` with
`R m a δ ∧ R r δ β`, `R k β γ`, and `¬ R m a β`. -/
theorem rowM_limit_with_rowR_sub_false_all {R : Rows} {A : ℕ → Prop} {b : Bool}
    (hR : presents A b R) {m r k : ℕ} (hr : r + 3 ≤ m) (hk1 : 1 ≤ k) (hkm : k ≤ m)
    (hA : ∀ j, 1 ≤ j → j ≤ m → A j) :
    ∃ a β γ : O, a < β ∧ β < γ ∧ β < omegaOne ∧
      (∀ q < β, ∃ δ, q < δ ∧ δ < β ∧ R m a δ ∧ R r δ β) ∧
      R k β γ ∧
      ¬ R m a β := by
  have hm : 1 ≤ m := by omega
  have hrm : r ≤ m := by omega
  obtain ⟨β₀, hβ₀_lt, hβ₀_mem⟩ := limitOfRowMWithSubChain_nonempty_all hR hm hrm hk1 hkm hA
  have hne : (LimitOfRowMWithSubChain R m r k).Nonempty := ⟨β₀, hβ₀_mem⟩
  let β := WellFounded.min Ordinal.lt_wf (LimitOfRowMWithSubChain R m r k) hne
  have hβ_mem : LimitOfRowMWithSubChain R m r k β :=
    WellFounded.min_mem Ordinal.lt_wf (LimitOfRowMWithSubChain R m r k) hne
  have hβ_min : ∀ α, LimitOfRowMWithSubChain R m r k α → β ≤ α := fun α hα =>
    le_of_not_gt (WellFounded.not_lt_min Ordinal.lt_wf (LimitOfRowMWithSubChain R m r k) hα)
  have hβ_lt : β < omegaOne := (hβ_min β₀ hβ₀_mem).trans_lt hβ₀_lt
  obtain ⟨⟨a, haβ, hcof⟩, ⟨γ, hβγ, hRβγ⟩⟩ := hβ_mem
  have hβlim : ∀ q < β, ∃ y < β, q < y := fun q hq => by
    obtain ⟨δ, hδβ, hqδ, _, _⟩ := hcof q hq
    exact ⟨δ, hδβ, hqδ⟩
  have hβ0 : 0 < β := (zero_le : (0 : O) ≤ a).trans_lt haβ
  refine ⟨a, β, γ, haβ, hβγ, hβ_lt, fun q hq => ?_, hRβγ, ?_⟩
  · obtain ⟨δ, hδβ, hqδ, hRaδ, hcr⟩ := hcof q hq
    exact ⟨δ, hqδ, hδβ, hRaδ,
      cofChain_implies_row hR hβlim r (fun j hj1 hjr => hA j hj1 (by omega)) hδβ hcr⟩
  · intro hRaβ
    have hAm : A m := hA m hm le_rfl
    have hAk : A k := hA k hk1 hkm
    have ha0 : 0 < a := (strict_row_source_isLimit hR hm hAm haβ hRaβ).bot_lt
    have hsat_β : sigma R A b β (fullMat m r) (List.replicate (r + 3) 1) (fun _ => 0) :=
      (sigma_fullMat_iff hβ0 hr hA).2 ⟨a, haβ, hcof⟩
    have hsat_a : sigma R A b a (fullMat m r) (List.replicate (r + 3) 1) (fun _ => 0) :=
      (((hR.2 m hm hAm a β).1 hRaβ).2 (List.replicate (r + 3) 1) (by simp; omega) 0
        (fullMat m r) (fullMat_inScope m r) (fun _ => 0)
        (fun _ hi => absurd hi (Nat.not_lt_zero _))).2 hsat_β
    obtain ⟨x₀, hx₀a, hx₀_cof⟩ := (sigma_fullMat_iff ha0 hr hA).1 hsat_a
    obtain ⟨δ₁, _, haδ₁, hRaδ₁, _⟩ := hcof a haβ
    have ha_mem : LimitOfRowMWithSubChain R m r k a :=
      ⟨⟨x₀, hx₀a, hx₀_cof⟩, ⟨δ₁, haδ₁, presented_row_down hR hAk hAm hkm hRaδ₁⟩⟩
    exact haβ.not_ge (hβ_min a ha_mem)

/-- **Exact Threshold Equivalence (without successor `γ`):**
In every pure or additive presentation `presents A b R` with `A 1, …, A m` (`m ≥ 2`, `r ≤ m`),
right limit-closure of `R m` along `R r`-cofinal sequences holds if and only if `m ≤ r + 2`. -/
theorem limit_closure_threshold_iff {R : Rows} {A : ℕ → Prop} {b : Bool}
    (hR : presents A b R) {m r : ℕ} (hm : 2 ≤ m) (hrm : r ≤ m)
    (hA : ∀ j, 1 ≤ j → j ≤ m → A j) :
    (∀ a β : O, a < β →
      (∀ q < β, ∃ δ, q < δ ∧ δ < β ∧ R m a δ ∧ R r δ β) → R m a β) ↔ m ≤ r + 2 := by
  constructor
  · intro h
    by_contra hlt
    have hr3 : r + 3 ≤ m := by omega
    obtain ⟨a, β, _, hab, _, _, hcof, _, hnot⟩ :=
      rowM_limit_with_rowR_sub_false_all hR (k := m) hr3 (by omega) le_rfl hA
    exact hnot (h a β hab hcof)
  · intro hle a β hab hcof
    exact rowM_closed_right_of_cofinal_sub hR hm hle (hA m (by omega) le_rfl)
      (fun hr => hA r hr hrm) hab hcof

/-- **Exact Threshold Equivalence (with an `R m`-successor `γ > β`):**
Adding `β < γ ∧ R m β γ` does not change the threshold `m ≤ r + 2`. -/
theorem limit_closure_with_succ_threshold_iff {R : Rows} {A : ℕ → Prop} {b : Bool}
    (hR : presents A b R) {m r : ℕ} (hm : 2 ≤ m) (hrm : r ≤ m)
    (hA : ∀ j, 1 ≤ j → j ≤ m → A j) :
    (∀ a β γ : O, a < β → β < γ → R m β γ →
      (∀ q < β, ∃ δ, q < δ ∧ δ < β ∧ R m a δ ∧ R r δ β) → R m a β) ↔ m ≤ r + 2 := by
  constructor
  · intro h
    by_contra hlt
    have hr3 : r + 3 ≤ m := by omega
    obtain ⟨a, β, γ, hab, hbg, _, hcof, hRβγ, hnot⟩ :=
      rowM_limit_with_rowR_sub_false_all hR (k := m) hr3 (by omega) le_rfl hA
    exact hnot (h a β γ hab hbg hRβγ hcof)
  · intro hle a β _ hab _ _ hcof
    exact rowM_closed_right_of_cofinal_sub hR hm hle (hA m (by omega) le_rfl)
      (fun hr => hA r hr hrm) hab hcof

/-- Concrete `m = 4, r = 1` sharpness corollary (pure and additive):
`R 4 a δ ∧ R 1 δ β` cofinally below `β`, even with `R 4 β γ`, does not imply `R 4 a β`. -/
theorem rowFour_limit_with_rowOne_sub_false_all {R : Rows} {A : ℕ → Prop} {b : Bool}
    (hR : presents A b R) (hA : ∀ j, 1 ≤ j → j ≤ 4 → A j) :
    ∃ a β γ : O, a < β ∧ β < γ ∧ β < omegaOne ∧
      (∀ q < β, ∃ δ, q < δ ∧ δ < β ∧ R 4 a δ ∧ R 1 δ β) ∧
      R 4 β γ ∧
      ¬ R 4 a β :=
  rowM_limit_with_rowR_sub_false_all hR (m := 4) (r := 1) (k := 4) le_rfl (by decide) le_rfl hA

#print axioms rowOne_closed_right_of_cofinal
#print axioms rowM_closed_right_of_cofinal_sub
#print axioms rowThree_closed_right_of_cofinal_rowOne
#print axioms cofChain_implies_row
#print axioms limitOfRowMWithSubChain_nonempty_all
#print axioms rowM_limit_with_rowR_sub_false_all
#print axioms limit_closure_threshold_iff
#print axioms limit_closure_with_succ_threshold_iff
#print axioms rowFour_limit_with_rowOne_sub_false_all

end LogicUnity.CrossRepo.GeminiPatOrdLimitClosureThreshold
