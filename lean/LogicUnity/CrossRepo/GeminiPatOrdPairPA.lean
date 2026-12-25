import LogicUnity.CrossRepo.RoadPatMatRefl
import LogicUnity.CrossRepo.RnGeneralCoreHierarchy

/-!
# Row 35 (`pattern-order`, sections 7–8): Exact Equality `e(P_i) = e(A_i)` for All Four Open 5-Point Pairs and the New Sound Limit-Source Rule

Settles the open semantic question of `lanes/main/agents-2026-12-23/pattern-order/NOTE.md`
section 8 (and all four open 5-point pairs of section 7):

For the main pair `P = (0,0,0)(1,1,0)(2,2,1)(3,1,1)(3,3,0)` vs `A = (0,0,0)(1,1,1)(2,2,0)`
(and the other three open 5-point pairs `(P₂, A₂)`, `(P₃, A₃)`, `(P₄, A₄)`), we prove
**`e(P_i) = e(A_i)`** unconditionally — not only in the canonical order-3 presentation
`canon (· ≤ 3) false`, but in **every** pure or additive presentation `presents A b R`
with `A 1, …, A m` (`m ≥ 3`), via a single general sound rule:

## The Limit-Source Reflection Rule (`limit_source_reflection`)

In any presentation `presents A b R` (`b : Bool`, `m ≥ 3`, `A 1, A 2, A m`), if
`a₀ < a₁ < a₂` with `R m a₀ a₁` and `R 1 a₁ a₂`, then for any bound `bnd < a₀` there
exists `p₀` with `bnd < p₀ < a₀` such that:
1. `a₀` is a limit of `R m`-successors of `p₀`,
2. `R 2 p₀ a₀` (by `rowTwo_closed_right_of_cofinal`),
3. for every `d` with `R 2 a₀ d`, `d` is also a limit of `R m`-successors of `p₀`
   (by `piTwo_cofinalRowM_up`).

Consequently:
- Every covering of `A₁, A₂, A₃, A₄` extends to a covering of `P₁, P₂, P₃, P₄` with the
  **exact same top** in every presentation `presents A b R` (`m ≥ 3`).
- `canonicalValue m (patternP_i m) = canonicalValue m (patternA_i m)` for all `m ≥ 3`
  and `i ∈ {1, 2, 3, 4}` (in particular at `m = 3`, settling `e(P) = e(A)`).
-/

namespace LogicUnity.CrossRepo.GeminiPatOrdPairPA

open Classical OriginalProblems.Patterns Ordinal Proofs.N27
open Proofs.N61 hiding push
open LogicUnity.CrossRepo.RnFirstPairWitness (push)
open LogicUnity.CrossRepo.RnGeneralCoreHierarchy
  (coreBoundN canonicalValue_lt_coreBoundN all_row_coreAgreement_N)

private abbrev O := Ordinal.{0}

/-! ### 1. General Laws: Limit Closure of `R 2`, `Π₂`-Transfer of Cofinal `R m`, and Limit-Source Reflection -/

private lemma exists_bound_lt {k : ℕ} {β : O} (hβ : 0 < β) (w : Fin k → O) (hw : ∀ j, w j < β) :
    ∃ M < β, ∀ j, w j ≤ M := by
  induction k with
  | zero => exact ⟨0, hβ, fun j => j.elim0⟩
  | succ k ih =>
    obtain ⟨M, hMβ, hM⟩ := ih (fun j => w j.castSucc) (fun j => hw j.castSucc)
    refine ⟨max M (w (Fin.last k)), max_lt hMβ (hw (Fin.last k)), fun j => ?_⟩
    refine Fin.lastCases (le_max_right _ _) (fun i => (hM i).trans (le_max_left _ _)) j

/-- **Limit closure of `R 2` (both pure and additive presentations).**
If `a < β` and `β` is a limit of `R 2`-successors of `a`, then `R 2 a β`. -/
theorem rowTwo_closed_right_of_cofinal {R : Rows} {A : ℕ → Prop} {b : Bool}
    (hR : presents A b R) (hA2 : A 2) {a β : O} (hab : a < β)
    (hcof : ∀ q < β, ∃ δ, q < δ ∧ δ < β ∧ R 2 a δ) :
    R 2 a β := by
  have hβ0 : 0 < β := (zero_le : (0 : O) ≤ a).trans_lt hab
  refine (hR.2 2 (by decide) hA2 a β).mpr ⟨hab.le, fun blocks hlen n p hs v hv => ?_⟩
  rcases blocks with _ | ⟨k₁, _ | ⟨k₂, bs⟩⟩
  · simp [sigma]
  · constructor
    · rintro ⟨w, hw, hnot⟩
      exact ⟨w, fun j => (hw j).trans hab, hnot⟩
    · rintro ⟨w, hw, hnot⟩
      obtain ⟨M, hMβ, hM⟩ := exists_bound_lt hβ0 w hw
      obtain ⟨δ, hMδ, _, hRaδ⟩ := hcof (max a M) (max_lt hab hMβ)
      have hwδ : ∀ j, w j < δ := fun j => (hM j).trans_lt ((le_max_right a M).trans_lt hMδ)
      have hδ : sigma R A b δ p [k₁] v := ⟨w, hwδ, hnot⟩
      exact (((hR.2 2 (by decide) hA2 a δ).1 hRaδ).2 [k₁] (by simp) n p hs v hv).2 hδ
  · have hbs : bs = [] := by
      simp at hlen
      cases bs with
      | nil => rfl
      | cons _ _ => simp at hlen
    subst hbs
    constructor
    · rintro ⟨w₁, hw₁, hnot⟩
      refine ⟨w₁, fun j => (hw₁ j).trans hab, fun hβ1 => ?_⟩
      rcases hβ1 with ⟨w₂, hw₂, hnot₂⟩
      obtain ⟨M, hMβ, hM⟩ := exists_bound_lt hβ0 w₂ hw₂
      obtain ⟨δ, hMδ, _, hRaδ⟩ := hcof (max a M) (max_lt hab hMβ)
      have hw₂δ : ∀ j, w₂ j < δ := fun j => (hM j).trans_lt ((le_max_right a M).trans_lt hMδ)
      have hδ1 : sigma R A b δ p [k₂] (push k₁ w₁ v) := ⟨w₂, hw₂δ, hnot₂⟩
      have hs1 : p.inScope (([k₂] : List ℕ).sum + (k₁ + n)) := by
        have : ([k₂] : List ℕ).sum + (k₁ + n) = ([k₁, k₂] : List ℕ).sum + n := by simp; omega
        rwa [this]
      have hpw₁ : ∀ i < k₁ + n, push k₁ w₁ v i < a := fun i hi => by
        unfold push; split
        · exact hw₁ _
        · exact hv _ (by omega)
      exact hnot ((((hR.2 2 (by decide) hA2 a δ).1 hRaδ).2 [k₂] (by simp)
        (k₁ + n) p hs1 (push k₁ w₁ v) hpw₁).2 hδ1)
    · rintro ⟨w₁, hw₁, hnot⟩
      obtain ⟨M, hMβ, hM⟩ := exists_bound_lt hβ0 w₁ hw₁
      obtain ⟨δ, hMδ, hδβ, hRaδ⟩ := hcof (max a M) (max_lt hab hMβ)
      have hw₁δ : ∀ j, w₁ j < δ := fun j => (hM j).trans_lt ((le_max_right a M).trans_lt hMδ)
      have hδ : sigma R A b δ p [k₁, k₂] v := by
        refine ⟨w₁, hw₁δ, fun hδ1 => hnot ?_⟩
        rcases hδ1 with ⟨w₂, hw₂, hnot₂⟩
        exact ⟨w₂, fun j => (hw₂ j).trans hδβ, hnot₂⟩
      exact (((hR.2 2 (by decide) hA2 a δ).1 hRaδ).2 [k₁, k₂] (by simp) n p hs v hv).2 hδ

private lemma sigma_one_iff {R : Rows} {A : ℕ → Prop} {b : Bool} {L : O}
    (p : Matrix) (bs : List ℕ) (v : ℕ → O) :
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

/-- Matrix for `¬ (q < δ ∧ R m x δ)` with variables `0 ↦ δ`, `1 ↦ q`, `2 ↦ x`. -/
private def cofinalRowMMat (m : ℕ) : Matrix :=
  .neg (.conj (.neg (.le 0 1)) (.row m 2 0))

/-- Matrix for `¬ ((bnd < x) ∧ (q < δ ∧ R m x δ))` — actually for bounded `Σ₃`:
inner `∃ δ, q < δ ∧ R m x δ` is preserved by `cofinalRowMMat m`, and to enforce `bnd < x`
we use a `Matrix` with variables `0 ↦ δ`, `1 ↦ q`, `2 ↦ x`, `3 ↦ bnd`.
Wait: `∃ x < L, bnd < x ∧ ∀ q < L, ∃ δ < L, q < δ ∧ R m x δ` is equivalent to
`∃ x < L, ∀ q < L, ∃ δ < L, bnd < x ∧ q < δ ∧ R m x δ` (for `L > 0`)! -/
private def bndCofinalRowMMat (m : ℕ) : Matrix :=
  .neg (.conj (.neg (.le 2 3)) (.conj (.neg (.le 0 1)) (.row m 2 0)))

private lemma cofinalRowMMat_inScope2 (m : ℕ) :
    (cofinalRowMMat m).inScope (([1, 1] : List ℕ).sum + 1) := by
  simp only [cofinalRowMMat, Matrix.inScope, List.sum_cons, List.sum_nil]
  omega

private lemma bndCofinalRowMMat_inScope (m : ℕ) :
    (bndCofinalRowMMat m).inScope (([1, 1, 1] : List ℕ).sum + 1) := by
  simp only [bndCofinalRowMMat, Matrix.inScope, List.sum_cons, List.sum_nil]
  omega

private lemma sigma_cofinalRowM_piTwo_iff {R : Rows} {A : ℕ → Prop} {b : Bool}
    {m : ℕ} (hAm : A m) (L x : O) :
    sigma R A b L (cofinalRowMMat m) [1, 1] (fun _ => x) ↔
      ∃ q < L, ∀ δ < L, ¬ (q < δ ∧ R m x δ) := by
  rw [sigma_one_iff]
  refine exists_congr fun q => and_congr_right fun _ => ?_
  rw [sigma_one_iff]
  simp only [not_exists, not_and]
  refine forall_congr' fun δ => imp_congr_right fun _ => ?_
  simp only [sigma, cofinalRowMMat, Matrix.eval, not_not, not_le, hAm, true_and]
  have h0 : push 1 (fun _ : Fin 1 => δ) (push 1 (fun _ : Fin 1 => q) (fun _ => x)) 0 = δ := by simp [push]
  have h1 : push 1 (fun _ : Fin 1 => δ) (push 1 (fun _ : Fin 1 => q) (fun _ => x)) 1 = q := by simp [push]
  have h2 : push 1 (fun _ : Fin 1 => δ) (push 1 (fun _ : Fin 1 => q) (fun _ => x)) 2 = x := by simp [push]
  rw [h0, h1, h2]
  tauto

private lemma sigma_bndCofinalRowM_iff {R : Rows} {A : ℕ → Prop} {b : Bool}
    {m : ℕ} (hAm : A m) (L bnd : O) (hL : 0 < L) :
    sigma R A b L (bndCofinalRowMMat m) [1, 1, 1] (fun _ => bnd) ↔
      ∃ x < L, bnd < x ∧ ∀ q < L, ∃ δ < L, q < δ ∧ R m x δ := by
  rw [sigma_one_iff]
  refine exists_congr fun x => and_congr_right fun _ => ?_
  rw [sigma_one_iff]
  simp only [not_exists, not_and, not_not]
  have hinner : ∀ q, sigma R A b L (bndCofinalRowMMat m) [1]
      (push 1 (fun _ : Fin 1 => q) (push 1 (fun _ : Fin 1 => x) (fun _ => bnd))) ↔
      ∃ δ < L, bnd < x ∧ q < δ ∧ R m x δ := by
    intro q
    rw [sigma_one_iff]
    refine exists_congr fun δ => and_congr_right fun _ => ?_
    simp only [sigma, bndCofinalRowMMat, Matrix.eval, not_not, not_le, hAm, true_and]
    have h0 : push 1 (fun _ : Fin 1 => δ) (push 1 (fun _ : Fin 1 => q) (push 1 (fun _ : Fin 1 => x) (fun _ => bnd))) 0 = δ := by simp [push]
    have h1 : push 1 (fun _ : Fin 1 => δ) (push 1 (fun _ : Fin 1 => q) (push 1 (fun _ : Fin 1 => x) (fun _ => bnd))) 1 = q := by simp [push]
    have h2 : push 1 (fun _ : Fin 1 => δ) (push 1 (fun _ : Fin 1 => q) (push 1 (fun _ : Fin 1 => x) (fun _ => bnd))) 2 = x := by simp [push]
    have h3 : push 1 (fun _ : Fin 1 => δ) (push 1 (fun _ : Fin 1 => q) (push 1 (fun _ : Fin 1 => x) (fun _ => bnd))) 3 = bnd := by simp [push]
    rw [h0, h1, h2, h3]
  simp only [hinner]
  constructor
  · intro h
    obtain ⟨δ, _, hbnd, _, _⟩ := h 0 hL
    exact ⟨hbnd, fun q hq => by
      obtain ⟨δ', hδ', _, hqδ', hR'⟩ := h q hq
      exact ⟨δ', hδ', hqδ', hR'⟩⟩
  · rintro ⟨hbnd, h⟩ q hq
    obtain ⟨δ, hδ, hqδ, hR'⟩ := h q hq
    exact ⟨δ, hδ, hbnd, hqδ, hR'⟩

/-- **`Π₂`-upward transfer of cofinal `R m`-successors (both pure and additive).**
If `p₀ < a`, `R 2 a d`, and `a` is a limit of `R m`-successors of `p₀`, then `d` is
also a limit of `R m`-successors of `p₀`. -/
theorem piTwo_cofinalRowM_up {R : Rows} {A : ℕ → Prop} {b : Bool}
    (hR : presents A b R) {m : ℕ} (hA2 : A 2) (hAm : A m)
    {p₀ a d : O} (hp₀a : p₀ < a) (hR2 : R 2 a d)
    (hcof : ∀ q < a, ∃ δ < a, q < δ ∧ R m p₀ δ) :
    ∀ q < d, ∃ δ < d, q < δ ∧ R m p₀ δ := by
  intro q hqd
  by_contra hnone
  push Not at hnone
  have hsat_d : sigma R A b d (cofinalRowMMat m) [1, 1] (fun _ => p₀) :=
    (sigma_cofinalRowM_piTwo_iff hAm d p₀).2 ⟨q, hqd, fun δ hδ h => hnone δ hδ h.1 h.2⟩
  have hsat_a : sigma R A b a (cofinalRowMMat m) [1, 1] (fun _ => p₀) :=
    (((hR.2 2 (by decide) hA2 a d).1 hR2).2 [1, 1] (by simp) 1
      (cofinalRowMMat m) (cofinalRowMMat_inScope2 m) (fun _ => p₀)
      (fun _ _ => hp₀a)).2 hsat_d
  obtain ⟨q₀, hq₀a, hq₀_none⟩ := (sigma_cofinalRowM_piTwo_iff hAm a p₀).1 hsat_a
  obtain ⟨δ, hδa, hq₀δ, hRδ⟩ := hcof q₀ hq₀a
  exact hq₀_none δ hδa ⟨hq₀δ, hRδ⟩

/-- **The New Sound Limit-Source Reflection Rule (pure or additive, all `m ≥ 3`).**
If `a₀ < a₁ < a₂`, `R m a₀ a₁`, and `R 1 a₁ a₂`, then above any `bnd < a₀` there exists
`p₀` with `bnd < p₀ < a₀` such that:
1. `a₀` is a limit of `R m`-successors of `p₀`,
2. `R 2 p₀ a₀`,
3. every `d` with `R 2 a₀ d` is also a limit of `R m`-successors of `p₀`. -/
theorem limit_source_reflection {R : Rows} {A : ℕ → Prop} {b : Bool}
    (hR : presents A b R) {m : ℕ} (hm : 3 ≤ m) (hA1 : A 1) (hA2 : A 2) (hAm : A m)
    {a₀ a₁ a₂ bnd : O} (hbnd : bnd < a₀) (h01 : a₀ < a₁) (h12 : a₁ < a₂)
    (hR01 : R m a₀ a₁) (hR12 : R 1 a₁ a₂) :
    ∃ p₀ : O, bnd < p₀ ∧ p₀ < a₀ ∧
      R 2 p₀ a₀ ∧
      (∀ q < a₀, ∃ δ < a₀, q < δ ∧ R m p₀ δ) ∧
      (∀ d, R 2 a₀ d → ∀ q < d, ∃ δ < d, q < δ ∧ R m p₀ δ) := by
  have ha₀_pos : 0 < a₀ := (zero_le : (0 : O) ≤ bnd).trans_lt hbnd
  have ha₁_pos : 0 < a₁ := ha₀_pos.trans h01
  -- Step 1: `a₁` is a limit of `R m`-successors of `a₀` (by `R 1 a₁ a₂`).
  have hcof_a₁ : ∀ q < a₁, ∃ δ < a₁, q < δ ∧ R m a₀ δ := by
    intro q hq
    let mat1 : Matrix := .neg (.conj (.neg (.le 0 1)) (.row m 2 0))
    have hmat1_in : mat1.inScope (([1] : List ℕ).sum + 2) := by
      simp only [mat1, Matrix.inScope, List.sum_cons, List.sum_nil]; omega
    let v : ℕ → O := fun i => if i = 0 then q else a₀
    have hv : ∀ i < 2, v i < a₁ := fun i hi => by
      by_cases h0 : i = 0
      · simp [v, h0, hq]
      · simp [v, h0, h01]
    have hiff : ∀ L : O, sigma R A b L mat1 [1] v ↔ ∃ δ < L, q < δ ∧ R m a₀ δ := by
      intro L
      rw [sigma_one_iff]
      refine exists_congr fun δ => and_congr_right fun _ => ?_
      simp only [sigma, mat1, Matrix.eval, not_not, not_le, hAm, true_and]
      have h0 : push 1 (fun _ : Fin 1 => δ) v 0 = δ := by simp [push]
      have h1 : push 1 (fun _ : Fin 1 => δ) v 1 = q := by simp [push, v]
      have h2 : push 1 (fun _ : Fin 1 => δ) v 2 = a₀ := by simp [push, v]
      rw [h0, h1, h2]
    have hsat₂ : sigma R A b a₂ mat1 [1] v := (hiff a₂).2 ⟨a₁, h12, hq, hR01⟩
    have hsat₁ : sigma R A b a₁ mat1 [1] v :=
      (((hR.2 1 (by decide) hA1 a₁ a₂).1 hR12).2 [1] (by simp) 2 mat1 hmat1_in v hv).2 hsat₂
    exact (hiff a₁).1 hsat₁
  -- Step 2: Reflect `∃ x > bnd, ∀ q, ∃ δ > q, R m x δ` (Σ₃) from `a₁` to `a₀` via `R m a₀ a₁`.
  have hsat_a₁ : sigma R A b a₁ (bndCofinalRowMMat m) [1, 1, 1] (fun _ => bnd) :=
    (sigma_bndCofinalRowM_iff hAm a₁ bnd ha₁_pos).2 ⟨a₀, h01, hbnd, hcof_a₁⟩
  have hsat_a₀ : sigma R A b a₀ (bndCofinalRowMMat m) [1, 1, 1] (fun _ => bnd) :=
    (((hR.2 m (by omega) hAm a₀ a₁).1 hR01).2 [1, 1, 1] (by simp; omega) 1
      (bndCofinalRowMMat m) (bndCofinalRowMMat_inScope m) (fun _ => bnd)
      (fun _ _ => hbnd)).2 hsat_a₁
  obtain ⟨p₀, hp₀a₀, hbndp₀, hcof_a₀⟩ := (sigma_bndCofinalRowM_iff hAm a₀ bnd ha₀_pos).1 hsat_a₀
  -- Step 3: `R 2 p₀ a₀` by limit closure of `R 2`.
  have hR2_p₀a₀ : R 2 p₀ a₀ :=
    rowTwo_closed_right_of_cofinal hR hA2 hp₀a₀ fun q hq => by
      obtain ⟨δ, hδa₀, hqδ, hRm⟩ := hcof_a₀ q hq
      exact ⟨δ, hqδ, hδa₀, presented_row_down hR hA2 hAm (by omega) hRm⟩
  -- Step 4: `Π₂`-upward transfer to any `d` with `R 2 a₀ d`.
  exact ⟨p₀, hbndp₀, hp₀a₀, hR2_p₀a₀, hcof_a₀, fun d hR2d =>
    piTwo_cofinalRowM_up hR hA2 hAm hp₀a₀ hR2d hcof_a₀⟩

/-- Unbounded version of `limit_source_reflection`: no lower bound `bnd` is needed because
`R m a₀ a₁` with `a₀ < a₁` already forces `0 < a₀`. -/
theorem limit_source_reflection_exists {R : Rows} {A : ℕ → Prop} {b : Bool}
    (hR : presents A b R) {m : ℕ} (hm : 3 ≤ m) (hA1 : A 1) (hA2 : A 2) (hAm : A m)
    {a₀ a₁ a₂ : O} (h01 : a₀ < a₁) (h12 : a₁ < a₂)
    (hR01 : R m a₀ a₁) (hR12 : R 1 a₁ a₂) :
    ∃ p₀ : O, p₀ < a₀ ∧
      R 2 p₀ a₀ ∧
      (∀ q < a₀, ∃ δ < a₀, q < δ ∧ R m p₀ δ) ∧
      (∀ d, R 2 a₀ d → ∀ q < d, ∃ δ < d, q < δ ∧ R m p₀ δ) := by
  have ha₀_pos : 0 < a₀ :=
    (strict_row_source_isLimit hR (by omega) hAm h01 hR01).bot_lt
  obtain ⟨p₀, _, hp₀, hR2, hcof, hup⟩ :=
    limit_source_reflection hR hm hA1 hA2 hAm ha₀_pos h01 h12 hR01 hR12
  exact ⟨p₀, hp₀, hR2, hcof, hup⟩

/-! ### 2. The Four Open 5-Point Pairs `(P₁..P₄, A₁..A₄)` of `pattern-order/NOTE.md` Sections 7–8 -/

/-- `P₁ = (0,0,0)(1,1,0)(2,2,1)(3,1,1)(3,3,0)` (main pair of section 8), generalized to `m ≥ 3`. -/
private def relP1 (k i j : ℕ) : Bool :=
  if 3 ≤ k then
    decide (i = j ∨ (i = 1 ∧ j = 2) ∨ (i = 0 ∧ j = 3))
  else if k = 2 then
    decide (i = j ∨ (i = 0 ∧ j ≤ 4) ∨ (i = 1 ∧ (j = 2 ∨ j = 4)) ∨ (i = 2 ∧ j = 4))
  else
    decide (i = j ∨ (i ≤ j ∧ i ≤ 2))

/-- `A₁ = (0,0,0)(1,1,1)(2,2,0)` (`a₀ ≤_m a₁ ≤₂ a₂`). -/
private def relA1 (k i j : ℕ) : Bool :=
  if 3 ≤ k then
    decide (i = j ∨ (i = 0 ∧ j = 1))
  else
    decide (i ≤ j)

/-- `P₂ = (0,0,0)(1,1,0)(2,2,1)(3,1,1)(3,2,0)` (section 7, second open pair). -/
private def relP2 (k i j : ℕ) : Bool :=
  if 3 ≤ k then
    decide (i = j ∨ (i = 1 ∧ j = 2) ∨ (i = 0 ∧ j = 3))
  else if k = 2 then
    decide (i = j ∨ (i = 0 ∧ j ≤ 4) ∨ (i = 1 ∧ (j = 2 ∨ j = 4)))
  else
    decide (i = j ∨ (i ≤ j ∧ i ≤ 2))

/-- `A₂ = (0,0,0)(1,1,1)(2,1,0)` (`a₀ ≤_m a₁`, `a₁ ≤₁ a₂`, `a₀ ≤₂ a₂`). -/
private def relA2 (k i j : ℕ) : Bool :=
  if 3 ≤ k then
    decide (i = j ∨ (i = 0 ∧ j = 1))
  else if k = 2 then
    decide (i = j ∨ (i = 0 ∧ j ≤ 2))
  else
    decide (i ≤ j)

/-- `P₃ = (0,0,0)(1,1,0)(2,2,1)(3,1,1)(3,2,1)` (section 7, third open pair). -/
private def relP3 (k i j : ℕ) : Bool :=
  if 3 ≤ k then
    decide (i = j ∨ (i = 1 ∧ (j = 2 ∨ j = 4)) ∨ (i = 0 ∧ j = 3))
  else if k = 2 then
    decide (i = j ∨ (i = 0 ∧ j ≤ 4) ∨ (i = 1 ∧ (j = 2 ∨ j = 4)))
  else
    decide (i = j ∨ (i ≤ j ∧ i ≤ 2))

/-- `A₃ = (0,0,0)(1,1,1)(2,1,1)` (`a₀ ≤_m a₁`, `a₁ ≤₁ a₂`, `a₀ ≤_m a₂`). -/
private def relA3 (k i j : ℕ) : Bool :=
  if 3 ≤ k then
    decide (i = j ∨ (i = 0 ∧ j ≤ 2))
  else if k = 2 then
    decide (i = j ∨ (i = 0 ∧ j ≤ 2))
  else
    decide (i ≤ j)

/-- `P₄ = (0,0,0)(1,1,0)(2,1,1)(2,2,1)(3,0,0)` (section 7, fourth open pair). -/
private def relP4 (k i j : ℕ) : Bool :=
  if 3 ≤ k then
    decide (i = j ∨ (i = 0 ∧ j = 2) ∨ (i = 1 ∧ j = 3))
  else if k = 2 then
    decide (i = j ∨ (i = 0 ∧ j ≤ 3) ∨ (i = 1 ∧ j = 3))
  else
    decide (i = j ∨ (i ≤ j ∧ (i ≤ 1 ∨ (i = 3 ∧ j = 4))))

/-- `A₄ = (0,0,0)(1,1,1)(2,0,0)` (`a₀ ≤_m a₁`, `a₁ ≤₁ a₂`). -/
private def relA4 (k i j : ℕ) : Bool :=
  if 3 ≤ k then
    decide (i = j ∨ (i = 0 ∧ j = 1))
  else if k = 2 then
    decide (i = j ∨ (i = 0 ∧ j = 1))
  else
    decide (i ≤ j)

@[irreducible] noncomputable def patternP1 (m : ℕ) : ℕ := encodeMatrix m 5 relP1
@[irreducible] noncomputable def patternA1 (m : ℕ) : ℕ := encodeMatrix m 3 relA1
@[irreducible] noncomputable def patternP2 (m : ℕ) : ℕ := encodeMatrix m 5 relP2
@[irreducible] noncomputable def patternA2 (m : ℕ) : ℕ := encodeMatrix m 3 relA2
@[irreducible] noncomputable def patternP3 (m : ℕ) : ℕ := encodeMatrix m 5 relP3
@[irreducible] noncomputable def patternA3 (m : ℕ) : ℕ := encodeMatrix m 3 relA3
@[irreducible] noncomputable def patternP4 (m : ℕ) : ℕ := encodeMatrix m 5 relP4
@[irreducible] noncomputable def patternA4 (m : ℕ) : ℕ := encodeMatrix m 3 relA4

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

private lemma valid_of_const_above3 (n : ℕ) (hn : 0 < n) (relF : ℕ → ℕ → ℕ → Bool)
    (hconst : ∀ k, 3 ≤ k → ∀ i < n, ∀ j < n, relF k i j = relF 3 i j)
    (h1 : checkStep n (fun x y => decide (x ≤ y)) (relF 1) = true)
    (h2 : checkStep n (relF 1) (relF 2) = true)
    (h3 : checkStep n (relF 2) (relF 3) = true)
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
      · have hr3 : 3 ≤ r := by omega
        have hr1_3 : 3 ≤ r + 1 := by omega
        rw [hconst (r + 1) hr1_3 x hx x hx, hconst (r + 1) hr1_3 x hx y hy,
            hconst (r + 1) hr1_3 y hy z hz, hconst (r + 1) hr1_3 x hx z hz,
            hconst r hr3 x hx y hy, hconst r hr3 y hy z hz]
        have H := checkStep_spec h3 hx hy hz
        exact ⟨H.1, id, H.2.2.1, fun hxy _ _ => hxy⟩

theorem patternP1_valid {m : ℕ} (_hm : 3 ≤ m) : pattern m (patternP1 m) := by
  unfold patternP1
  exact valid_of_const_above3 5 (by decide) relP1
    (fun k hk i _ j _ => by simp [relP1, hk]) rfl rfl rfl

theorem patternA1_valid {m : ℕ} (_hm : 3 ≤ m) : pattern m (patternA1 m) := by
  unfold patternA1
  exact valid_of_const_above3 3 (by decide) relA1
    (fun k hk i _ j _ => by simp [relA1, hk]) rfl rfl rfl

theorem patternP2_valid {m : ℕ} (_hm : 3 ≤ m) : pattern m (patternP2 m) := by
  unfold patternP2
  exact valid_of_const_above3 5 (by decide) relP2
    (fun k hk i _ j _ => by simp [relP2, hk]) rfl rfl rfl

theorem patternA2_valid {m : ℕ} (_hm : 3 ≤ m) : pattern m (patternA2 m) := by
  unfold patternA2
  exact valid_of_const_above3 3 (by decide) relA2
    (fun k hk i _ j _ => by simp [relA2, hk]) rfl rfl rfl

theorem patternP3_valid {m : ℕ} (_hm : 3 ≤ m) : pattern m (patternP3 m) := by
  unfold patternP3
  exact valid_of_const_above3 5 (by decide) relP3
    (fun k hk i _ j _ => by simp [relP3, hk]) rfl rfl rfl

theorem patternA3_valid {m : ℕ} (_hm : 3 ≤ m) : pattern m (patternA3 m) := by
  unfold patternA3
  exact valid_of_const_above3 3 (by decide) relA3
    (fun k hk i _ j _ => by simp [relA3, hk]) rfl rfl rfl

theorem patternP4_valid {m : ℕ} (_hm : 3 ≤ m) : pattern m (patternP4 m) := by
  unfold patternP4
  exact valid_of_const_above3 5 (by decide) relP4
    (fun k hk i _ j _ => by simp [relP4, hk]) rfl rfl rfl

theorem patternA4_valid {m : ℕ} (_hm : 3 ≤ m) : pattern m (patternA4 m) := by
  unfold patternA4
  exact valid_of_const_above3 3 (by decide) relA4
    (fun k hk i _ j _ => by simp [relA4, hk]) rfl rfl rfl

/-! ### 3. Exact Covering-Top Equivalence for All Four Pairs in Every Presentation `presents A b R` -/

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

/-- Helper: construct a 5-point vector `Fin (size (encodeMatrix m 5 relF)) → O`. -/
private def vec5 {m : ℕ} {relF : ℕ → ℕ → ℕ → Bool} (x0 x1 x2 x3 x4 : O) :
    Fin (size (encodeMatrix m 5 relF)) → O := fun i =>
  match i.val with
  | 0 => x0
  | 1 => x1
  | 2 => x2
  | 3 => x3
  | _ => x4

/-- Helper: construct a 3-point vector `Fin (size (encodeMatrix m 3 relF)) → O`. -/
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

/-- Helper: top element of a covering `f : Fin (size c) → O`. -/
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
    (hcheck : ∀ k, 1 ≤ k → k ≤ m → ∀ iv jv : ℕ, (hi : iv < n) → (hj : jv < n) →
      relF k iv jv = true →
      R k (f ⟨iv, by rw [size_encodeMatrix]; exact hi⟩)
          (f ⟨jv, by rw [size_encodeMatrix]; exact hj⟩)) :
    covers R m (encodeMatrix m n relF) f := by
  refine ⟨hsm, fun k hk i j hij => ?_⟩
  rcases Nat.eq_or_lt_of_le (Nat.zero_le k) with rfl | hkpos
  · have hle : i ≤ j := by simpa [rel] using hij
    exact (hR.1 (f i) (f j)).2 (hsm.monotone hle)
  · have hi : i.val < n := lt_of_lt_of_eq i.isLt (size_encodeMatrix m n relF)
    have hj : j.val < n := lt_of_lt_of_eq j.isLt (size_encodeMatrix m n relF)
    rw [rel_encodeMatrix m n relF hkpos hk hi hj] at hij
    exact hcheck k hkpos hk i.val j.val hi hj hij

/-- **Pair 1 (`P₁` vs `A₁`, main pair of `pattern-order/NOTE.md` section 8):**
In every pure or additive presentation `presents A b R` with `A 1, …, A m` (`m ≥ 3`),
`patternP1 m` and `patternA1 m` have the exact same set of covering tops. -/
theorem hasCoverTop_P1_iff_A1 {R : Rows} {A : ℕ → Prop} {b : Bool}
    (hR : presents A b R) {m : ℕ} (hm : 3 ≤ m) (hA : ∀ r, 1 ≤ r → r ≤ m → A r) (γ : O) :
    HasCoverTop R m (patternP1 m) γ ↔ HasCoverTop R m (patternA1 m) γ := by
  have hA1 : A 1 := hA 1 le_rfl (by omega)
  have hA2 : A 2 := hA 2 (by decide) (by omega)
  have hAm : A m := hA m (by omega) le_rfl
  constructor
  · rintro ⟨f, hcov, hgr⟩
    unfold patternP1 at f hcov hgr
    have hsz : size (encodeMatrix m 5 relP1) = 5 := size_encodeMatrix m 5 relP1
    let i1 : Fin (size (encodeMatrix m 5 relP1)) := ⟨1, by omega⟩
    let i2 : Fin (size (encodeMatrix m 5 relP1)) := ⟨2, by omega⟩
    let i4 : Fin (size (encodeMatrix m 5 relP1)) := ⟨4, by omega⟩
    have h12 : f i1 < f i2 := hcov.1 (Fin.mk_lt_mk.2 (by decide))
    have h24 : f i2 < f i4 := hcov.1 (Fin.mk_lt_mk.2 (by decide))
    have htop : f i4 = γ := by
      have := top_eq_last (by omega : 0 < size (encodeMatrix m 5 relP1)) hcov.1 hgr
      simpa [i4, hsz] using this
    unfold patternA1
    refine ⟨vec3 (f i1) (f i2) (f i4), ?_, htop ▸ isGreatest_vec3 h12 h24⟩
    refine covers_of_rel_check hR (vec3_strictMono h12 h24) fun k hk1 hkm iv jv hi hj hij => ?_
    simp only [vec3]
    by_cases hk3 : 3 ≤ k
    · simp only [relA1, hk3, ↓reduceIte, decide_eq_true_eq] at hij
      rcases hij with rfl | ⟨rfl, rfl⟩
      · exact row_refl_local hR hk1 (hA k hk1 hkm) _
      · exact cov_rel hcov hk1 hkm (by decide : 1 < 5) (by decide : 2 < 5) (by simp [relP1, hk3])
    · have hk12 : k = 1 ∨ k = 2 := by omega
      simp only [relA1, hk3, ↓reduceIte, decide_eq_true_eq] at hij
      interval_cases iv <;> interval_cases jv <;> try omega
      · exact row_refl_local hR hk1 (hA k hk1 hkm) _
      · exact cov_rel hcov hk1 hkm (by decide : 1 < 5) (by decide : 2 < 5)
          (by rcases hk12 with rfl | rfl <;> decide)
      · exact cov_rel hcov hk1 hkm (by decide : 1 < 5) (by decide : 4 < 5)
          (by rcases hk12 with rfl | rfl <;> decide)
      · exact row_refl_local hR hk1 (hA k hk1 hkm) _
      · exact cov_rel hcov hk1 hkm (by decide : 2 < 5) (by decide : 4 < 5)
          (by rcases hk12 with rfl | rfl <;> decide)
      · exact row_refl_local hR hk1 (hA k hk1 hkm) _
  · rintro ⟨g, hcov, hgr⟩
    unfold patternA1 at g hcov hgr
    have hsz : size (encodeMatrix m 3 relA1) = 3 := size_encodeMatrix m 3 relA1
    let j0 : Fin (size (encodeMatrix m 3 relA1)) := ⟨0, by omega⟩
    let j1 : Fin (size (encodeMatrix m 3 relA1)) := ⟨1, by omega⟩
    let j2 : Fin (size (encodeMatrix m 3 relA1)) := ⟨2, by omega⟩
    let a0 := g j0; let a1 := g j1; let a2 := g j2
    have h01 : a0 < a1 := hcov.1 (Fin.mk_lt_mk.2 (by decide))
    have h12 : a1 < a2 := hcov.1 (Fin.mk_lt_mk.2 (by decide))
    have htop : a2 = γ := by
      have := top_eq_last (by omega : 0 < size (encodeMatrix m 3 relA1)) hcov.1 hgr
      simpa [a2, j2, hsz] using this
    have hRm01 : R m a0 a1 :=
      cov_rel hcov (by omega) le_rfl (by decide : 0 < 3) (by decide : 1 < 3) (by simp [relA1, hm])
    have hR212 : R 2 a1 a2 :=
      cov_rel hcov (by decide) (by omega) (by decide : 1 < 3) (by decide : 2 < 3) (by decide)
    have hR112 : R 1 a1 a2 := presented_row_down hR hA1 hA2 (by decide) hR212
    have hR201 : R 2 a0 a1 := presented_row_down hR hA2 hAm (by omega) hRm01
    have hR202 : R 2 a0 a2 := row_trans_local hR (by decide) hA2 hR201 hR212
    obtain ⟨p0, hp0a0, hR2p0a0, _, hup⟩ :=
      limit_source_reflection_exists hR hm hA1 hA2 hAm h01 h12 hRm01 hR112
    obtain ⟨p3, hp3a2, ha1p3, hRmp0p3⟩ := hup a2 hR202 a1 h12
    have hR1a1p3 : R 1 a1 p3 := rowOne_between hR hA1 ha1p3.le hp3a2.le hR112
    have hR2p0a1 : R 2 p0 a1 := row_trans_local hR (by decide) hA2 hR2p0a0 hR201
    have hR2p0a2 : R 2 p0 a2 := row_trans_local hR (by decide) hA2 hR2p0a0 hR202
    have hR2p0p3 : R 2 p0 p3 := presented_row_down hR hA2 hAm (by omega) hRmp0p3
    have hR1a0a1 : R 1 a0 a1 := presented_row_down hR hA1 hA2 (by decide) hR201
    have hR1a0p3 : R 1 a0 p3 := row_trans_local hR le_rfl hA1 hR1a0a1 hR1a1p3
    unfold patternP1
    refine ⟨vec5 p0 a0 a1 p3 a2, ?_, htop ▸ isGreatest_vec5 hp0a0 h01 ha1p3 hp3a2⟩
    refine covers_of_rel_check hR (vec5_strictMono hp0a0 h01 ha1p3 hp3a2) fun k hk1 hkm iv jv hi hj hij => ?_
    simp only [vec5]
    by_cases hk3 : 3 ≤ k
    · simp only [relP1, hk3, ↓reduceIte, decide_eq_true_eq] at hij
      rcases hij with rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact row_refl_local hR hk1 (hA k hk1 hkm) _
      · exact presented_row_down hR (hA k hk1 hkm) hAm hkm hRm01
      · exact presented_row_down hR (hA k hk1 hkm) hAm hkm hRmp0p3
    · by_cases hk2 : k = 2
      · subst hk2
        simp only [relP1, show ¬ (3 ≤ 2) by decide, ↓reduceIte, decide_eq_true_eq] at hij
        interval_cases iv <;> interval_cases jv <;> simp at hij
        all_goals first
          | exact row_refl_local hR (by decide) hA2 _
          | exact hR2p0a0 | exact hR2p0a1 | exact hR2p0p3 | exact hR2p0a2
          | exact hR201 | exact hR202 | exact hR212
      · have hk1' : k = 1 := by omega
        subst hk1'
        simp only [relP1, show ¬ (3 ≤ 1) by decide, show (1 : ℕ) ≠ 2 by decide, ↓reduceIte,
          decide_eq_true_eq] at hij
        interval_cases iv <;> interval_cases jv <;> simp at hij
        all_goals first
          | exact row_refl_local hR le_rfl hA1 _
          | exact presented_row_down hR hA1 hA2 (by decide) hR2p0a0
          | exact presented_row_down hR hA1 hA2 (by decide) hR2p0a1
          | exact presented_row_down hR hA1 hA2 (by decide) hR2p0p3
          | exact presented_row_down hR hA1 hA2 (by decide) hR2p0a2
          | exact hR1a0a1 | exact hR1a0p3
          | exact presented_row_down hR hA1 hA2 (by decide) hR202
          | exact hR1a1p3 | exact hR112

/-- **Pair 2 (`P₂` vs `A₂`, section 7):**
In every pure or additive presentation `presents A b R` with `A 1, …, A m` (`m ≥ 3`),
`patternP2 m` and `patternA2 m` have the exact same set of covering tops. -/
theorem hasCoverTop_P2_iff_A2 {R : Rows} {A : ℕ → Prop} {b : Bool}
    (hR : presents A b R) {m : ℕ} (hm : 3 ≤ m) (hA : ∀ r, 1 ≤ r → r ≤ m → A r) (γ : O) :
    HasCoverTop R m (patternP2 m) γ ↔ HasCoverTop R m (patternA2 m) γ := by
  have hA1 : A 1 := hA 1 le_rfl (by omega)
  have hA2 : A 2 := hA 2 (by decide) (by omega)
  have hAm : A m := hA m (by omega) le_rfl
  constructor
  · rintro ⟨f, hcov, hgr⟩
    unfold patternP2 at f hcov hgr
    have hsz : size (encodeMatrix m 5 relP2) = 5 := size_encodeMatrix m 5 relP2
    let i1 : Fin (size (encodeMatrix m 5 relP2)) := ⟨1, by omega⟩
    let i2 : Fin (size (encodeMatrix m 5 relP2)) := ⟨2, by omega⟩
    let i4 : Fin (size (encodeMatrix m 5 relP2)) := ⟨4, by omega⟩
    have h12 : f i1 < f i2 := hcov.1 (Fin.mk_lt_mk.2 (by decide))
    have h24 : f i2 < f i4 := hcov.1 (Fin.mk_lt_mk.2 (by decide))
    have htop : f i4 = γ := by
      have := top_eq_last (by omega : 0 < size (encodeMatrix m 5 relP2)) hcov.1 hgr
      simpa [i4, hsz] using this
    unfold patternA2
    refine ⟨vec3 (f i1) (f i2) (f i4), ?_, htop ▸ isGreatest_vec3 h12 h24⟩
    refine covers_of_rel_check hR (vec3_strictMono h12 h24) fun k hk1 hkm iv jv hi hj hij => ?_
    simp only [vec3]
    by_cases hk3 : 3 ≤ k
    · simp only [relA2, hk3, ↓reduceIte, decide_eq_true_eq] at hij
      rcases hij with rfl | ⟨rfl, rfl⟩
      · exact row_refl_local hR hk1 (hA k hk1 hkm) _
      · exact cov_rel hcov hk1 hkm (by decide : 1 < 5) (by decide : 2 < 5) (by simp [relP2, hk3])
    · by_cases hk2 : k = 2
      · subst hk2
        simp only [relA2, show ¬ (3 ≤ 2) by decide, ↓reduceIte, decide_eq_true_eq] at hij
        interval_cases iv <;> interval_cases jv <;> simp at hij
        · exact row_refl_local hR (by decide) hA2 _
        · exact cov_rel hcov (by decide) hkm (by decide : 1 < 5) (by decide : 2 < 5) (by decide)
        · exact cov_rel hcov (by decide) hkm (by decide : 1 < 5) (by decide : 4 < 5) (by decide)
        · exact row_refl_local hR (by decide) hA2 _
        · exact row_refl_local hR (by decide) hA2 _
      · have hk1' : k = 1 := by omega
        subst hk1'
        simp only [relA2, show ¬ (3 ≤ 1) by decide, show (1 : ℕ) ≠ 2 by decide, ↓reduceIte,
          decide_eq_true_eq] at hij
        interval_cases iv <;> interval_cases jv <;> try omega
        · exact row_refl_local hR le_rfl hA1 _
        · exact cov_rel hcov le_rfl hkm (by decide : 1 < 5) (by decide : 2 < 5) (by decide)
        · exact cov_rel hcov le_rfl hkm (by decide : 1 < 5) (by decide : 4 < 5) (by decide)
        · exact row_refl_local hR le_rfl hA1 _
        · exact cov_rel hcov le_rfl hkm (by decide : 2 < 5) (by decide : 4 < 5) (by decide)
        · exact row_refl_local hR le_rfl hA1 _
  · rintro ⟨g, hcov, hgr⟩
    unfold patternA2 at g hcov hgr
    have hsz : size (encodeMatrix m 3 relA2) = 3 := size_encodeMatrix m 3 relA2
    let j0 : Fin (size (encodeMatrix m 3 relA2)) := ⟨0, by omega⟩
    let j1 : Fin (size (encodeMatrix m 3 relA2)) := ⟨1, by omega⟩
    let j2 : Fin (size (encodeMatrix m 3 relA2)) := ⟨2, by omega⟩
    let a0 := g j0; let a1 := g j1; let a2 := g j2
    have h01 : a0 < a1 := hcov.1 (Fin.mk_lt_mk.2 (by decide))
    have h12 : a1 < a2 := hcov.1 (Fin.mk_lt_mk.2 (by decide))
    have htop : a2 = γ := by
      have := top_eq_last (by omega : 0 < size (encodeMatrix m 3 relA2)) hcov.1 hgr
      simpa [a2, j2, hsz] using this
    have hRm01 : R m a0 a1 :=
      cov_rel hcov (by omega) le_rfl (by decide : 0 < 3) (by decide : 1 < 3) (by simp [relA2, hm])
    have hR202 : R 2 a0 a2 :=
      cov_rel hcov (by decide) (by omega) (by decide : 0 < 3) (by decide : 2 < 3) (by decide)
    have hR112 : R 1 a1 a2 :=
      cov_rel hcov le_rfl (by omega) (by decide : 1 < 3) (by decide : 2 < 3) (by decide)
    have hR201 : R 2 a0 a1 := presented_row_down hR hA2 hAm (by omega) hRm01
    obtain ⟨p0, hp0a0, hR2p0a0, _, hup⟩ :=
      limit_source_reflection_exists hR hm hA1 hA2 hAm h01 h12 hRm01 hR112
    obtain ⟨p3, hp3a2, ha1p3, hRmp0p3⟩ := hup a2 hR202 a1 h12
    have hR1a1p3 : R 1 a1 p3 := rowOne_between hR hA1 ha1p3.le hp3a2.le hR112
    have hR2p0a1 : R 2 p0 a1 := row_trans_local hR (by decide) hA2 hR2p0a0 hR201
    have hR2p0a2 : R 2 p0 a2 := row_trans_local hR (by decide) hA2 hR2p0a0 hR202
    have hR2p0p3 : R 2 p0 p3 := presented_row_down hR hA2 hAm (by omega) hRmp0p3
    have hR1a0a1 : R 1 a0 a1 := presented_row_down hR hA1 hA2 (by decide) hR201
    have hR1a0p3 : R 1 a0 p3 := row_trans_local hR le_rfl hA1 hR1a0a1 hR1a1p3
    unfold patternP2
    refine ⟨vec5 p0 a0 a1 p3 a2, ?_, htop ▸ isGreatest_vec5 hp0a0 h01 ha1p3 hp3a2⟩
    refine covers_of_rel_check hR (vec5_strictMono hp0a0 h01 ha1p3 hp3a2) fun k hk1 hkm iv jv hi hj hij => ?_
    simp only [vec5]
    by_cases hk3 : 3 ≤ k
    · simp only [relP2, hk3, ↓reduceIte, decide_eq_true_eq] at hij
      rcases hij with rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact row_refl_local hR hk1 (hA k hk1 hkm) _
      · exact presented_row_down hR (hA k hk1 hkm) hAm hkm hRm01
      · exact presented_row_down hR (hA k hk1 hkm) hAm hkm hRmp0p3
    · by_cases hk2 : k = 2
      · subst hk2
        simp only [relP2, show ¬ (3 ≤ 2) by decide, ↓reduceIte, decide_eq_true_eq] at hij
        interval_cases iv <;> interval_cases jv <;> simp at hij
        all_goals first
          | exact row_refl_local hR (by decide) hA2 _
          | exact hR2p0a0 | exact hR2p0a1 | exact hR2p0p3 | exact hR2p0a2
          | exact hR201 | exact hR202
      · have hk1' : k = 1 := by omega
        subst hk1'
        simp only [relP2, show ¬ (3 ≤ 1) by decide, show (1 : ℕ) ≠ 2 by decide, ↓reduceIte,
          decide_eq_true_eq] at hij
        interval_cases iv <;> interval_cases jv <;> simp at hij
        all_goals first
          | exact row_refl_local hR le_rfl hA1 _
          | exact presented_row_down hR hA1 hA2 (by decide) hR2p0a0
          | exact presented_row_down hR hA1 hA2 (by decide) hR2p0a1
          | exact presented_row_down hR hA1 hA2 (by decide) hR2p0p3
          | exact presented_row_down hR hA1 hA2 (by decide) hR2p0a2
          | exact hR1a0a1 | exact hR1a0p3
          | exact presented_row_down hR hA1 hA2 (by decide) hR202
          | exact hR1a1p3 | exact hR112

/-- **Pair 3 (`P₃` vs `A₃`, section 7):**
In every pure or additive presentation `presents A b R` with `A 1, …, A m` (`m ≥ 3`),
`patternP3 m` and `patternA3 m` have the exact same set of covering tops. -/
theorem hasCoverTop_P3_iff_A3 {R : Rows} {A : ℕ → Prop} {b : Bool}
    (hR : presents A b R) {m : ℕ} (hm : 3 ≤ m) (hA : ∀ r, 1 ≤ r → r ≤ m → A r) (γ : O) :
    HasCoverTop R m (patternP3 m) γ ↔ HasCoverTop R m (patternA3 m) γ := by
  have hA1 : A 1 := hA 1 le_rfl (by omega)
  have hA2 : A 2 := hA 2 (by decide) (by omega)
  have hAm : A m := hA m (by omega) le_rfl
  constructor
  · rintro ⟨f, hcov, hgr⟩
    unfold patternP3 at f hcov hgr
    have hsz : size (encodeMatrix m 5 relP3) = 5 := size_encodeMatrix m 5 relP3
    let i1 : Fin (size (encodeMatrix m 5 relP3)) := ⟨1, by omega⟩
    let i2 : Fin (size (encodeMatrix m 5 relP3)) := ⟨2, by omega⟩
    let i4 : Fin (size (encodeMatrix m 5 relP3)) := ⟨4, by omega⟩
    have h12 : f i1 < f i2 := hcov.1 (Fin.mk_lt_mk.2 (by decide))
    have h24 : f i2 < f i4 := hcov.1 (Fin.mk_lt_mk.2 (by decide))
    have htop : f i4 = γ := by
      have := top_eq_last (by omega : 0 < size (encodeMatrix m 5 relP3)) hcov.1 hgr
      simpa [i4, hsz] using this
    unfold patternA3
    refine ⟨vec3 (f i1) (f i2) (f i4), ?_, htop ▸ isGreatest_vec3 h12 h24⟩
    refine covers_of_rel_check hR (vec3_strictMono h12 h24) fun k hk1 hkm iv jv hi hj hij => ?_
    simp only [vec3]
    by_cases hk3 : 3 ≤ k
    · simp only [relA3, hk3, ↓reduceIte, decide_eq_true_eq] at hij
      interval_cases iv <;> interval_cases jv <;> simp at hij
      · exact row_refl_local hR hk1 (hA k hk1 hkm) _
      · exact cov_rel hcov hk1 hkm (by decide : 1 < 5) (by decide : 2 < 5) (by simp [relP3, hk3])
      · exact cov_rel hcov hk1 hkm (by decide : 1 < 5) (by decide : 4 < 5) (by simp [relP3, hk3])
      · exact row_refl_local hR hk1 (hA k hk1 hkm) _
      · exact row_refl_local hR hk1 (hA k hk1 hkm) _
    · by_cases hk2 : k = 2
      · subst hk2
        simp only [relA3, show ¬ (3 ≤ 2) by decide, ↓reduceIte, decide_eq_true_eq] at hij
        interval_cases iv <;> interval_cases jv <;> simp at hij
        · exact row_refl_local hR (by decide) hA2 _
        · exact cov_rel hcov (by decide) hkm (by decide : 1 < 5) (by decide : 2 < 5) (by decide)
        · exact cov_rel hcov (by decide) hkm (by decide : 1 < 5) (by decide : 4 < 5) (by decide)
        · exact row_refl_local hR (by decide) hA2 _
        · exact row_refl_local hR (by decide) hA2 _
      · have hk1' : k = 1 := by omega
        subst hk1'
        simp only [relA3, show ¬ (3 ≤ 1) by decide, show (1 : ℕ) ≠ 2 by decide, ↓reduceIte,
          decide_eq_true_eq] at hij
        interval_cases iv <;> interval_cases jv <;> try omega
        · exact row_refl_local hR le_rfl hA1 _
        · exact cov_rel hcov le_rfl hkm (by decide : 1 < 5) (by decide : 2 < 5) (by decide)
        · exact cov_rel hcov le_rfl hkm (by decide : 1 < 5) (by decide : 4 < 5) (by decide)
        · exact row_refl_local hR le_rfl hA1 _
        · exact cov_rel hcov le_rfl hkm (by decide : 2 < 5) (by decide : 4 < 5) (by decide)
        · exact row_refl_local hR le_rfl hA1 _
  · rintro ⟨g, hcov, hgr⟩
    unfold patternA3 at g hcov hgr
    have hsz : size (encodeMatrix m 3 relA3) = 3 := size_encodeMatrix m 3 relA3
    let j0 : Fin (size (encodeMatrix m 3 relA3)) := ⟨0, by omega⟩
    let j1 : Fin (size (encodeMatrix m 3 relA3)) := ⟨1, by omega⟩
    let j2 : Fin (size (encodeMatrix m 3 relA3)) := ⟨2, by omega⟩
    let a0 := g j0; let a1 := g j1; let a2 := g j2
    have h01 : a0 < a1 := hcov.1 (Fin.mk_lt_mk.2 (by decide))
    have h12 : a1 < a2 := hcov.1 (Fin.mk_lt_mk.2 (by decide))
    have htop : a2 = γ := by
      have := top_eq_last (by omega : 0 < size (encodeMatrix m 3 relA3)) hcov.1 hgr
      simpa [a2, j2, hsz] using this
    have hRm01 : R m a0 a1 :=
      cov_rel hcov (by omega) le_rfl (by decide : 0 < 3) (by decide : 1 < 3) (by simp [relA3, hm])
    have hRm02 : R m a0 a2 :=
      cov_rel hcov (by omega) le_rfl (by decide : 0 < 3) (by decide : 2 < 3) (by simp [relA3, hm])
    have hR112 : R 1 a1 a2 :=
      cov_rel hcov le_rfl (by omega) (by decide : 1 < 3) (by decide : 2 < 3) (by decide)
    have hR201 : R 2 a0 a1 := presented_row_down hR hA2 hAm (by omega) hRm01
    have hR202 : R 2 a0 a2 := presented_row_down hR hA2 hAm (by omega) hRm02
    obtain ⟨p0, hp0a0, hR2p0a0, _, hup⟩ :=
      limit_source_reflection_exists hR hm hA1 hA2 hAm h01 h12 hRm01 hR112
    obtain ⟨p3, hp3a2, ha1p3, hRmp0p3⟩ := hup a2 hR202 a1 h12
    have hR1a1p3 : R 1 a1 p3 := rowOne_between hR hA1 ha1p3.le hp3a2.le hR112
    have hR2p0a1 : R 2 p0 a1 := row_trans_local hR (by decide) hA2 hR2p0a0 hR201
    have hR2p0a2 : R 2 p0 a2 := row_trans_local hR (by decide) hA2 hR2p0a0 hR202
    have hR2p0p3 : R 2 p0 p3 := presented_row_down hR hA2 hAm (by omega) hRmp0p3
    have hR1a0a1 : R 1 a0 a1 := presented_row_down hR hA1 hA2 (by decide) hR201
    have hR1a0p3 : R 1 a0 p3 := row_trans_local hR le_rfl hA1 hR1a0a1 hR1a1p3
    unfold patternP3
    refine ⟨vec5 p0 a0 a1 p3 a2, ?_, htop ▸ isGreatest_vec5 hp0a0 h01 ha1p3 hp3a2⟩
    refine covers_of_rel_check hR (vec5_strictMono hp0a0 h01 ha1p3 hp3a2) fun k hk1 hkm iv jv hi hj hij => ?_
    simp only [vec5]
    by_cases hk3 : 3 ≤ k
    · simp only [relP3, hk3, ↓reduceIte, decide_eq_true_eq] at hij
      rcases hij with rfl | ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl⟩
      · exact row_refl_local hR hk1 (hA k hk1 hkm) _
      · exact presented_row_down hR (hA k hk1 hkm) hAm hkm hRm01
      · exact presented_row_down hR (hA k hk1 hkm) hAm hkm hRm02
      · exact presented_row_down hR (hA k hk1 hkm) hAm hkm hRmp0p3
    · by_cases hk2 : k = 2
      · subst hk2
        simp only [relP3, show ¬ (3 ≤ 2) by decide, ↓reduceIte, decide_eq_true_eq] at hij
        interval_cases iv <;> interval_cases jv <;> simp at hij
        all_goals first
          | exact row_refl_local hR (by decide) hA2 _
          | exact hR2p0a0 | exact hR2p0a1 | exact hR2p0p3 | exact hR2p0a2
          | exact hR201 | exact hR202
      · have hk1' : k = 1 := by omega
        subst hk1'
        simp only [relP3, show ¬ (3 ≤ 1) by decide, show (1 : ℕ) ≠ 2 by decide, ↓reduceIte,
          decide_eq_true_eq] at hij
        interval_cases iv <;> interval_cases jv <;> simp at hij
        all_goals first
          | exact row_refl_local hR le_rfl hA1 _
          | exact presented_row_down hR hA1 hA2 (by decide) hR2p0a0
          | exact presented_row_down hR hA1 hA2 (by decide) hR2p0a1
          | exact presented_row_down hR hA1 hA2 (by decide) hR2p0p3
          | exact presented_row_down hR hA1 hA2 (by decide) hR2p0a2
          | exact hR1a0a1 | exact hR1a0p3
          | exact presented_row_down hR hA1 hA2 (by decide) hR202
          | exact hR1a1p3 | exact hR112

/-- **Pair 4 (`P₄` vs `A₄`, section 7):**
In every pure or additive presentation `presents A b R` with `A 1, …, A m` (`m ≥ 3`),
`patternP4 m` and `patternA4 m` have the exact same set of covering tops. -/
theorem hasCoverTop_P4_iff_A4 {R : Rows} {A : ℕ → Prop} {b : Bool}
    (hR : presents A b R) {m : ℕ} (hm : 3 ≤ m) (hA : ∀ r, 1 ≤ r → r ≤ m → A r) (γ : O) :
    HasCoverTop R m (patternP4 m) γ ↔ HasCoverTop R m (patternA4 m) γ := by
  have hA1 : A 1 := hA 1 le_rfl (by omega)
  have hA2 : A 2 := hA 2 (by decide) (by omega)
  have hAm : A m := hA m (by omega) le_rfl
  constructor
  · rintro ⟨f, hcov, hgr⟩
    unfold patternP4 at f hcov hgr
    have hsz : size (encodeMatrix m 5 relP4) = 5 := size_encodeMatrix m 5 relP4
    let i1 : Fin (size (encodeMatrix m 5 relP4)) := ⟨1, by omega⟩
    let i3 : Fin (size (encodeMatrix m 5 relP4)) := ⟨3, by omega⟩
    let i4 : Fin (size (encodeMatrix m 5 relP4)) := ⟨4, by omega⟩
    have h13 : f i1 < f i3 := hcov.1 (Fin.mk_lt_mk.2 (by decide))
    have h34 : f i3 < f i4 := hcov.1 (Fin.mk_lt_mk.2 (by decide))
    have htop : f i4 = γ := by
      have := top_eq_last (by omega : 0 < size (encodeMatrix m 5 relP4)) hcov.1 hgr
      simpa [i4, hsz] using this
    unfold patternA4
    refine ⟨vec3 (f i1) (f i3) (f i4), ?_, htop ▸ isGreatest_vec3 h13 h34⟩
    refine covers_of_rel_check hR (vec3_strictMono h13 h34) fun k hk1 hkm iv jv hi hj hij => ?_
    simp only [vec3]
    by_cases hk3 : 3 ≤ k
    · simp only [relA4, hk3, ↓reduceIte, decide_eq_true_eq] at hij
      rcases hij with rfl | ⟨rfl, rfl⟩
      · exact row_refl_local hR hk1 (hA k hk1 hkm) _
      · exact cov_rel hcov hk1 hkm (by decide : 1 < 5) (by decide : 3 < 5) (by simp [relP4, hk3])
    · by_cases hk2 : k = 2
      · subst hk2
        simp only [relA4, show ¬ (3 ≤ 2) by decide, ↓reduceIte, decide_eq_true_eq] at hij
        rcases hij with rfl | ⟨rfl, rfl⟩
        · exact row_refl_local hR (by decide) hA2 _
        · exact cov_rel hcov (by decide) hkm (by decide : 1 < 5) (by decide : 3 < 5) (by decide)
      · have hk1' : k = 1 := by omega
        subst hk1'
        simp only [relA4, show ¬ (3 ≤ 1) by decide, show (1 : ℕ) ≠ 2 by decide, ↓reduceIte,
          decide_eq_true_eq] at hij
        interval_cases iv <;> interval_cases jv <;> try omega
        · exact row_refl_local hR le_rfl hA1 _
        · exact cov_rel hcov le_rfl hkm (by decide : 1 < 5) (by decide : 3 < 5) (by decide)
        · exact cov_rel hcov le_rfl hkm (by decide : 1 < 5) (by decide : 4 < 5) (by decide)
        · exact row_refl_local hR le_rfl hA1 _
        · exact cov_rel hcov le_rfl hkm (by decide : 3 < 5) (by decide : 4 < 5) (by decide)
        · exact row_refl_local hR le_rfl hA1 _
  · rintro ⟨g, hcov, hgr⟩
    unfold patternA4 at g hcov hgr
    have hsz : size (encodeMatrix m 3 relA4) = 3 := size_encodeMatrix m 3 relA4
    let j0 : Fin (size (encodeMatrix m 3 relA4)) := ⟨0, by omega⟩
    let j1 : Fin (size (encodeMatrix m 3 relA4)) := ⟨1, by omega⟩
    let j2 : Fin (size (encodeMatrix m 3 relA4)) := ⟨2, by omega⟩
    let a0 := g j0; let a1 := g j1; let a2 := g j2
    have h01 : a0 < a1 := hcov.1 (Fin.mk_lt_mk.2 (by decide))
    have h12 : a1 < a2 := hcov.1 (Fin.mk_lt_mk.2 (by decide))
    have htop : a2 = γ := by
      have := top_eq_last (by omega : 0 < size (encodeMatrix m 3 relA4)) hcov.1 hgr
      simpa [a2, j2, hsz] using this
    have hRm01 : R m a0 a1 :=
      cov_rel hcov (by omega) le_rfl (by decide : 0 < 3) (by decide : 1 < 3) (by simp [relA4, hm])
    have hR112 : R 1 a1 a2 :=
      cov_rel hcov le_rfl (by omega) (by decide : 1 < 3) (by decide : 2 < 3) (by decide)
    have hR201 : R 2 a0 a1 := presented_row_down hR hA2 hAm (by omega) hRm01
    have hR101 : R 1 a0 a1 := presented_row_down hR hA1 hA2 (by decide) hR201
    obtain ⟨p0, hp0a0, hR2p0a0, _, hup⟩ :=
      limit_source_reflection_exists hR hm hA1 hA2 hAm h01 h12 hRm01 hR112
    obtain ⟨p2, hp2a1, ha0p2, hRmp0p2⟩ := hup a1 hR201 a0 h01
    have hR1a0p2 : R 1 a0 p2 := rowOne_between hR hA1 ha0p2.le hp2a1.le hR101
    have hR2p0p2 : R 2 p0 p2 := presented_row_down hR hA2 hAm (by omega) hRmp0p2
    have hR2p0a1 : R 2 p0 a1 := row_trans_local hR (by decide) hA2 hR2p0a0 hR201
    have hR1p0a1 : R 1 p0 a1 := presented_row_down hR hA1 hA2 (by decide) hR2p0a1
    have hR1p0a2 : R 1 p0 a2 := row_trans_local hR le_rfl hA1 hR1p0a1 hR112
    have hR1a0a2 : R 1 a0 a2 := row_trans_local hR le_rfl hA1 hR101 hR112
    unfold patternP4
    refine ⟨vec5 p0 a0 p2 a1 a2, ?_, htop ▸ isGreatest_vec5 hp0a0 ha0p2 hp2a1 h12⟩
    refine covers_of_rel_check hR (vec5_strictMono hp0a0 ha0p2 hp2a1 h12) fun k hk1 hkm iv jv hi hj hij => ?_
    simp only [vec5]
    by_cases hk3 : 3 ≤ k
    · simp only [relP4, hk3, ↓reduceIte, decide_eq_true_eq] at hij
      rcases hij with rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact row_refl_local hR hk1 (hA k hk1 hkm) _
      · exact presented_row_down hR (hA k hk1 hkm) hAm hkm hRmp0p2
      · exact presented_row_down hR (hA k hk1 hkm) hAm hkm hRm01
    · by_cases hk2 : k = 2
      · subst hk2
        simp only [relP4, show ¬ (3 ≤ 2) by decide, ↓reduceIte, decide_eq_true_eq] at hij
        interval_cases iv <;> interval_cases jv <;> simp at hij
        all_goals first
          | exact row_refl_local hR (by decide) hA2 _
          | exact hR2p0a0 | exact hR2p0p2 | exact hR2p0a1 | exact hR201
      · have hk1' : k = 1 := by omega
        subst hk1'
        simp only [relP4, show ¬ (3 ≤ 1) by decide, show (1 : ℕ) ≠ 2 by decide, ↓reduceIte,
          decide_eq_true_eq] at hij
        interval_cases iv <;> interval_cases jv <;> simp at hij
        all_goals first
          | exact row_refl_local hR le_rfl hA1 _
          | exact presented_row_down hR hA1 hA2 (by decide) hR2p0a0
          | exact presented_row_down hR hA1 hA2 (by decide) hR2p0p2
          | exact hR1p0a1 | exact hR1p0a2 | exact hR1a0p2 | exact hR101 | exact hR1a0a2 | exact hR112

/-! ### 4. Exact Equality of `canonicalValue` for All Four Pairs (`m ≥ 3`, and `m = 3`) -/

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

/-- **Main Pair `(P, A)` of `pattern-order/NOTE.md` section 8 (`m ≥ 3`):**
`canonicalValue m (patternP1 m) = canonicalValue m (patternA1 m)`. -/
theorem canonicalValue_P1_eq_A1 {m : ℕ} (hm : 3 ≤ m) :
    canonicalValue m (patternP1 m) = canonicalValue m (patternA1 m) :=
  canonicalValue_eq_of_hasCoverTop_iff (patternP1_valid hm) (patternA1_valid hm)
    (hasCoverTop_P1_iff_A1 (presents_canon (fun _ => True) false) hm (fun _ _ _ => trivial))

/-- **Pair 2 `(P₂, A₂)` of `pattern-order/NOTE.md` section 7 (`m ≥ 3`):**
`canonicalValue m (patternP2 m) = canonicalValue m (patternA2 m)`. -/
theorem canonicalValue_P2_eq_A2 {m : ℕ} (hm : 3 ≤ m) :
    canonicalValue m (patternP2 m) = canonicalValue m (patternA2 m) :=
  canonicalValue_eq_of_hasCoverTop_iff (patternP2_valid hm) (patternA2_valid hm)
    (hasCoverTop_P2_iff_A2 (presents_canon (fun _ => True) false) hm (fun _ _ _ => trivial))

/-- **Pair 3 `(P₃, A₃)` of `pattern-order/NOTE.md` section 7 (`m ≥ 3`):**
`canonicalValue m (patternP3 m) = canonicalValue m (patternA3 m)`. -/
theorem canonicalValue_P3_eq_A3 {m : ℕ} (hm : 3 ≤ m) :
    canonicalValue m (patternP3 m) = canonicalValue m (patternA3 m) :=
  canonicalValue_eq_of_hasCoverTop_iff (patternP3_valid hm) (patternA3_valid hm)
    (hasCoverTop_P3_iff_A3 (presents_canon (fun _ => True) false) hm (fun _ _ _ => trivial))

/-- **Pair 4 `(P₄, A₄)` of `pattern-order/NOTE.md` section 7 (`m ≥ 3`):**
`canonicalValue m (patternP4 m) = canonicalValue m (patternA4 m)`. -/
theorem canonicalValue_P4_eq_A4 {m : ℕ} (hm : 3 ≤ m) :
    canonicalValue m (patternP4 m) = canonicalValue m (patternA4 m) :=
  canonicalValue_eq_of_hasCoverTop_iff (patternP4_valid hm) (patternA4_valid hm)
    (hasCoverTop_P4_iff_A4 (presents_canon (fun _ => True) false) hm (fun _ _ _ => trivial))

/-- **Exact order-3 specialization (`m = 3`) for all four open 5-point pairs of
`pattern-order/NOTE.md` sections 7–8.** -/
theorem canonicalValue_three_all_four_pairs :
    canonicalValue 3 (patternP1 3) = canonicalValue 3 (patternA1 3) ∧
    canonicalValue 3 (patternP2 3) = canonicalValue 3 (patternA2 3) ∧
    canonicalValue 3 (patternP3 3) = canonicalValue 3 (patternA3 3) ∧
    canonicalValue 3 (patternP4 3) = canonicalValue 3 (patternA4 3) :=
  ⟨canonicalValue_P1_eq_A1 le_rfl,
   canonicalValue_P2_eq_A2 le_rfl,
   canonicalValue_P3_eq_A3 le_rfl,
   canonicalValue_P4_eq_A4 le_rfl⟩

#print axioms rowTwo_closed_right_of_cofinal
#print axioms piTwo_cofinalRowM_up
#print axioms limit_source_reflection
#print axioms limit_source_reflection_exists
#print axioms hasCoverTop_P1_iff_A1
#print axioms hasCoverTop_P2_iff_A2
#print axioms hasCoverTop_P3_iff_A3
#print axioms hasCoverTop_P4_iff_A4
#print axioms canonicalValue_P1_eq_A1
#print axioms canonicalValue_P2_eq_A2
#print axioms canonicalValue_P3_eq_A3
#print axioms canonicalValue_P4_eq_A4
#print axioms canonicalValue_three_all_four_pairs

end LogicUnity.CrossRepo.GeminiPatOrdPairPA
