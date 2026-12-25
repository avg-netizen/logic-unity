import LogicUnity.CrossRepo.RoadPatMatRefl
import LogicUnity.CrossRepo.RnGeneralCoreHierarchy

/-!
# Row 35 (`limit-three`): Limits of `≤₃`-successors with a `≤₂`-successor need not be `≤₃`-successors

Settles the open question of `lanes/main/BLOCKED-OPUS56.md` row 35 and
`lanes/main/agents-2026-12-23/pattern-order/NOTE.md` section 8 in the **negative**:

In every pure presentation `presents A false R` with `A 1, A 2, A 3` (in particular the
canonical order-3 presentation `canon (· ≤ 3) false` and the all-row presentation
`canon (fun _ => True) false`), there exist ordinals `a < β < γ` such that:
1. `β` is a limit of `≤₃`-successors of `a` (`∀ q < β, ∃ δ, q < δ ∧ δ < β ∧ R 3 a δ`),
2. `β` has a strict `≤₃`-successor `γ` (`R 3 β γ`, hence in particular a strict `≤₂`-successor
   `R 2 β γ`), and
3. `¬ R 3 a β`.

The same refutation holds for every `m ≥ 3` and every `1 ≤ k ≤ m` (`rowM_limit_with_rowK_succ_false`),
and the minimality obstruction (`not_rowM_at_least_limit`) holds for both pure (`b = false`)
and additive (`b = true`) presentations `presents A b R`.

For completeness, we also prove the sharp positive boundary (`rowM_closed_right_of_cofinal_rowSubTwo`):
if cofinally many `δ < β` satisfy both `R m a δ` and `R (m - 2) δ β` (for `m = 3`: `R 3 a δ`
and `R 1 δ β`), then `R m a β` does hold.
-/

namespace LogicUnity.CrossRepo.GeminiPatOrdLimitThree

open Classical OriginalProblems.Patterns Ordinal Proofs.N27
open Proofs.N61 hiding push
open LogicUnity.CrossRepo.RnFirstPairWitness (push)
open LogicUnity.CrossRepo.PatMat (reflect)
open LogicUnity.CrossRepo.RnCanonicalValueLimit
open LogicUnity.CrossRepo.RnEncoderCore
open LogicUnity.CrossRepo.RnGeneralCoreHierarchy
  (coreBoundN canonicalValue_lt_coreBoundN all_row_coreAgreement_N)

private abbrev O := Ordinal.{0}

/-! ### 1. The 3-block `Σ₃` sentence "some point has cofinally many `≤_m`-successors" -/

/-- `LimitOfRowMWithSucc R m k β`: `β` is a limit of `≤_m`-successors of some `a < β`,
and `β` has a strict `≤_k`-successor `γ > β`. -/
def LimitOfRowMWithSucc (R : Rows) (m k : ℕ) : Set O :=
  {β | (∃ a < β, ∀ q < β, ∃ δ, q < δ ∧ δ < β ∧ R m a δ) ∧
       (∃ γ, β < γ ∧ R k β γ)}

/-- Matrix for `¬ (q < δ ∧ R m x δ)` with free variables `0 ↦ δ`, `1 ↦ q`, `2 ↦ x`. -/
private def cofinalRowMMat (m : ℕ) : Matrix :=
  .neg (.conj (.neg (.le 0 1)) (.row m 2 0))

private lemma cofinalRowMMat_inScope (m : ℕ) :
    (cofinalRowMMat m).inScope (([1, 1, 1] : List ℕ).sum + 0) := by
  simp only [cofinalRowMMat, Matrix.inScope, List.sum_cons, List.sum_nil]
  omega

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

private lemma sigma_cofinalRowM_iff {R : Rows} {A : ℕ → Prop} {b : Bool}
    {m : ℕ} (hAm : A m) (L : O) :
    sigma R A b L (cofinalRowMMat m) [1, 1, 1] (fun _ => 0) ↔
      ∃ x < L, ∀ q < L, ∃ δ < L, q < δ ∧ R m x δ := by
  rw [sigma_one_iff]
  refine exists_congr fun x => and_congr_right fun _ => ?_
  rw [sigma_one_iff]
  simp only [not_exists, not_and, not_not]
  refine forall_congr' fun q => imp_congr_right fun _ => ?_
  rw [sigma_one_iff]
  refine exists_congr fun δ => and_congr_right fun _ => ?_
  simp only [sigma, cofinalRowMMat, Matrix.eval, not_not, not_le, hAm, true_and]
  have h0 : push 1 (fun _ : Fin 1 => δ) (push 1 (fun _ : Fin 1 => q) (push 1 (fun _ : Fin 1 => x) (fun _ => 0))) 0 = δ := by
    simp [push]
  have h1 : push 1 (fun _ : Fin 1 => δ) (push 1 (fun _ : Fin 1 => q) (push 1 (fun _ : Fin 1 => x) (fun _ => 0))) 1 = q := by
    simp [push]
  have h2 : push 1 (fun _ : Fin 1 => δ) (push 1 (fun _ : Fin 1 => q) (push 1 (fun _ : Fin 1 => x) (fun _ => 0))) 2 = x := by
    simp [push]
  rw [h0, h1, h2]

/-! ### 2. General minimality obstruction (pure or additive, all `m ≥ 3`, `1 ≤ k ≤ m`) -/

/-- **General minimality obstruction (both pure `b = false` and additive `b = true`).**
In any presentation `presents A b R` with `A 1, …, A m` (`m ≥ 3`) and `1 ≤ k ≤ m`,
whenever `LimitOfRowMWithSucc R m k` is nonempty, its least element `β` witnesses a
counterexample: there exist `a < β < γ` such that `β` is a limit of `≤_m`-successors of `a`,
`R k β γ`, and `¬ R m a β`. -/
theorem not_rowM_at_least_limit {R : Rows} {A : ℕ → Prop} {b : Bool}
    (hR : presents A b R) {m k : ℕ} (hm : 3 ≤ m) (hk1 : 1 ≤ k) (hkm : k ≤ m)
    (hA : ∀ r, 1 ≤ r → r ≤ m → A r)
    (hne : (LimitOfRowMWithSucc R m k).Nonempty) :
    ∃ a β γ : O, a < β ∧ β < γ ∧
      (∀ q < β, ∃ δ, q < δ ∧ δ < β ∧ R m a δ) ∧
      R k β γ ∧
      ¬ R m a β := by
  let β := WellFounded.min Ordinal.lt_wf (LimitOfRowMWithSucc R m k) hne
  have hβ_mem : LimitOfRowMWithSucc R m k β :=
    WellFounded.min_mem Ordinal.lt_wf (LimitOfRowMWithSucc R m k) hne
  have hβ_min : ∀ α, LimitOfRowMWithSucc R m k α → β ≤ α := fun α hα =>
    le_of_not_gt (WellFounded.not_lt_min Ordinal.lt_wf (LimitOfRowMWithSucc R m k) hα)
  obtain ⟨⟨a, haβ, hcof⟩, ⟨γ, hβγ, hRβγ⟩⟩ := hβ_mem
  refine ⟨a, β, γ, haβ, hβγ, hcof, hRβγ, ?_⟩
  intro hRaβ
  have hAm : A m := hA m (by omega) le_rfl
  have hAk : A k := hA k hk1 hkm
  have hsat_β : sigma R A b β (cofinalRowMMat m) [1, 1, 1] (fun _ => 0) :=
    (sigma_cofinalRowM_iff hAm β).2 ⟨a, haβ, fun q hq => by
      obtain ⟨δ, hqδ, hδβ, hRδ⟩ := hcof q hq
      exact ⟨δ, hδβ, hqδ, hRδ⟩⟩
  have hsat_a : sigma R A b a (cofinalRowMMat m) [1, 1, 1] (fun _ => 0) :=
    (((hR.2 m (by omega) hAm a β).1 hRaβ).2 [1, 1, 1] (by simp; omega) 0
      (cofinalRowMMat m) (cofinalRowMMat_inScope m) (fun _ => 0)
      (fun _ hi => absurd hi (Nat.not_lt_zero _))).2 hsat_β
  obtain ⟨x₀, hx₀a, hx₀_cof⟩ := (sigma_cofinalRowM_iff hAm a).1 hsat_a
  obtain ⟨δ₁, haδ₁, _, hRaδ₁⟩ := hcof a haβ
  have ha_mem : LimitOfRowMWithSucc R m k a :=
    ⟨⟨x₀, hx₀a, fun q hq => by
      obtain ⟨δ, hδa, hqδ, hRδ⟩ := hx₀_cof q hq
      exact ⟨δ, hqδ, hδa, hRδ⟩⟩,
     ⟨δ₁, haδ₁, presented_row_down hR hAk hAm hkm hRaδ₁⟩⟩
  exact haβ.not_ge (hβ_min a ha_mem)

/-! ### 3. Unconditional non-emptiness via the 5-point pattern `P` (`patternP m`) -/

/-- The 5-point order-`m` pattern `P_m` (`m ≥ 3`), generalizing `P = (0,0,0)(1,1,0)(2,2,1)(3,1,1)(3,3,0)`
from `pattern-order/NOTE.md` section 8:
- Row `m`: reflexive + `(1, 2)` + `(0, 3)`
- Rows `2 ≤ r < m`: reflexive + `(0, 1), (0, 2), (0, 3), (0, 4), (1, 2), (1, 4), (2, 4)`
- Row `1`: reflexive + all `(i, j)` with `i ≤ j` and `i ≤ 2`. -/
private def relP (m k i j : ℕ) : Bool :=
  if k = m then
    decide (i = j ∨ (i = 1 ∧ j = 2) ∨ (i = 0 ∧ j = 3))
  else if 2 ≤ k then
    decide (i = j ∨ (i = 0 ∧ j ≤ 4) ∨ (i = 1 ∧ (j = 2 ∨ j = 4)) ∨ (i = 2 ∧ j = 4))
  else
    decide (i = j ∨ (i ≤ j ∧ i ≤ 2))

@[irreducible] noncomputable def patternP (m : ℕ) : ℕ :=
  encodeMatrix m 5 (relP m)

private lemma patternP_size (m : ℕ) : size (patternP m) = 5 := by
  unfold patternP; exact size_encodeMatrix _ _ _

private lemma patternP_rel {m k i j : ℕ} (hk1 : 1 ≤ k) (hkm : k ≤ m) (hi : i < 5) (hj : j < 5) :
    rel (patternP m) k i j ↔ relP m k i j = true := by
  unfold patternP
  exact rel_encodeMatrix m 5 (relP m) hk1 hkm hi hj

private lemma patternP_valid {m : ℕ} (hm : 3 ≤ m) : pattern m (patternP m) := by
  refine ⟨by rw [patternP_size]; omega, ?_⟩
  intro r hr x hx y hy z hz
  rw [patternP_size] at hx hy hz
  have h1r : 1 ≤ r + 1 := by omega
  have hrm : r + 1 ≤ m := by omega
  rw [patternP_rel h1r hrm hx hx, patternP_rel h1r hrm hx hy, patternP_rel h1r hrm hy hz,
    patternP_rel h1r hrm hx hz]
  rcases Nat.eq_or_lt_of_le (Nat.zero_le r) with rfl | hrpos
  · -- r = 0, r + 1 = 1
    simp only [rel, relP]
    have h1ne : (1 : ℕ) ≠ m := by omega
    have h1lt : ¬ (2 ≤ (1 : ℕ)) := by omega
    simp only [h1ne, h1lt, ↓reduceIte, decide_eq_true_eq]
    refine ⟨Or.inl trivial, fun h => by omega, fun h1 h2 => by omega, fun h1 h2 h3 => by omega⟩
  · -- 1 ≤ r
    rw [patternP_rel hrpos (by omega) hx hy, patternP_rel hrpos (by omega) hy hz]
    by_cases hrm_eq : r + 1 = m
    · -- r = m - 1 ≥ 2, r + 1 = m
      have hr2 : 2 ≤ r := by omega
      have hrne : r ≠ m := by omega
      simp only [relP, hrm_eq, hrne, hr2, ↓reduceIte, decide_eq_true_eq]
      refine ⟨Or.inl trivial, fun h => by omega, fun h1 h2 => by omega, fun h1 h2 h3 => by omega⟩
    · by_cases hr2 : 2 ≤ r
      · -- 2 ≤ r and r + 1 < m: row r and row r + 1 coincide
        have hrne : r ≠ m := by omega
        have hr1_2 : 2 ≤ r + 1 := by omega
        simp only [relP, hrm_eq, hrne, hr2, hr1_2, ↓reduceIte, decide_eq_true_eq]
        refine ⟨Or.inl trivial, id, fun h1 h2 => by omega, fun h1 _ _ => h1⟩
      · -- r = 1, r + 1 = 2 < m
        have hr_eq : r = 1 := by omega
        subst hr_eq
        have h2ne : (2 : ℕ) ≠ m := by omega
        have h1ne : (1 : ℕ) ≠ m := by omega
        have h1lt : ¬ (2 ≤ (1 : ℕ)) := by omega
        have h2le : (2 : ℕ) ≤ 2 := le_rfl
        simp only [relP, h2ne, h1ne, h1lt, h2le, ↓reduceIte, decide_eq_true_eq]
        refine ⟨Or.inl trivial, fun h => by omega, fun h1 h2 => by omega, fun h1 h2 h3 => by omega⟩

/-- In every pure presentation `presents A false R` with `A 1, …, A m` (`m ≥ 3`),
`LimitOfRowMWithSucc R m k` is nonempty for every `1 ≤ k ≤ m`. -/
theorem limitOfRowMWithSucc_nonempty_pure {R : Rows} {A : ℕ → Prop}
    (hR : presents A false R) {m k : ℕ} (hm : 3 ≤ m) (hk1 : 1 ≤ k) (hkm : k ≤ m)
    (hA : ∀ r, 1 ≤ r → r ≤ m → A r) :
    (LimitOfRowMWithSucc R m k).Nonempty := by
  have hpat := patternP_valid hm
  obtain ⟨f, hcov_all, hgr⟩ := (canonicalValue_spec hpat).1
  have hv_lt : canonicalValue m (patternP m) < coreBoundN m := canonicalValue_lt_coreBoundN hpat
  have hsz : size (patternP m) = 5 := patternP_size m
  have hagree := all_row_coreAgreement_N hR (by omega) hA
  let i0 : Fin (size (patternP m)) := ⟨0, by omega⟩
  let i1 : Fin (size (patternP m)) := ⟨1, by omega⟩
  let i2 : Fin (size (patternP m)) := ⟨2, by omega⟩
  let i3 : Fin (size (patternP m)) := ⟨3, by omega⟩
  let i4 : Fin (size (patternP m)) := ⟨4, by omega⟩
  have hle_cb : ∀ i : Fin (size (patternP m)), f i ≤ coreBoundN m := fun i =>
    (hgr.2 ⟨i, rfl⟩).trans hv_lt.le
  have hR_of_rel : ∀ r ≤ m, ∀ i j : Fin (size (patternP m)),
      rel (patternP m) r i.val j.val → R r (f i) (f j) := fun r hr i j hij =>
    (hagree (f j) (hle_cb j) r hr (f i)).2.mpr (hcov_all.2 r hr i j hij)
  have h01 : f i0 < f i1 := hcov_all.1 (Fin.mk_lt_mk.2 (by decide))
  have h12 : f i1 < f i2 := hcov_all.1 (Fin.mk_lt_mk.2 (by decide))
  have h13 : f i1 < f i3 := hcov_all.1 (Fin.mk_lt_mk.2 (by decide))
  have h34 : f i3 < f i4 := hcov_all.1 (Fin.mk_lt_mk.2 (by decide))
  have h14 : f i1 < f i4 := h13.trans h34
  have hR12 : R m (f i1) (f i2) := by
    apply hR_of_rel m le_rfl i1 i2
    rw [patternP_rel (by omega) le_rfl (by omega) (by omega)]
    simp [relP, i1, i2]
  have hR03 : R m (f i0) (f i3) := by
    apply hR_of_rel m le_rfl i0 i3
    rw [patternP_rel (by omega) le_rfl (by omega) (by omega)]
    simp [relP, i0, i3]
  have hR14 : R 2 (f i1) (f i4) := by
    apply hR_of_rel 2 (by omega) i1 i4
    rw [patternP_rel (by decide) (by omega) (by omega) (by omega)]
    have h2ne : (2 : ℕ) ≠ m := by omega
    simp [relP, h2ne, i1, i4]
  refine ⟨f i1, ⟨f i0, h01, fun q hq => ?_⟩,
    ⟨f i2, h12, presented_row_down hR (hA k hk1 hkm) (hA m (by omega) le_rfl) hkm hR12⟩⟩
  let xs : Fin 2 → O := ![f i0, q]
  let ys : Fin 1 → O := ![f i3]
  have hxs : ∀ i : Fin 2, xs i < f i1 := fun i => by fin_cases i <;> assumption
  have hys : ∀ j : Fin 1, f i1 ≤ ys j := fun j => by fin_cases j; exact h13.le
  have hys4 : ∀ j : Fin 1, ys j < f i4 := fun j => by fin_cases j; exact h34
  obtain ⟨y', hy'1, hy'gt, _, hy'R, _, _⟩ :=
    reflect hR (n := 2) (by decide) (fun r hr1 hr2 => hA r hr1 (by omega))
      h14 hR14 (K := m) hA xs ys hxs hys hys4
  refine ⟨y' 0, ?_, hy'1 0, ?_⟩
  · simpa [xs] using hy'gt 1 0
  · exact hy'R m (by omega) le_rfl 0 0 (by simpa [xs, ys] using hR03)

/-! ### 4. Main Theorems: Negative Resolution of Row 35 (and All `m ≥ 3`) -/

/-- **General negative resolution (all `m ≥ 3`, all `1 ≤ k ≤ m`).**
In every pure presentation `presents A false R` with `A 1, …, A m` (`m ≥ 3`),
a limit of `≤_m`-successors of a point `a` that itself has a strict `≤_k`-successor
need NOT be a `≤_m`-successor of `a`. -/
theorem rowM_limit_with_rowK_succ_false {R : Rows} {A : ℕ → Prop}
    (hR : presents A false R) {m k : ℕ} (hm : 3 ≤ m) (hk1 : 1 ≤ k) (hkm : k ≤ m)
    (hA : ∀ r, 1 ≤ r → r ≤ m → A r) :
    ∃ a β γ : O, a < β ∧ β < γ ∧
      (∀ q < β, ∃ δ, q < δ ∧ δ < β ∧ R m a δ) ∧
      R k β γ ∧
      ¬ R m a β :=
  not_rowM_at_least_limit hR hm hk1 hkm hA (limitOfRowMWithSucc_nonempty_pure hR hm hk1 hkm hA)

/-- **Row 35 (`limit-three`) — strong form (strict `≤₃`-successor, hence also strict `≤₂`-successor).**
In every pure presentation `presents A false R` with `A 1, A 2, A 3`, there exist ordinals
`a < β < γ` such that `β` is a limit of `≤₃`-successors of `a`, `R 3 β γ` (so also `R 2 β γ`),
and `¬ R 3 a β`. -/
theorem rowThree_limit_with_rowThree_succ_false {R : Rows} {A : ℕ → Prop}
    (hR : presents A false R) (h1 : A 1) (h2 : A 2) (h3 : A 3) :
    ∃ a β γ : O, a < β ∧ β < γ ∧
      (∀ q < β, ∃ δ, q < δ ∧ δ < β ∧ R 3 a δ) ∧
      R 3 β γ ∧ R 2 β γ ∧
      ¬ R 3 a β := by
  have hA : ∀ r, 1 ≤ r → r ≤ 3 → A r := fun r hr1 hr3 => by
    have : r = 1 ∨ r = 2 ∨ r = 3 := by omega
    rcases this with rfl | rfl | rfl <;> assumption
  obtain ⟨a, β, γ, hab, hbg, hcof, hR3, hnot⟩ :=
    rowM_limit_with_rowK_succ_false hR (m := 3) (k := 3) le_rfl (by decide) le_rfl hA
  exact ⟨a, β, γ, hab, hbg, hcof, hR3, presented_row_down hR h2 h3 (by decide) hR3, hnot⟩

/-- **Row 35 (`limit-three`) — exact canonical order-3 specialization (`canon (· ≤ 3) false`).** -/
theorem rowThree_limit_with_rowTwo_succ_false_canon3 :
    let R := canon (· ≤ 3) false
    ∃ a β γ : O, a < β ∧ β < γ ∧
      (∀ q < β, ∃ δ, q < δ ∧ δ < β ∧ R 3 a δ) ∧
      R 2 β γ ∧
      ¬ R 3 a β := by
  obtain ⟨a, β, γ, hab, hbg, hcof, _, hR2, hnot⟩ :=
    rowThree_limit_with_rowThree_succ_false (presents_canon (· ≤ 3) false) (by decide) (by decide) (by decide)
  exact ⟨a, β, γ, hab, hbg, hcof, hR2, hnot⟩

/-! ### 5. Sharp positive boundary: cofinal `R (m - 2) δ β` suffices -/

private lemma push_lt_of {k n : ℕ} {bd : O} {w : Fin k → O} {v : ℕ → O}
    (hw : ∀ j, w j < bd) (hv : ∀ i < n, v i < bd) :
    ∀ i < k + n, push k w v i < bd := by
  intro i hi
  unfold push
  split
  · exact hw _
  · exact hv _ (by omega)

private lemma exists_bound_lt {k : ℕ} {β : O} (hβ : 0 < β) (w : Fin k → O) (hw : ∀ j, w j < β) :
    ∃ M < β, ∀ j, w j ≤ M := by
  induction k with
  | zero => exact ⟨0, hβ, fun j => j.elim0⟩
  | succ k ih =>
    obtain ⟨M, hMβ, hM⟩ := ih (fun j => w j.castSucc) (fun j => hw j.castSucc)
    refine ⟨max M (w (Fin.last k)), max_lt hMβ (hw (Fin.last k)), fun j => ?_⟩
    refine Fin.lastCases (le_max_right _ _) (fun i => (hM i).trans (le_max_left _ _)) j

/-- **Sharp positive boundary (pure or additive, all `m ≥ 3`).**
If `β > a` and cofinally many `δ < β` satisfy both `R m a δ` and `R (m - 2) δ β`,
then `R m a β` holds. (Weakens `rowK_closed_right_of_chain`'s `R (m - 1)`-chain hypothesis
to cofinal `R (m - 2) · β`.) -/
theorem rowM_closed_right_of_cofinal_rowSubTwo {R : Rows} {A : ℕ → Prop} {b : Bool}
    (hR : presents A b R) {m : ℕ} (hm : 3 ≤ m) (hA : ∀ r, 1 ≤ r → r ≤ m → A r)
    {a β : O} (hab : a < β)
    (hcof : ∀ q < β, ∃ δ, q < δ ∧ δ < β ∧ R m a δ ∧ R (m - 2) δ β) :
    R m a β := by
  have hAm : A m := hA m (by omega) le_rfl
  have hAm2 : A (m - 2) := hA (m - 2) (by omega) (by omega)
  have hβ0 : 0 < β := (zero_le : (0 : O) ≤ a).trans_lt hab
  refine (hR.2 m (by omega) hAm a β).mpr ⟨hab.le, fun blocks hlen n p hs v hv => ?_⟩
  by_cases hle2 : blocks.length ≤ m - 2
  · obtain ⟨δ, haδ, _, hRaδ, hRδβ⟩ := hcof a hab
    have hvδ : ∀ i < n, v i < δ := fun i hi => (hv i hi).trans haδ
    have h1 := ((hR.2 m (by omega) hAm a δ).1 hRaδ).2 blocks hlen n p hs v hv
    have h2 := ((hR.2 (m - 2) (by omega) hAm2 δ β).1 hRδβ).2 blocks hle2 n p hs v hvδ
    exact h1.trans h2
  · by_cases heq1 : blocks.length = m - 1
    · rcases blocks with _ | ⟨k₁, bs⟩
      · simp at heq1; omega
      · have hbs_len : bs.length ≤ m - 2 := by simp at heq1; omega
        have hs' : p.inScope (bs.sum + (k₁ + n)) := by
          have : bs.sum + (k₁ + n) = (k₁ :: bs).sum + n := by simp; omega
          rwa [this]
        constructor
        · rintro ⟨w, hw, hnot⟩
          obtain ⟨δ, haδ, _, hRaδ, hRδβ⟩ := hcof a hab
          refine ⟨w, fun j => (hw j).trans hab, fun hβ_bs => hnot ?_⟩
          have hpw_a : ∀ i < k₁ + n, push k₁ w v i < a := push_lt_of hw hv
          have hpw_δ : ∀ i < k₁ + n, push k₁ w v i < δ := fun i hi => (hpw_a i hi).trans haδ
          have hδ_bs := (((hR.2 (m - 2) (by omega) hAm2 δ β).1 hRδβ).2 bs hbs_len
            (k₁ + n) p hs' (push k₁ w v) hpw_δ).2 hβ_bs
          exact (((hR.2 m (by omega) hAm a δ).1 hRaδ).2 bs (by omega)
            (k₁ + n) p hs' (push k₁ w v) hpw_a).2 hδ_bs
        · rintro ⟨w, hw, hnot⟩
          obtain ⟨M, hMβ, hM⟩ := exists_bound_lt hβ0 w hw
          obtain ⟨δ, hMδ, _, hRaδ, hRδβ⟩ := hcof (max a M) (max_lt hab hMβ)
          have hwδ : ∀ j, w j < δ := fun j => (hM j).trans_lt ((le_max_right a M).trans_lt hMδ)
          have hvδ : ∀ i < n, v i < δ := fun i hi => (hv i hi).trans ((le_max_left a M).trans_lt hMδ)
          have hδ_sig : sigma R A b δ p (k₁ :: bs) v :=
            ⟨w, hwδ, fun hδ_bs => hnot ((((hR.2 (m - 2) (by omega) hAm2 δ β).1 hRδβ).2 bs hbs_len
              (k₁ + n) p hs' (push k₁ w v) (push_lt_of hwδ hvδ)).1 hδ_bs)⟩
          exact (((hR.2 m (by omega) hAm a δ).1 hRaδ).2 (k₁ :: bs) hlen n p hs v hv).2 hδ_sig
    · have heq0 : blocks.length = m := by omega
      rcases blocks with _ | ⟨k₁, _ | ⟨k₂, bs⟩⟩
      · simp at heq0; omega
      · simp at heq0; omega
      · have hbs_len : bs.length ≤ m - 2 := by simp at heq0; omega
        have hs1 : p.inScope ((k₂ :: bs).sum + (k₁ + n)) := by
          have : (k₂ :: bs).sum + (k₁ + n) = (k₁ :: k₂ :: bs).sum + n := by simp; omega
          rwa [this]
        have hs2 : p.inScope (bs.sum + (k₂ + (k₁ + n))) := by
          have : bs.sum + (k₂ + (k₁ + n)) = (k₁ :: k₂ :: bs).sum + n := by simp; omega
          rwa [this]
        constructor
        · rintro ⟨w₁, hw₁, hnot⟩
          refine ⟨w₁, fun j => (hw₁ j).trans hab, fun hβ_1 => ?_⟩
          rcases hβ_1 with ⟨w₂, hw₂, hnot₂⟩
          obtain ⟨M, hMβ, hM⟩ := exists_bound_lt hβ0 w₂ hw₂
          obtain ⟨δ, hMδ, _, hRaδ, hRδβ⟩ := hcof (max a M) (max_lt hab hMβ)
          have haδ : a < δ := (le_max_left a M).trans_lt hMδ
          have hw₂δ : ∀ j, w₂ j < δ := fun j => (hM j).trans_lt ((le_max_right a M).trans_lt hMδ)
          have hpw₁_a : ∀ i < k₁ + n, push k₁ w₁ v i < a := push_lt_of hw₁ hv
          have hpw₁_δ : ∀ i < k₁ + n, push k₁ w₁ v i < δ := fun i hi => (hpw₁_a i hi).trans haδ
          have hδ_1 : sigma R A b δ p (k₂ :: bs) (push k₁ w₁ v) :=
            ⟨w₂, hw₂δ, fun hδ_bs => hnot₂ ((((hR.2 (m - 2) (by omega) hAm2 δ β).1 hRδβ).2 bs hbs_len
              (k₂ + (k₁ + n)) p hs2 (push k₂ w₂ (push k₁ w₁ v)) (push_lt_of hw₂δ hpw₁_δ)).1 hδ_bs)⟩
          exact hnot ((((hR.2 m (by omega) hAm a δ).1 hRaδ).2 (k₂ :: bs) (by simp; omega)
            (k₁ + n) p hs1 (push k₁ w₁ v) hpw₁_a).2 hδ_1)
        · rintro ⟨w₁, hw₁, hnot⟩
          obtain ⟨M, hMβ, hM⟩ := exists_bound_lt hβ0 w₁ hw₁
          obtain ⟨δ, hMδ, hδβ, hRaδ, hRδβ⟩ := hcof (max a M) (max_lt hab hMβ)
          have hw₁δ : ∀ j, w₁ j < δ := fun j => (hM j).trans_lt ((le_max_right a M).trans_lt hMδ)
          have hvδ : ∀ i < n, v i < δ := fun i hi => (hv i hi).trans ((le_max_left a M).trans_lt hMδ)
          have hpw₁_δ : ∀ i < k₁ + n, push k₁ w₁ v i < δ := push_lt_of hw₁δ hvδ
          have hδ_sig : sigma R A b δ p (k₁ :: k₂ :: bs) v := by
            refine ⟨w₁, hw₁δ, fun hδ_1 => hnot ?_⟩
            rcases hδ_1 with ⟨w₂, hw₂, hnot₂⟩
            refine ⟨w₂, fun j => (hw₂ j).trans hδβ, fun hβ_bs => hnot₂ ?_⟩
            exact (((hR.2 (m - 2) (by omega) hAm2 δ β).1 hRδβ).2 bs hbs_len
              (k₂ + (k₁ + n)) p hs2 (push k₂ w₂ (push k₁ w₁ v)) (push_lt_of hw₂ hpw₁_δ)).2 hβ_bs
          exact (((hR.2 m (by omega) hAm a δ).1 hRaδ).2 (k₁ :: k₂ :: bs) hlen n p hs v hv).2 hδ_sig

/-- Specialization of `rowM_closed_right_of_cofinal_rowSubTwo` to `m = 3`:
cofinal `R 3 a δ ∧ R 1 δ β` implies `R 3 a β`. -/
theorem rowThree_closed_right_of_cofinal_rowOne {R : Rows} {A : ℕ → Prop} {b : Bool}
    (hR : presents A b R) (h1 : A 1) (h2 : A 2) (h3 : A 3)
    {a β : O} (hab : a < β)
    (hcof : ∀ q < β, ∃ δ, q < δ ∧ δ < β ∧ R 3 a δ ∧ R 1 δ β) :
    R 3 a β :=
  rowM_closed_right_of_cofinal_rowSubTwo hR le_rfl (fun r hr1 hr3 => by
    have : r = 1 ∨ r = 2 ∨ r = 3 := by omega
    rcases this with rfl | rfl | rfl <;> assumption) hab hcof

#print axioms not_rowM_at_least_limit
#print axioms rowM_limit_with_rowK_succ_false
#print axioms rowThree_limit_with_rowThree_succ_false
#print axioms rowThree_limit_with_rowTwo_succ_false_canon3
#print axioms rowM_closed_right_of_cofinal_rowSubTwo
#print axioms rowThree_closed_right_of_cofinal_rowOne

end LogicUnity.CrossRepo.GeminiPatOrdLimitThree
