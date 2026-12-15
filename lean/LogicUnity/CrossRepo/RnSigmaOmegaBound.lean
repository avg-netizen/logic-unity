import LogicUnity.CrossRepo.RnSigmaRefutation
import LogicUnity.CrossRepo.RnSerialCalibrationShift
import LogicUnity.CrossRepo.RnHardWall
import LogicUnity.CrossRepo.RnSharedCalibrationChain
import LogicUnity.CrossRepo.RnSharedCalibrationLower

/-!
# Sharpening the `σ`-cut: refutation of `ν = V(Q_2)`, growth of `B(k)` and `σ`,
# and non-hard-wallness of `σ + 1`

Continues A-R1051 (`RnSigmaRefutation`, which proved `σ < ν ≤ V(Q_2) < V(P_3) = V(D_lim) < v_5 < C(2, 0)`)
and A-R1050 (`RnSharedCalibrationLower`, which proved `ε₀ · ω^(ω²) < W(k, n)` for `k ≥ 2`).

All results hold unconditionally in every `presents (· ≤ 2) false rows` (zero `sorry`, standard axioms).

Main results:
1. **Refutation of `ν = V(Q_2)` via the 4-point code `S_ω` (`sOmegaCode`):**
   Carrier `{0, 1, 2, 3}`, row 1: `i = j ∨ i = 0 ∨ (i = 2 ∧ j = 3)`, row 2: `i = j ∨ (i = 0 ∧ j = 1)`.
   * `sOmegaCode_pattern`: `pattern 2 sOmegaCode`.
   * `iterationSup_lt_sOmegaValue`: `σ < V(S_ω)`.
   * `sOmegaValue_lt_q2Value`: `V(S_ω) < V(Q_2)` (via a zero-parameter `Σ₂` sentence reflected by `f 0 <_2 f 2`).
   * `q2_not_least_above_sigma`: refutes `ν = V(Q_2)`.
   * `sigma_hierarchy_extended`: `σ < V(S_ω) < V(Q_2) < V(P_3) = V(D_lim) < v_5 < C(2, 0)`.
   * `exists_least_above_sigma_le_sOmega`: sharpens `ν ≤ V(Q_2)` to `σ < ν ≤ V(S_ω)` with the index law.
2. **Additive absorption & multiplicative growth of `B(k)` and `σ`:**
   * `sibling_add_succ`: `B(k) + B(k + 1) = B(k + 1)` for all `k`.
   * `sibling_mul_omega_le_succ`: `B(k) * ω ≤ B(k + 1)` for all `k`.
   * `sibling_one_mul_omega_pow_le`: `B(1) * ω ^ k ≤ B(1 + k)` for all `k`.
   * `sibling_one_mul_omega_pow_omega_le_sigma`: `B(1) * ω ^ ω ≤ σ`.
   * `eps0_mul_omega_pow_omega_sq_add_omega_le_sigma`: `ε₀ * ω ^ (ω ^ 2 + ω) ≤ σ`.
   * `sigma_add_indecomp`: `∀ α < σ, α + σ = σ`.
   * `sigma_mul_omega_lt`: `∀ α < σ, α * ω < σ`.
   * `sigma_add_sOmegaValue`: `σ + V(S_ω) = V(S_ω)`.
3. **Hard-wall exclusion at `σ + 1`:**
   * `sigma_rows1_succ`: `rows 1 σ (σ + 1)`.
   * `sigma_rows1_add_two`: `rows 1 σ (σ + 2)`.
   * `sigma_add_one_not_hardWall`: `¬ HardWall rows (σ + 1)`.
   * `sigma_add_one_lt_least_above_sigma`: `σ + 1 < ν`.
-/

namespace LogicUnity.CrossRepo.RnSigmaOmegaBound

open OriginalProblems.Patterns Ordinal
open LogicUnity.CrossRepo.RnCorrespondenceCap
open LogicUnity.CrossRepo.RnWrappingMinima
open LogicUnity.CrossRepo.RnCodedMinima
open LogicUnity.CrossRepo.RnLimitIterationCode
open LogicUnity.CrossRepo.RnSigmaIntervening
open LogicUnity.CrossRepo.RnCanonicalValueLimit
open LogicUnity.CrossRepo.RnAllRowCore313
open LogicUnity.CrossRepo.RnAncestorSupply
open LogicUnity.CrossRepo.RnSigmaRefutation
open LogicUnity.CrossRepo.RnSerialCalibration
open LogicUnity.CrossRepo.RnHardWall
open Proofs.N61

/-! ## 1. The 4-point code `S_ω` (`0 <_2 1`, `0 <_1 1, 2, 3`, `2 <_1 3`) -/

def sOmegaFirst (i j : ℕ) : Prop := i = j ∨ i = 0 ∨ (i = 2 ∧ j = 3)
def sOmegaSecond (i j : ℕ) : Prop := i = j ∨ (i = 0 ∧ j = 1)

instance (i j : ℕ) : Decidable (sOmegaFirst i j) := by
  unfold sOmegaFirst; infer_instance
instance (i j : ℕ) : Decidable (sOmegaSecond i j) := by
  unfold sOmegaSecond; infer_instance

@[irreducible] def sOmegaCode : ℕ :=
  encodeMatrix 2 4 (fun r i j =>
    if r = 1 then decide (sOmegaFirst i j) else decide (sOmegaSecond i j))

theorem sOmegaCode_size : size sOmegaCode = 4 := by
  unfold sOmegaCode; exact size_encodeMatrix _ _ _

theorem sOmegaCode_first {i j : ℕ} (hi : i < 4) (hj : j < 4) :
    rel sOmegaCode 1 i j ↔ sOmegaFirst i j := by
  unfold sOmegaCode
  rw [rel_encodeMatrix _ _ _ (by decide) (by decide) hi hj]
  simp

theorem sOmegaCode_second {i j : ℕ} (hi : i < 4) (hj : j < 4) :
    rel sOmegaCode 2 i j ↔ sOmegaSecond i j := by
  unfold sOmegaCode
  rw [rel_encodeMatrix _ _ _ (by decide) (by decide) hi hj]
  simp

theorem sOmegaCode_pattern : pattern 2 sOmegaCode := by
  refine ⟨by rw [sOmegaCode_size]; decide, ?_⟩
  intro r hr x hx y hy z hz
  rw [sOmegaCode_size] at hx hy hz
  have hz0 (a b : ℕ) : rel sOmegaCode 0 a b ↔ a ≤ b := by simp [rel]
  rcases (show r = 0 ∨ r = 1 by omega) with rfl | rfl
  · simp only [zero_add, sOmegaCode_first hx hx, sOmegaCode_first hx hy,
      sOmegaCode_first hy hz, sOmegaCode_first hx hz, hz0]
    unfold sOmegaFirst; omega
  · simp only [show 1 + 1 = 2 from rfl, sOmegaCode_second hx hx,
      sOmegaCode_second hx hy, sOmegaCode_second hy hz, sOmegaCode_second hx hz,
      sOmegaCode_first hx hy, sOmegaCode_first hy hz]
    unfold sOmegaFirst sOmegaSecond; omega

def RealizesSOmega (rows : Rows) (f : Fin 4 → Ord) : Prop :=
  StrictMono f ∧ rows 2 (f 0) (f 1) ∧ rows 1 (f 0) (f 3) ∧ rows 1 (f 2) (f 3)

noncomputable def sOmegaValue : Ord := canonicalValue 2 sOmegaCode

theorem sOmegaValue_spec {rows : Rows} (hR : presents (· ≤ 2) false rows) :
    valueIs rows 2 sOmegaCode sOmegaValue := by
  rw [sOmegaValue, ← codeValue_eq_canonical hR sOmegaCode_pattern]
  exact codeValue_valueIs hR sOmegaCode_pattern

def toSOmegaIdx (i : Fin 4) : Fin (size sOmegaCode) :=
  ⟨i.val, by rw [sOmegaCode_size]; exact i.isLt⟩

def fromSOmegaIdx (i : Fin (size sOmegaCode)) : Fin 4 :=
  ⟨i.val, by rw [← sOmegaCode_size]; exact i.isLt⟩

theorem sOmegaValue_attained {rows : Rows} (hR : presents (· ≤ 2) false rows) :
    ∃ f : Fin 4 → Ord, RealizesSOmega rows f ∧ f 3 = sOmegaValue := by
  obtain ⟨g, hg, hmax⟩ := (sOmegaValue_spec hR).1
  let f := g ∘ toSOmegaIdx
  have hf_mono : StrictMono f := fun i j hij => hg.1 hij
  have hf01 : rows 2 (f 0) (f 1) :=
    hg.2 2 le_rfl (toSOmegaIdx 0) (toSOmegaIdx 1)
      ((sOmegaCode_second (by decide) (by decide)).2 (Or.inr ⟨rfl, rfl⟩))
  have hf03 : rows 1 (f 0) (f 3) :=
    hg.2 1 (by decide) (toSOmegaIdx 0) (toSOmegaIdx 3)
      ((sOmegaCode_first (by decide) (by decide)).2 (Or.inr (Or.inl rfl)))
  have hf23 : rows 1 (f 2) (f 3) :=
    hg.2 1 (by decide) (toSOmegaIdx 2) (toSOmegaIdx 3)
      ((sOmegaCode_first (by decide) (by decide)).2 (Or.inr (Or.inr ⟨rfl, rfl⟩)))
  refine ⟨f, ⟨hf_mono, hf01, hf03, hf23⟩, le_antisymm (hmax.2 ⟨_, rfl⟩) ?_⟩
  obtain ⟨i, hi⟩ := hmax.1
  have hle := hf_mono.monotone (show fromSOmegaIdx i ≤ (3 : Fin 4) from
    show (fromSOmegaIdx i).val ≤ 3 by have := (fromSOmegaIdx i).isLt; omega)
  change g i ≤ f 3 at hle
  exact hi ▸ hle

theorem sOmegaValue_le {rows : Rows} (hR : presents (· ≤ 2) false rows)
    {f : Fin 4 → Ord} (hf : RealizesSOmega rows f) : sOmegaValue ≤ f 3 := by
  have h1 : (· ≤ 2) (1 : ℕ) := by decide
  have h2 : (· ≤ 2) (2 : ℕ) := by decide
  apply (sOmegaValue_spec hR).2
  refine ⟨f ∘ fromSOmegaIdx, ⟨fun i j hij => hf.1 hij, ?_⟩, ⟨toSOmegaIdx 3, rfl⟩, ?_⟩
  · intro r hr i j hij
    have hi := (fromSOmegaIdx i).isLt
    have hj := (fromSOmegaIdx j).isLt
    rcases (show r = 0 ∨ r = 1 ∨ r = 2 by omega) with rfl | rfl | rfl
    · exact (hR.1 _ _).2 (hf.1.monotone (by simpa [rel, fromSOmegaIdx] using hij))
    · have hrel := (sOmegaCode_first hi hj).1 hij
      rcases hrel with heq | h0 | ⟨hi2, hj3⟩
      · have : fromSOmegaIdx i = fromSOmegaIdx j := Fin.ext heq
        rw [Function.comp_apply, Function.comp_apply, this]
        exact rows_refl hR Nat.one_pos (by decide) _
      · have hi0 : fromSOmegaIdx i = 0 := Fin.ext h0
        rw [Function.comp_apply, Function.comp_apply, hi0]
        exact rowOne_between hR h1 (hf.1.monotone (Fin.zero_le _))
          (hf.1.monotone (show fromSOmegaIdx j ≤ 3 from show (fromSOmegaIdx j).val ≤ 3 by omega))
          hf.2.2.1
      · have hi' : fromSOmegaIdx i = 2 := Fin.ext hi2
        have hj' : fromSOmegaIdx j = 3 := Fin.ext hj3
        rw [Function.comp_apply, Function.comp_apply, hi', hj']
        exact hf.2.2.2
    · have hrel := (sOmegaCode_second hi hj).1 hij
      rcases hrel with heq | ⟨hi0, hj1⟩
      · have : fromSOmegaIdx i = fromSOmegaIdx j := Fin.ext heq
        rw [Function.comp_apply, Function.comp_apply, this]
        exact rows_refl hR (by decide) (by decide) _
      · have hi' : fromSOmegaIdx i = 0 := Fin.ext hi0
        have hj' : fromSOmegaIdx j = 1 := Fin.ext hj1
        rw [Function.comp_apply, Function.comp_apply, hi', hj']
        exact hf.2.1
  · rintro _ ⟨i, rfl⟩
    exact hf.1.monotone (show fromSOmegaIdx i ≤ (3 : Fin 4) from
      show (fromSOmegaIdx i).val ≤ 3 by have := (fromSOmegaIdx i).isLt; omega)

/-- Every realization of `S_ω` already has its source coordinate at or above `σ`. -/
theorem iterationSup_le_sOmegaSource {rows : Rows} (hR : presents (· ≤ 2) false rows)
    {f : Fin 4 → Ord} (hf : RealizesSOmega rows f) : iterationSup ≤ f 0 := by
  have h1 : (· ≤ 2) (1 : ℕ) := by decide
  have h2 : (· ≤ 2) (2 : ℕ) := by decide
  have hlim : Order.IsSuccLimit (f 2) :=
    strict_row_source_isLimit hR Nat.one_pos h1
      (hf.1 (by decide : (2 : Fin 4) < 3)) hf.2.2.2
  obtain ⟨g, _, hg_lt, hg_r1⟩ :=
    ancestorSupply_of_second hR h1 h2 (hf.1 (by decide : (0 : Fin 4) < 1)) hf.2.1 1
  let r : Ord := g ⟨0, by decide⟩
  have hrc : r < f 0 := hg_lt ⟨0, by decide⟩
  have hr1c : rows 1 r (f 0) :=
    rowOne_between hR h1 hrc.le (hf.1 (by decide : (0 : Fin 4) < 1)).le (hg_r1 ⟨0, by decide⟩)
  have hc1f2 : rows 1 (f 0) (f 2) :=
    rowOne_between hR h1 (hf.1 (by decide : (0 : Fin 4) < 2)).le
      (hf.1 (by decide : (2 : Fin 4) < 3)).le hf.2.2.1
  have hr1f2 : rows 1 r (f 2) := presented_row_trans hR h1 hr1c hc1f2
  apply Ordinal.iSup_le
  intro n
  have hcov := cov_of_pair_reaching_limit hR h1 h2 hrc
    (hf.1 (by decide : (0 : Fin 4) < 1))
    (hf.1 (by decide : (1 : Fin 4) < 2))
    hlim hr1f2 hc1f2 hf.2.1 (n + 1)
  have hsrc : minimumMap rows (RnLimitRowCode.diagram (n + 1)) (RnLimitRowCode.unitSource (n + 1)) ≤ f 0 := by
    simpa only [spanLabels_source] using minimumMap_le hcov (RnLimitRowCode.unitSource (n + 1))
  have hlt := (RnLimitRowCode.value_add_nat_lt_later_source hR (Nat.lt_succ_self n) 0).trans_le hsrc
  simpa only [Nat.cast_zero, add_zero] using hlt.le

/-- `σ < V(S_ω)`. -/
theorem iterationSup_lt_sOmegaValue {rows : Rows} (hR : presents (· ≤ 2) false rows) :
    iterationSup < sOmegaValue := by
  obtain ⟨f, hf, htop⟩ := sOmegaValue_attained hR
  exact ((iterationSup_le_sOmegaSource hR hf).trans_lt
    (hf.1 (by decide : (0 : Fin 4) < 3))).trans_eq htop

/-- In any proper row-2 pair `a <_2 b` where `a` has a proper row-1 target `c` strictly
between `a` and `b`, every ordinal `u < b` has a proper row-1 pair `(x, y)` strictly
between `u` and `b`. -/
theorem exists_rowOne_pair_above_of_rowTwo {rows : Rows}
    (hR : presents (· ≤ 2) false rows) {a c b u : Ord}
    (hac : a < c) (hcb : c < b) (h1ac : rows 1 a c) (h2ab : rows 2 a b)
    (hub : u < b) :
    ∃ x y, u < x ∧ x < y ∧ y < b ∧ rows 1 x y := by
  have h1 : (· ≤ 2) (1 : ℕ) := by decide
  have h2 : (· ≤ 2) (2 : ℕ) := by decide
  have h1ab : rows 1 a b := presented_row_down hR h1 h2 (by decide) h2ab
  -- Matrix for `¬ (x < y ∧ u < x ∧ rows 1 x y)` where index 0 = x, 1 = y, 2 = u.
  -- Under `[2]` (prepending `w : Fin 2 → Ord` to `v'` where `v' 0 = u`),
  -- `append v' w` has index 0 = w 0 (x), 1 = w 1 (y), 2 = u.
  let mat : Matrix :=
    .neg (.conj (.neg (.le 0 2)) (.conj (.neg (.le 1 0)) (.row 1 0 1)))
  have hscope2 : mat.inScope ([2].sum + 1) := by simp [mat, Matrix.inScope]
  have hscope12 : mat.inScope ([1, 2].sum + 0) := by simp [mat, Matrix.inScope]
  -- Step 1: For every `u₀ < a`, `sigma ... a mat [2] (fun _ => u₀)` holds (by `a <_1 b`
  -- and witness `x = a, y = c` in `b`).
  have ha_cofinal : ∀ u₀ < a, sigma rows (· ≤ 2) false a mat [2] (fun _ => u₀) := by
    intro u₀ hu₀
    have hsat_b : sigma rows (· ≤ 2) false b mat [2] (fun _ => u₀) := by
      simp only [sigma]
      refine ⟨![a, c], ?_, ?_⟩
      · intro i; fin_cases i
        · exact hac.trans hcb
        · exact hcb
      · simp [mat, Matrix.eval, not_le.mpr hu₀, not_le.mpr hac, h1ac]
    exact (((hR.2 1 Nat.one_pos h1 a b).mp h1ab).2 [2] (by simp) 1 mat hscope2
      (fun _ => u₀) (fun _ _ => hu₀)).mpr hsat_b
  -- Step 2: Therefore the `Σ₂` sentence `sigma ... mat [1, 2]` (no parameters) fails in `a`.
  have hnot_a : ¬ sigma rows (· ≤ 2) false a mat [1, 2] (fun _ => 0) := by
    simp only [sigma]
    rintro ⟨w, hw, hnot⟩
    have hw0 : w 0 < a := hw 0
    have hsat := ha_cofinal (w 0) hw0
    apply hnot
    -- `append (fun _ => 0) w` agrees with `fun _ => w 0` at index 0.
    simp only [sigma] at hsat ⊢
    obtain ⟨w', hw', hev⟩ := hsat
    refine ⟨w', hw', ?_⟩
    simpa [mat, Matrix.eval] using hev
  -- Step 3: Reflect `¬ Σ₂` up from `a` to `b` via `a <_2 b`.
  have hnot_b : ¬ sigma rows (· ≤ 2) false b mat [1, 2] (fun _ => 0) := by
    intro hsat_b
    exact hnot_a ((((hR.2 2 (by decide) h2 a b).mp h2ab).2 [1, 2] (by simp) 0 mat hscope12
      (fun _ => 0) (fun _ hi => absurd hi (Nat.not_lt_zero _))).mpr hsat_b)
  -- Step 4: Instantiate at `u < b`.
  have hsat_u : sigma rows (· ≤ 2) false b mat [2] (RnFirstPairWitness.push 1 (fun _ : Fin 1 => u) (fun _ => 0)) := by
    by_contra hnu
    exact hnot_b ⟨fun _ => u, fun _ => hub, hnu⟩
  simp only [sigma] at hsat_u
  obtain ⟨w', hw', hev⟩ := hsat_u
  simp [mat, Matrix.eval, RnFirstPairWitness.push] at hev
  exact ⟨w' 0, w' 1, hev.1, hev.2.1, hw' 1, hev.2.2⟩

/-- `V(S_ω) < V(Q_2)`: refutes `ν = V(Q_2)`! -/
theorem sOmegaValue_lt_q2Value {rows : Rows} (hR : presents (· ≤ 2) false rows) :
    sOmegaValue < q2Value := by
  have h1 : (· ≤ 2) (1 : ℕ) := by decide
  have h2 : (· ≤ 2) (2 : ℕ) := by decide
  obtain ⟨f, hf, htop⟩ := q2Value_attained hR
  have h101 : rows 1 (f 0) (f 1) := presented_row_down hR h1 h2 (by decide) hf.2.1
  have h102 : rows 1 (f 0) (f 2) := presented_row_down hR h1 h2 (by decide) hf.2.2
  obtain ⟨x, y, h1x, hxy, hy2, h1xy⟩ :=
    exists_rowOne_pair_above_of_rowTwo hR
      (hf.1 (by decide : (0 : Fin 3) < 1))
      (hf.1 (by decide : (1 : Fin 3) < 2))
      h101 hf.2.2
      (hf.1 (by decide : (1 : Fin 3) < 2))
  have h10y : rows 1 (f 0) y :=
    rowOne_between hR h1 ((hf.1 (by decide : (0 : Fin 3) < 1)).trans (h1x.trans hxy)).le hy2.le h102
  let g : Fin 4 → Ord := ![f 0, f 1, x, y]
  have hg : RealizesSOmega rows g := by
    refine ⟨?_, hf.2.1, h10y, h1xy⟩
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp [g] at hij ⊢
    · exact hf.1 (by decide : (0 : Fin 3) < 1)
    · exact (hf.1 (by decide : (0 : Fin 3) < 1)).trans h1x
    · exact (hf.1 (by decide : (0 : Fin 3) < 1)).trans (h1x.trans hxy)
    · exact h1x
    · exact h1x.trans hxy
    · exact hxy
  exact (sOmegaValue_le hR hg).trans_lt (hy2.trans_eq htop)

/-- Extended strict hierarchy between `σ` and `C(2, 0)`:
`σ < V(S_ω) < V(Q_2) < V(P_3) = V(D_lim) < v_5 < C(2, 0)`. -/
theorem sigma_hierarchy_extended {rows : Rows} (hR : presents (· ≤ 2) false rows) :
    iterationSup < sOmegaValue ∧
      sOmegaValue < q2Value ∧
      q2Value < p3Value ∧
      p3Value = dlimValue ∧
      dlimValue < RnSigmaIntervening.value ∧
      RnSigmaIntervening.value < RnCrossBlockCode.value 2 0 := by
  have h := sigma_hierarchy hR
  exact ⟨iterationSup_lt_sOmegaValue hR, sOmegaValue_lt_q2Value hR,
    h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2⟩

/-- Refutation of `ν = V(Q_2)`. -/
theorem q2_not_least_above_sigma {rows : Rows} (hR : presents (· ≤ 2) false rows) :
    ¬ ∀ c, pattern 2 c → iterationSup < canonicalValue 2 c →
      q2Value ≤ canonicalValue 2 c := by
  intro hall
  have hle := hall sOmegaCode sOmegaCode_pattern (iterationSup_lt_sOmegaValue hR)
  exact (not_le.mpr (sOmegaValue_lt_q2Value hR)) hle

/-- Sharpened upper bound on the least canonical value `ν` above `σ`:
`σ < ν ≤ V(S_ω) < V(Q_2) < V(P_3) = V(D_lim) < v_5 < C(2, 0)`. -/
theorem exists_least_above_sigma_le_sOmega {rows : Rows} (hR : presents (· ≤ 2) false rows) :
    ∃ v : canonicalRange 2,
      IsLeast {w : canonicalRange 2 | iterationSup < w.val} v ∧
      v.val ≤ sOmegaValue ∧
      valueIndex v = (⨆ k, valueIndex (B k)) ∧
      valueIndex v = (⨆ m : ℕ, valueIndex (B (2 ^ (m + 1) - 1))) := by
  obtain ⟨v, hv, _, hidx1, hidx2⟩ := exists_least_above_iterationSup hR
  refine ⟨v, hv, ?_, hidx1, hidx2⟩
  exact hv.2 (show iterationSup < (⟨sOmegaValue, ⟨sOmegaCode, sOmegaCode_pattern, rfl⟩⟩ : canonicalRange 2).val
    from iterationSup_lt_sOmegaValue hR)

/-! ## 2. Additive absorption and multiplicative growth of `B(k)` and `σ` -/

/-- General hard-wall absorption for any valid code `c` whose least point reaches its top
in row 1: any hard wall strictly below `canonicalValue 2 c` is additively absorbed by it. -/
theorem hardWall_add_value_eq {rows : Rows} (hR : presents (· ≤ 2) false rows)
    {c : ℕ} (hc : pattern 2 c)
    (hreach : rel c 1 0 (size c - 1))
    {H : Ord} (hH : HardWall rows H) (hlt : H < canonicalValue 2 c) :
    H + canonicalValue 2 c = canonicalValue 2 c := by
  have h1 : (· ≤ 2) (1 : ℕ) := by decide
  have hval : valueIs rows 2 c (canonicalValue 2 c) := by
    rw [← codeValue_eq_canonical hR hc]; exact codeValue_valueIs hR hc
  obtain ⟨f, hf, hmax⟩ := hval.1
  have hsize : 0 < size c := hc.1
  have htop : f ⟨size c - 1, by omega⟩ = canonicalValue 2 c :=
    greatest_eq_last hsize hf.1 hmax
  -- `f 0 > H`, because `f 0 <_1 f (size c - 1) = canonicalValue 2 c > H` and `H` is a hard wall.
  have hf0_gt : H < f ⟨0, hsize⟩ := by
    by_contra hle
    have h0le : f ⟨0, hsize⟩ ≤ H := le_of_not_gt hle
    have h1top : rows 1 (f ⟨0, hsize⟩) (f ⟨size c - 1, by omega⟩) :=
      hf.2 1 (by decide) ⟨0, hsize⟩ ⟨size c - 1, by omega⟩ hreach
    rw [htop] at h1top
    exact hH _ h0le _ hlt h1top
  -- Shift every coordinate down by `H`.
  let g : Fin (size c) → Ord := fun i => f i - H
  have hg_add : ∀ i, H + g i = f i := fun i =>
    Ordinal.add_sub_cancel_of_le (hf0_gt.le.trans (hf.1.monotone (show (⟨0, hsize⟩ : Fin (size c)) ≤ i from Nat.zero_le _)))
  have hg_mono : StrictMono g := by
    intro i j hij
    have hlt' : H + g i < H + g j := by rw [hg_add i, hg_add j]; exact hf.1 hij
    exact (add_lt_add_iff_left H).mp hlt'
  have hle_top : canonicalValue 2 c ≤ g ⟨size c - 1, by omega⟩ := by
    apply hval.2
    refine ⟨g, ⟨hg_mono, ?_⟩, isGreatest_last hsize hg_mono⟩
    intro r hr i j hij
    have hrij := hf.2 r hr i j hij
    rw [← hg_add i, ← hg_add j] at hrij
    rcases (show r = 0 ∨ r = 1 ∨ r = 2 by omega) with rfl | rfl | rfl
    · exact (hR.1 _ _).2 (hg_mono.monotone (by simpa [rel] using hij))
    · have hle : g i ≤ g j := (add_le_add_iff_left H).mp (rows_le hR (by decide) hrij)
      exact (shift_row hR hH (Or.inl rfl) hle).mp hrij
    · have hle : g i ≤ g j := (add_le_add_iff_left H).mp (rows_le hR (by decide) hrij)
      exact (shift_row hR hH (Or.inr rfl) hle).mp hrij
  apply le_antisymm _ le_add_self
  calc H + canonicalValue 2 c
      ≤ H + g ⟨size c - 1, by omega⟩ := add_le_add_right hle_top H
    _ = f ⟨size c - 1, by omega⟩ := hg_add _
    _ = canonicalValue 2 c := htop

/-- Every sibling value `B(k)` is a hard wall. -/
theorem sibling_hardWall {rows : Rows} (hR : presents (· ≤ 2) false rows) (k : ℕ) :
    HardWall rows (RnLimitRowCode.value k) := by
  have hspec : valueIs rows 2 (RnLimitRowCode.siblingCode k) (RnLimitRowCode.value k) := by
    rw [RnLimitRowCode.value, ← codeValue_eq_canonical hR (RnLimitRowCode.siblingCode_pattern k)]
    exact codeValue_valueIs hR (RnLimitRowCode.siblingCode_pattern k)
  exact hardWall_of_valueIs hR (by decide) (fun _ _ hr => hr) (RnLimitRowCode.siblingCode_pattern k) hspec

/-- `B(k) + B(k + 1) = B(k + 1)` for every `k : ℕ`. -/
theorem sibling_add_succ {rows : Rows} (hR : presents (· ≤ 2) false rows) (k : ℕ) :
    RnLimitRowCode.value k + RnLimitRowCode.value (k + 1) = RnLimitRowCode.value (k + 1) := by
  have hreach : rel (RnLimitRowCode.siblingCode (k + 1)) 1 0
      (size (RnLimitRowCode.siblingCode (k + 1)) - 1) := by
    rw [RnLimitRowCode.siblingCode_size]
    exact (RnLimitRowCode.siblingCode_first (by omega) (by omega)).2 ⟨by omega, Or.inr (by omega)⟩
  exact hardWall_add_value_eq hR (RnLimitRowCode.siblingCode_pattern (k + 1)) hreach
    (sibling_hardWall hR k) (RnLimitRowCode.value_strictMono hR (Nat.lt_succ_self k))

/-- Helper: `a + b = b → a * ω ≤ b`. -/
theorem mul_omega_le_of_add_eq {a b : Ord} (h : a + b = b) : a * ω ≤ b := by
  have hnat_add : ∀ n : ℕ, a * (n : Ord) + b = b := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Nat.cast_succ, mul_add, mul_one, add_assoc, h, ih]
  have hnat : ∀ n : ℕ, a * (n : Ord) ≤ b := fun n =>
    le_self_add.trans_eq (hnat_add n)
  by_cases ha : a = 0
  · subst ha; simp
  · have hpos : 0 < a := pos_iff_ne_zero.mpr ha
    have hbdd : BddAbove (Set.range (fun n : ℕ => (n : Ord))) := ⟨ω, by
      rintro _ ⟨n, rfl⟩; exact (Ordinal.natCast_lt_omega0 n).le⟩
    rw [← Ordinal.iSup_natCast, (Ordinal.isNormal_mul_right hpos).map_iSup hbdd]
    exact Ordinal.iSup_le hnat

/-- `B(k) * ω ≤ B(k + 1)` for every `k : ℕ`. -/
theorem sibling_mul_omega_le_succ {rows : Rows} (hR : presents (· ≤ 2) false rows) (k : ℕ) :
    RnLimitRowCode.value k * ω ≤ RnLimitRowCode.value (k + 1) :=
  mul_omega_le_of_add_eq (sibling_add_succ hR k)

/-- `B(1) * ω ^ k ≤ B(1 + k)` for every `k : ℕ`. -/
theorem sibling_one_mul_omega_pow_le {rows : Rows} (hR : presents (· ≤ 2) false rows) (k : ℕ) :
    RnLimitRowCode.value 1 * (ω : Ord) ^ (k : Ord) ≤ RnLimitRowCode.value (1 + k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.cast_succ, Ordinal.opow_add, Ordinal.opow_one, ← mul_assoc]
    calc RnLimitRowCode.value 1 * (ω : Ord) ^ (k : Ord) * ω
        ≤ RnLimitRowCode.value (1 + k) * ω := mul_le_mul_left ih ω
      _ ≤ RnLimitRowCode.value (1 + k + 1) := sibling_mul_omega_le_succ hR (1 + k)

/-- `B(1) * ω ^ ω ≤ σ`. -/
theorem sibling_one_mul_omega_pow_omega_le_sigma {rows : Rows}
    (hR : presents (· ≤ 2) false rows) :
    RnLimitRowCode.value 1 * (ω : Ord) ^ (ω : Ord) ≤ iterationSup := by
  have hb1_pos : 0 < RnLimitRowCode.value 1 := by
    have h0 := RnLimitRowCode.value_strictMono hR (Nat.zero_lt_one)
    exact zero_le.trans_lt h0
  have hbdd_nat : BddAbove (Set.range (fun k : ℕ => (k : Ord))) := ⟨ω, by
    rintro _ ⟨k, rfl⟩; exact (Ordinal.natCast_lt_omega0 k).le⟩
  have hpow : (ω : Ord) ^ (ω : Ord) = ⨆ k : ℕ, (ω : Ord) ^ (k : Ord) := by
    have h1 : (ω : Ord) ^ (⨆ k : ℕ, (k : Ord)) = ⨆ k : ℕ, (ω : Ord) ^ (k : Ord) :=
      (Ordinal.isNormal_opow one_lt_omega0).map_iSup hbdd_nat
    rwa [Ordinal.iSup_natCast] at h1
  have hbdd_pow : BddAbove (Set.range (fun k : ℕ => (ω : Ord) ^ (k : Ord))) := ⟨(ω : Ord) ^ (ω : Ord), by
    rintro _ ⟨k, rfl⟩
    exact (Ordinal.isNormal_opow one_lt_omega0).monotone (Ordinal.natCast_lt_omega0 k).le⟩
  rw [hpow, (Ordinal.isNormal_mul_right hb1_pos).map_iSup hbdd_pow]
  apply Ordinal.iSup_le
  intro k
  exact (sibling_one_mul_omega_pow_le hR k).trans (Ordinal.le_iSup RnLimitRowCode.value (1 + k))

/-- Quantitative lower bound on `σ` combining A-R1050 (`ε₀ * ω^(ω²) < W(2, 0) < B(1)`)
with `B(1) * ω^ω ≤ σ`: `ε₀ * ω^(ω² + ω) ≤ σ`. -/
theorem eps0_mul_omega_pow_omega_sq_add_omega_le_sigma {rows : Rows}
    (hR : presents (· ≤ 2) false rows) :
    RnTopPoint.e * (ω : Ord) ^ ((ω : Ord) ^ (2 : ℕ) + (ω : Ord)) ≤ iterationSup := by
  have h1 : RnTopPoint.e * (ω : Ord) ^ ((ω : Ord) ^ (2 : ℕ)) < RnSharedRootCode.value 2 0 :=
    RnSharedCalibration.omega_sq_lt_shared hR (k := 2) (by decide) 0
  have h2 : RnSharedRootCode.value 2 0 < RnLimitRowCode.value 1 :=
    (RnSharedCalibration.chain hR).2.2.1 2 0 (by decide)
  have hlt : RnTopPoint.e * (ω : Ord) ^ ((ω : Ord) ^ (2 : ℕ)) ≤ RnLimitRowCode.value 1 :=
    (h1.trans h2).le
  rw [Ordinal.opow_add, ← mul_assoc]
  exact (mul_le_mul_left hlt _).trans (sibling_one_mul_omega_pow_omega_le_sigma hR)

/-- `σ` is additively indecomposable: `∀ α < σ, α + σ = σ`. -/
theorem sigma_add_indecomp {rows : Rows} (hR : presents (· ≤ 2) false rows)
    {α : Ord} (hα : α < iterationSup) : α + iterationSup = iterationSup := by
  obtain ⟨k, hk⟩ := Ordinal.lt_iSup_iff.mp hα
  apply le_antisymm _ le_add_self
  have hbdd : BddAbove (Set.range RnLimitRowCode.value) := ⟨iterationSup, by
    rintro _ ⟨n, rfl⟩; exact Ordinal.le_iSup RnLimitRowCode.value n⟩
  rw [show iterationSup = ⨆ n : ℕ, RnLimitRowCode.value n from rfl]
  rw [(Ordinal.isNormal_add_right α).map_iSup hbdd]
  apply Ordinal.iSup_le
  intro n
  let m := max k n
  have hkm : k ≤ m := le_max_left k n
  have hnm : n ≤ m := le_max_right k n
  calc α + RnLimitRowCode.value n
      ≤ RnLimitRowCode.value m + RnLimitRowCode.value (m + 1) :=
        add_le_add (hk.le.trans ((RnLimitRowCode.value_strictMono hR).monotone hkm))
          ((RnLimitRowCode.value_strictMono hR).monotone (hnm.trans (Nat.le_succ m)))
    _ = RnLimitRowCode.value (m + 1) := sibling_add_succ hR m
    _ ≤ iterationSup := Ordinal.le_iSup RnLimitRowCode.value (m + 1)

/-- `σ` is closed under multiplication by `ω`: `∀ α < σ, α * ω < σ`. -/
theorem sigma_mul_omega_lt {rows : Rows} (hR : presents (· ≤ 2) false rows)
    {α : Ord} (hα : α < iterationSup) : α * ω < iterationSup := by
  obtain ⟨k, hk⟩ := Ordinal.lt_iSup_iff.mp hα
  calc α * ω ≤ RnLimitRowCode.value k * ω := mul_le_mul_left hk.le ω
    _ ≤ RnLimitRowCode.value (k + 1) := sibling_mul_omega_le_succ hR k
    _ < iterationSup := RnLimitIterationCode.value_lt_iterationSup hR (k + 1)

/-- Every `B(k)` is additively absorbed by `V(S_ω)`: `B(k) + V(S_ω) = V(S_ω)`. -/
theorem sibling_add_sOmegaValue {rows : Rows} (hR : presents (· ≤ 2) false rows) (k : ℕ) :
    RnLimitRowCode.value k + sOmegaValue = sOmegaValue := by
  have hreach : rel sOmegaCode 1 0 (size sOmegaCode - 1) := by
    rw [sOmegaCode_size]
    exact (sOmegaCode_first (by decide) (by decide)).2 (Or.inr (Or.inl rfl))
  exact hardWall_add_value_eq hR sOmegaCode_pattern hreach (sibling_hardWall hR k)
    ((RnLimitIterationCode.value_lt_iterationSup hR k).trans (iterationSup_lt_sOmegaValue hR))

/-! ## 3. Hard-wall exclusion at `σ + 1`: `rows 1 σ (σ + 1)` and `rows 1 σ (σ + 2)` -/

/-- No finite ordinal is a proper row-1 source. -/
private theorem not_rows1_of_lt_omega {rows : Rows} (hR : presents (· ≤ 2) false rows)
    {a b : Ord} (ha : a < ω) (hab : a < b) : ¬ rows 1 a b := by
  intro h1ab
  have hlim := strict_row_source_isLimit hR Nat.one_pos (by decide) hab h1ab
  obtain ⟨k, rfl⟩ := Ordinal.lt_omega0.mp ha
  rcases k with _ | k
  · exact hlim.1 (isMin_iff_eq_bot.mpr rfl)
  · exact hlim.2 (k : Ord) (by rw [Nat.cast_succ]; exact Order.covBy_succ _)

/-- Helper: bound finitely many ordinals below `ω` by a single natural number. -/
private theorem exists_nat_bound {n : ℕ} (v : ℕ → Ord) (hv : ∀ i < n, v i < ω) :
    ∃ N : ℕ, ∀ i < n, v i < (N : Ord) := by
  induction n with
  | zero => exact ⟨0, fun _ hi => absurd hi (Nat.not_lt_zero _)⟩
  | succ n ih =>
    obtain ⟨N₁, hN₁⟩ := ih (fun i hi => hv i (Nat.lt_succ_of_lt hi))
    obtain ⟨N₂, hN₂⟩ := Ordinal.lt_omega0.mp (hv n (Nat.lt_succ_self n))
    refine ⟨max N₁ (N₂ + 1), fun i hi => ?_⟩
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | rfl
    · exact (hN₁ i hlt).trans_le (Nat.cast_le.mpr (le_max_left _ _))
    · rw [hN₂]; exact Nat.cast_lt.mpr (lt_of_lt_of_le (Nat.lt_succ_self N₂) (le_max_right _ _))

/-- `rows 1 ω (ω + 1)`: `ω` reaches `ω + 1` in row 1. -/
theorem omega_rows1_succ {rows : Rows} (hR : presents (· ≤ 2) false rows) :
    rows 1 (ω : Ord) ((ω : Ord) + 1) := by
  have h1 : (· ≤ 2) (1 : ℕ) := by decide
  rw [hR.2 1 Nat.one_pos h1]
  refine ⟨le_self_add, ?_⟩
  intro blocks hlen n p hscope v hv
  match blocks, hlen with
  | [], _ => exact Iff.rfl
  | [m], _ =>
    simp only [sigma]
    constructor
    · rintro ⟨w, hw, hev⟩
      exact ⟨w, fun j => (hw j).trans (Order.lt_succ _), hev⟩
    · rintro ⟨w, hw, hev⟩
      have hmax_v : ∃ N₁ : ℕ, ∀ i < n, v i < (N₁ : Ord) := exists_nat_bound v hv
      have hmax_w : ∃ N₂ : ℕ, ∀ j : Fin m, w j < ω → w j < (N₂ : Ord) := by
        have : ∀ j : Fin m, ∃ N : ℕ, w j < ω → w j < (N : Ord) := fun j => by
          by_cases hj : w j < ω
          · obtain ⟨N, hN⟩ := Ordinal.lt_omega0.mp hj
            exact ⟨N + 1, fun _ => by rw [hN]; exact Nat.cast_lt.mpr (Nat.lt_succ_self N)⟩
          · exact ⟨0, fun h => absurd h hj⟩
        choose f hf using this
        refine ⟨Finset.univ.sup f, fun j hj =>
          (hf j hj).trans_le (Nat.cast_le.mpr (Finset.le_sup (Finset.mem_univ j)))⟩
      obtain ⟨N₁, hN₁⟩ := hmax_v
      obtain ⟨N₂, hN₂⟩ := hmax_w
      let N := max N₁ N₂
      let w' : Fin m → Ord := fun j => if w j < ω then w j else (N : Ord)
      have hw' : ∀ j, w' j < ω := fun j => by
        dsimp only [w']; split_ifs with hj
        · exact hj
        · exact Ordinal.natCast_lt_omega0 N
      refine ⟨w', hw', ?_⟩
      have hlt_or_eq : ∀ k < m + n,
          (RnFirstPairWitness.push m w v k < (N : Ord) ∧
            RnFirstPairWitness.push m w' v k = RnFirstPairWitness.push m w v k) ∨
          (RnFirstPairWitness.push m w v k = ω ∧
            RnFirstPairWitness.push m w' v k = (N : Ord)) := by
        intro k hk
        by_cases hkm : k < m
        · rw [push_lt _ _ hkm, push_lt _ _ hkm]
          dsimp only [w']
          by_cases hwk : w ⟨k, hkm⟩ < ω
          · left; exact ⟨(hN₂ ⟨k, hkm⟩ hwk).trans_le (Nat.cast_le.mpr (le_max_right _ _)), if_pos hwk⟩
          · right
            have hle : ω ≤ w ⟨k, hkm⟩ := le_of_not_gt hwk
            have hlt1 : w ⟨k, hkm⟩ < ω + 1 := hw ⟨k, hkm⟩
            exact ⟨le_antisymm (Order.lt_add_one_iff.mp hlt1) hle, if_neg hwk⟩
        · rw [push_ge _ _ (Nat.le_of_not_lt hkm), push_ge _ _ (Nat.le_of_not_lt hkm)]
          left
          exact ⟨(hN₁ (k - m) (by omega)).trans_le (Nat.cast_le.mpr (le_max_left _ _)), rfl⟩
      have hst : SameType rows (m + n) (RnFirstPairWitness.push m w v) (RnFirstPairWitness.push m w' v) := by
        intro i hi j hj
        rcases hlt_or_eq i hi with ⟨hiN, hi_eq⟩ | ⟨hi_eq, hi'⟩ <;>
        rcases hlt_or_eq j hj with ⟨hjN, hj_eq⟩ | ⟨hj_eq, hj'⟩
        · rw [hi_eq, hj_eq]; exact ⟨Iff.rfl, Iff.rfl, Iff.rfl⟩
        · rw [hi_eq, hj_eq, hj']
          have hi_om : RnFirstPairWitness.push m w v i < ω := hiN.trans (Ordinal.natCast_lt_omega0 N)
          refine ⟨⟨fun _ => hiN.le, fun _ => hi_om.le⟩, ?_, ?_⟩
          · exact ⟨fun h => absurd h (not_rows1_of_lt_omega hR hi_om hi_om),
                   fun h => absurd h (not_rows1_of_lt_omega hR hi_om hiN)⟩
          · exact ⟨fun h => absurd (rows2_rows1 hR h) (not_rows1_of_lt_omega hR hi_om hi_om),
                   fun h => absurd (rows2_rows1 hR h) (not_rows1_of_lt_omega hR hi_om hiN)⟩
        · rw [hi_eq, hi', hj_eq]
          have hj_om : RnFirstPairWitness.push m w v j < ω := hjN.trans (Ordinal.natCast_lt_omega0 N)
          refine ⟨⟨fun h => absurd h (not_le.mpr hj_om), fun h => absurd h (not_le.mpr hjN)⟩, ?_, ?_⟩
          · exact ⟨fun h => absurd (rows_le hR (by decide) h) (not_le.mpr hj_om),
                   fun h => absurd (rows_le hR (by decide) h) (not_le.mpr hjN)⟩
          · exact ⟨fun h => absurd (rows_le hR (by decide) h) (not_le.mpr hj_om),
                   fun h => absurd (rows_le hR (by decide) h) (not_le.mpr hjN)⟩
        · rw [hi_eq, hi', hj_eq, hj']
          exact ⟨⟨fun _ => le_rfl, fun _ => le_rfl⟩,
                 ⟨fun _ => rows_refl hR Nat.one_pos (by decide) _,
                  fun _ => rows_refl hR Nat.one_pos (by decide) _⟩,
                 ⟨fun _ => rows_refl hR (by decide) (by decide) _,
                  fun _ => rows_refl hR (by decide) (by decide) _⟩⟩
      intro hev'
      exact hev ((eval_congr hR p (m + n) _ _ (by simpa using hscope) hst).mpr hev')
  | _ :: _ :: _, hl => exact absurd hl (by simp)

/-- Helper: given `v` (`i < n`) and `w : Fin m → Ord`, pick `k` such that every `v i < σ`
and every `w j < σ` lies strictly below `B(k)`. -/
private theorem exists_sibling_bound {rows : Rows} (hR : presents (· ≤ 2) false rows)
    {n m : ℕ} (v : ℕ → Ord) (hv : ∀ i < n, v i < iterationSup)
    (w : Fin m → Ord) :
    ∃ k : ℕ, (∀ i < n, v i < RnLimitRowCode.value k) ∧
             (∀ j : Fin m, w j < iterationSup → w j < RnLimitRowCode.value k) := by
  have hmono := (RnLimitRowCode.value_strictMono hR).monotone
  have hv_b : ∃ k₁ : ℕ, ∀ i < n, v i < RnLimitRowCode.value k₁ := by
    induction n with
    | zero => exact ⟨0, fun _ hi => absurd hi (Nat.not_lt_zero _)⟩
    | succ n ih =>
      obtain ⟨k₁, hk₁⟩ := ih (fun i hi => hv i (Nat.lt_succ_of_lt hi))
      obtain ⟨k₂, hk₂⟩ := Ordinal.lt_iSup_iff.mp (hv n (Nat.lt_succ_self n))
      refine ⟨max k₁ k₂, fun i hi => ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | rfl
      · exact (hk₁ i hlt).trans_le (hmono (le_max_left _ _))
      · exact hk₂.trans_le (hmono (le_max_right _ _))
  have hw_b : ∃ k₂ : ℕ, ∀ j : Fin m, w j < iterationSup → w j < RnLimitRowCode.value k₂ := by
    have : ∀ j : Fin m, ∃ k : ℕ, w j < iterationSup → w j < RnLimitRowCode.value k := fun j => by
      by_cases hj : w j < iterationSup
      · obtain ⟨k, hk⟩ := Ordinal.lt_iSup_iff.mp hj
        exact ⟨k, fun _ => hk⟩
      · exact ⟨0, fun h => absurd h hj⟩
    choose f hf using this
    refine ⟨Finset.univ.sup f, fun j hj =>
      (hf j hj).trans_le (hmono (Finset.le_sup (Finset.mem_univ j)))⟩
  obtain ⟨k₁, hk₁⟩ := hv_b
  obtain ⟨k₂, hk₂⟩ := hw_b
  exact ⟨max k₁ k₂,
    fun i hi => (hk₁ i hi).trans_le (hmono (le_max_left _ _)),
    fun j hj => (hk₂ j hj).trans_le (hmono (le_max_right _ _))⟩

/-- `rows 1 σ (σ + 1)`: `σ` reaches `σ + 1` in row 1. -/
theorem sigma_rows1_succ {rows : Rows} (hR : presents (· ≤ 2) false rows) :
    rows 1 iterationSup (iterationSup + 1) := by
  have h1 : (· ≤ 2) (1 : ℕ) := by decide
  rw [hR.2 1 Nat.one_pos h1]
  refine ⟨le_self_add, ?_⟩
  intro blocks hlen n p hscope v hv
  match blocks, hlen with
  | [], _ => exact Iff.rfl
  | [m], _ =>
    simp only [sigma]
    constructor
    · rintro ⟨w, hw, hev⟩
      exact ⟨w, fun j => (hw j).trans (Order.lt_succ _), hev⟩
    · rintro ⟨w, hw, hev⟩
      obtain ⟨k, hvk, hwk⟩ := exists_sibling_bound hR v hv w
      have hBk_hw : HardWall rows (RnLimitRowCode.value k) := sibling_hardWall hR k
      have hBk_lt : RnLimitRowCode.value k + 1 < iterationSup := by
        have h1_lt : (1 : Ord) < iterationSup := by
          have hb1_pos : (1 : Ord) ≤ RnLimitRowCode.value 1 := by
            simpa using Order.add_one_le_of_lt (zero_le.trans_lt (RnLimitRowCode.value_strictMono hR Nat.zero_lt_one))
          calc (1 : Ord) < ω := one_lt_omega0
            _ ≤ (ω : Ord) ^ (ω : Ord) := Ordinal.left_le_opow _ omega0_pos
            _ = 1 * (ω : Ord) ^ (ω : Ord) := (one_mul _).symm
            _ ≤ RnLimitRowCode.value 1 * (ω : Ord) ^ (ω : Ord) := mul_le_mul_left hb1_pos _
            _ ≤ iterationSup := sibling_one_mul_omega_pow_omega_le_sigma hR
        calc RnLimitRowCode.value k + 1
            < RnLimitRowCode.value k + iterationSup := (Ordinal.isNormal_add_right _).strictMono h1_lt
          _ = iterationSup := sigma_add_indecomp hR (RnLimitIterationCode.value_lt_iterationSup hR k)
      let target : Ord := RnLimitRowCode.value k + 1
      let w' : Fin m → Ord := fun j => if w j < iterationSup then w j else target
      have hw' : ∀ j, w' j < iterationSup := fun j => by
        dsimp only [w']; split_ifs with hj
        · exact hj
        · exact hBk_lt
      refine ⟨w', hw', ?_⟩
      have hlt_or_eq : ∀ r < m + n,
          (RnFirstPairWitness.push m w v r < RnLimitRowCode.value k ∧
            RnFirstPairWitness.push m w' v r = RnFirstPairWitness.push m w v r) ∨
          (RnFirstPairWitness.push m w v r = iterationSup ∧
            RnFirstPairWitness.push m w' v r = target) := by
        intro r hr
        by_cases hrm : r < m
        · rw [push_lt _ _ hrm, push_lt _ _ hrm]
          dsimp only [w']
          by_cases hwr : w ⟨r, hrm⟩ < iterationSup
          · left; exact ⟨hwk ⟨r, hrm⟩ hwr, if_pos hwr⟩
          · right
            have hle : iterationSup ≤ w ⟨r, hrm⟩ := le_of_not_gt hwr
            exact ⟨le_antisymm (Order.lt_add_one_iff.mp (hw ⟨r, hrm⟩)) hle, if_neg hwr⟩
        · rw [push_ge _ _ (Nat.le_of_not_lt hrm), push_ge _ _ (Nat.le_of_not_lt hrm)]
          left; exact ⟨hvk (r - m) (by omega), rfl⟩
      have hBk_lt_sig : RnLimitRowCode.value k < iterationSup :=
        RnLimitIterationCode.value_lt_iterationSup hR k
      have hBk_lt_tgt : RnLimitRowCode.value k < target := Order.lt_succ _
      have hst : SameType rows (m + n) (RnFirstPairWitness.push m w v) (RnFirstPairWitness.push m w' v) := by
        intro i hi j hj
        rcases hlt_or_eq i hi with ⟨hiB, hi_eq⟩ | ⟨hi_eq, hi'⟩ <;>
        rcases hlt_or_eq j hj with ⟨hjB, hj_eq⟩ | ⟨hj_eq, hj'⟩
        · rw [hi_eq, hj_eq]; exact ⟨Iff.rfl, Iff.rfl, Iff.rfl⟩
        · rw [hi_eq, hj_eq, hj']
          refine ⟨⟨fun _ => (hiB.trans hBk_lt_tgt).le, fun _ => (hiB.trans hBk_lt_sig).le⟩, ?_, ?_⟩
          · exact ⟨fun h => absurd h (hBk_hw _ hiB.le _ hBk_lt_sig),
                   fun h => absurd h (hBk_hw _ hiB.le _ hBk_lt_tgt)⟩
          · exact ⟨fun h => absurd (rows2_rows1 hR h) (hBk_hw _ hiB.le _ hBk_lt_sig),
                   fun h => absurd (rows2_rows1 hR h) (hBk_hw _ hiB.le _ hBk_lt_tgt)⟩
        · rw [hi_eq, hi', hj_eq]
          refine ⟨⟨fun h => absurd h (not_le.mpr (hjB.trans hBk_lt_sig)),
                   fun h => absurd h (not_le.mpr (hjB.trans hBk_lt_tgt))⟩, ?_, ?_⟩
          · exact ⟨fun h => absurd (rows_le hR (by decide) h) (not_le.mpr (hjB.trans hBk_lt_sig)),
                   fun h => absurd (rows_le hR (by decide) h) (not_le.mpr (hjB.trans hBk_lt_tgt))⟩
          · exact ⟨fun h => absurd (rows_le hR (by decide) h) (not_le.mpr (hjB.trans hBk_lt_sig)),
                   fun h => absurd (rows_le hR (by decide) h) (not_le.mpr (hjB.trans hBk_lt_tgt))⟩
        · rw [hi_eq, hi', hj_eq, hj']
          exact ⟨⟨fun _ => le_rfl, fun _ => le_rfl⟩,
                 ⟨fun _ => rows_refl hR Nat.one_pos (by decide) _,
                  fun _ => rows_refl hR Nat.one_pos (by decide) _⟩,
                 ⟨fun _ => rows_refl hR (by decide) (by decide) _,
                  fun _ => rows_refl hR (by decide) (by decide) _⟩⟩
      intro hev'
      exact hev ((eval_congr hR p (m + n) _ _ (by simpa using hscope) hst).mpr hev')
  | _ :: _ :: _, hl => exact absurd hl (by simp)

/-- `rows 1 σ (σ + 2)`: `σ` reaches `σ + 2` in row 1, via mapping `{σ, σ + 1}` to
`{B(k) + ω, B(k) + ω + 1}` above a hard wall `B(k)`. -/
theorem sigma_rows1_add_two {rows : Rows} (hR : presents (· ≤ 2) false rows) :
    rows 1 iterationSup (iterationSup + 2) := by
  have h1 : (· ≤ 2) (1 : ℕ) := by decide
  have h2 : (· ≤ 2) (2 : ℕ) := by decide
  have hsig_r1 : rows 1 iterationSup (iterationSup + 1) := sigma_rows1_succ hR
  have hsig_not_r2 : ¬ rows 2 iterationSup (iterationSup + 1) := by
    intro h2s
    have hlim := strict_row_target_isLimit hR h2 le_rfl h2 (Order.lt_succ _) h2s
    exact hlim.2 iterationSup (Order.covBy_succ _)
  rw [hR.2 1 Nat.one_pos h1]
  refine ⟨le_self_add, ?_⟩
  intro blocks hlen n p hscope v hv
  match blocks, hlen with
  | [], _ => exact Iff.rfl
  | [m], _ =>
    simp only [sigma]
    constructor
    · rintro ⟨w, hw, hev⟩
      exact ⟨w, fun j => (hw j).trans (by
        calc iterationSup < iterationSup + 1 := Order.lt_succ _
          _ < iterationSup + 2 := by
            rw [show (2 : Ord) = 1 + 1 by norm_num, ← add_assoc]
            exact Order.lt_succ _), hev⟩
    · rintro ⟨w, hw, hev⟩
      obtain ⟨k, hvk, hwk⟩ := exists_sibling_bound hR v hv w
      have hBk_hw : HardWall rows (RnLimitRowCode.value k) := sibling_hardWall hR k
      let t0 : Ord := RnLimitRowCode.value k + ω
      let t1 : Ord := RnLimitRowCode.value k + (ω + 1)
      have ht0_lt_t1 : t0 < t1 := (Ordinal.isNormal_add_right _).strictMono (Order.lt_succ _)
      have hBk_lt_t0 : RnLimitRowCode.value k < t0 := lt_add_pos _ omega0_pos
      have hBk_lt_t1 : RnLimitRowCode.value k < t1 := hBk_lt_t0.trans ht0_lt_t1
      have ht1_lt_sig : t1 < iterationSup := by
        have hom1_lt : (ω : Ord) + 1 < iterationSup := by
          have hb1_pos : (1 : Ord) ≤ RnLimitRowCode.value 1 := by
            simpa using Order.add_one_le_of_lt (zero_le.trans_lt (RnLimitRowCode.value_strictMono hR Nat.zero_lt_one))
          have h1' : (ω : Ord) + 1 < (ω : Ord) * (ω : Ord) := by
            calc (ω : Ord) + 1 < (ω : Ord) + (ω : Ord) := (Ordinal.isNormal_add_right _).strictMono one_lt_omega0
              _ = (ω : Ord) * 2 := by rw [show (2 : Ord) = 1 + 1 by norm_num, mul_add, mul_one]
              _ < (ω : Ord) * (ω : Ord) := (Ordinal.isNormal_mul_right omega0_pos).strictMono (Ordinal.natCast_lt_omega0 2)
          have h2' : (ω : Ord) * (ω : Ord) < (ω : Ord) ^ (ω : Ord) := by
            rw [show (ω : Ord) * (ω : Ord) = (ω : Ord) ^ (2 : Ord) by
              rw [show (2 : Ord) = 1 + 1 by norm_num, Ordinal.opow_add, Ordinal.opow_one]]
            exact (Ordinal.isNormal_opow one_lt_omega0).strictMono (Ordinal.natCast_lt_omega0 2)
          calc (ω : Ord) + 1 < (ω : Ord) ^ (ω : Ord) := h1'.trans h2'
            _ = 1 * (ω : Ord) ^ (ω : Ord) := (one_mul _).symm
            _ ≤ RnLimitRowCode.value 1 * (ω : Ord) ^ (ω : Ord) := mul_le_mul_left hb1_pos _
            _ ≤ iterationSup := sibling_one_mul_omega_pow_omega_le_sigma hR
        calc t1 = RnLimitRowCode.value k + (ω + 1) := rfl
          _ < RnLimitRowCode.value k + iterationSup := (Ordinal.isNormal_add_right _).strictMono hom1_lt
          _ = iterationSup := sigma_add_indecomp hR (RnLimitIterationCode.value_lt_iterationSup hR k)
      let w' : Fin m → Ord := fun j =>
        if w j < iterationSup then w j
        else if w j = iterationSup then t0 else t1
      have hw' : ∀ j, w' j < iterationSup := fun j => by
        dsimp only [w']; split_ifs with h1' h2'
        · exact h1'
        · exact ht0_lt_t1.trans ht1_lt_sig
        · exact ht1_lt_sig
      refine ⟨w', hw', ?_⟩
      have ht_r1 : rows 1 t0 t1 :=
        (shift_row hR hBk_hw (Or.inl rfl) (a := ω) (b := ω + 1) le_self_add).mpr (omega_rows1_succ hR)
      have ht_not_r2 : ¬ rows 2 t0 t1 := by
        intro h2t
        have hlim := strict_row_target_isLimit hR h2 le_rfl h2 ht0_lt_t1 h2t
        have : t1 = t0 + 1 := by simp [t0, t1, add_assoc]
        rw [this] at hlim
        exact hlim.2 t0 (Order.covBy_succ _)
      have hlt_or_eq : ∀ r < m + n,
          (RnFirstPairWitness.push m w v r < RnLimitRowCode.value k ∧
            RnFirstPairWitness.push m w' v r = RnFirstPairWitness.push m w v r) ∨
          (RnFirstPairWitness.push m w v r = iterationSup ∧
            RnFirstPairWitness.push m w' v r = t0) ∨
          (RnFirstPairWitness.push m w v r = iterationSup + 1 ∧
            RnFirstPairWitness.push m w' v r = t1) := by
        intro r hr
        by_cases hrm : r < m
        · rw [push_lt _ _ hrm, push_lt _ _ hrm]
          dsimp only [w']
          by_cases hwr : w ⟨r, hrm⟩ < iterationSup
          · left; exact ⟨hwk ⟨r, hrm⟩ hwr, if_pos hwr⟩
          · right
            by_cases hweq : w ⟨r, hrm⟩ = iterationSup
            · left; exact ⟨hweq, by rw [if_neg hwr, if_pos hweq]⟩
            · right
              have hge1 : iterationSup + 1 ≤ w ⟨r, hrm⟩ :=
                Order.add_one_le_of_lt (lt_of_le_of_ne (le_of_not_gt hwr) (Ne.symm hweq))
              have hlt2 : w ⟨r, hrm⟩ < (iterationSup + 1) + 1 := by
                simpa [add_assoc, show (1 : Ord) + 1 = 2 by norm_num] using hw ⟨r, hrm⟩
              exact ⟨le_antisymm (Order.lt_add_one_iff.mp hlt2) hge1,
                by rw [if_neg hwr, if_neg hweq]⟩
        · rw [push_ge _ _ (Nat.le_of_not_lt hrm), push_ge _ _ (Nat.le_of_not_lt hrm)]
          left; exact ⟨hvk (r - m) (by omega), rfl⟩
      have hBk_lt_sig : RnLimitRowCode.value k < iterationSup :=
        RnLimitIterationCode.value_lt_iterationSup hR k
      have hBk_lt_sig1 : RnLimitRowCode.value k < iterationSup + 1 :=
        hBk_lt_sig.trans (Order.lt_succ _)
      have hst : SameType rows (m + n) (RnFirstPairWitness.push m w v) (RnFirstPairWitness.push m w' v) := by
        intro i hi j hj
        rcases hlt_or_eq i hi with ⟨hiB, hi_eq⟩ | ⟨hi_eq, hi'⟩ | ⟨hi_eq, hi'⟩ <;>
        rcases hlt_or_eq j hj with ⟨hjB, hj_eq⟩ | ⟨hj_eq, hj'⟩ | ⟨hj_eq, hj'⟩
        · rw [hi_eq, hj_eq]; exact ⟨Iff.rfl, Iff.rfl, Iff.rfl⟩
        · rw [hi_eq, hj_eq, hj']
          refine ⟨⟨fun _ => (hiB.trans hBk_lt_t0).le, fun _ => (hiB.trans hBk_lt_sig).le⟩,
            ⟨fun h => absurd h (hBk_hw _ hiB.le _ hBk_lt_sig),
             fun h => absurd h (hBk_hw _ hiB.le _ hBk_lt_t0)⟩,
            ⟨fun h => absurd (rows2_rows1 hR h) (hBk_hw _ hiB.le _ hBk_lt_sig),
             fun h => absurd (rows2_rows1 hR h) (hBk_hw _ hiB.le _ hBk_lt_t0)⟩⟩
        · rw [hi_eq, hj_eq, hj']
          refine ⟨⟨fun _ => (hiB.trans hBk_lt_t1).le, fun _ => (hiB.trans hBk_lt_sig1).le⟩,
            ⟨fun h => absurd h (hBk_hw _ hiB.le _ hBk_lt_sig1),
             fun h => absurd h (hBk_hw _ hiB.le _ hBk_lt_t1)⟩,
            ⟨fun h => absurd (rows2_rows1 hR h) (hBk_hw _ hiB.le _ hBk_lt_sig1),
             fun h => absurd (rows2_rows1 hR h) (hBk_hw _ hiB.le _ hBk_lt_t1)⟩⟩
        · rw [hi_eq, hi', hj_eq]
          refine ⟨⟨fun h => absurd h (not_le.mpr (hjB.trans hBk_lt_sig)),
                   fun h => absurd h (not_le.mpr (hjB.trans hBk_lt_t0))⟩,
            ⟨fun h => absurd (rows_le hR (by decide) h) (not_le.mpr (hjB.trans hBk_lt_sig)),
             fun h => absurd (rows_le hR (by decide) h) (not_le.mpr (hjB.trans hBk_lt_t0))⟩,
            ⟨fun h => absurd (rows_le hR (by decide) h) (not_le.mpr (hjB.trans hBk_lt_sig)),
             fun h => absurd (rows_le hR (by decide) h) (not_le.mpr (hjB.trans hBk_lt_t0))⟩⟩
        · rw [hi_eq, hi', hj_eq, hj']
          exact ⟨⟨fun _ => le_rfl, fun _ => le_rfl⟩,
            ⟨fun _ => rows_refl hR Nat.one_pos (by decide) _,
             fun _ => rows_refl hR Nat.one_pos (by decide) _⟩,
            ⟨fun _ => rows_refl hR (by decide) (by decide) _,
             fun _ => rows_refl hR (by decide) (by decide) _⟩⟩
        · rw [hi_eq, hi', hj_eq, hj']
          exact ⟨⟨fun _ => ht0_lt_t1.le, fun _ => le_self_add⟩,
            ⟨fun _ => ht_r1, fun _ => hsig_r1⟩,
            ⟨fun h => absurd h hsig_not_r2, fun h => absurd h ht_not_r2⟩⟩
        · rw [hi_eq, hi', hj_eq]
          refine ⟨⟨fun h => absurd h (not_le.mpr (hjB.trans hBk_lt_sig1)),
                   fun h => absurd h (not_le.mpr (hjB.trans hBk_lt_t1))⟩,
            ⟨fun h => absurd (rows_le hR (by decide) h) (not_le.mpr (hjB.trans hBk_lt_sig1)),
             fun h => absurd (rows_le hR (by decide) h) (not_le.mpr (hjB.trans hBk_lt_t1))⟩,
            ⟨fun h => absurd (rows_le hR (by decide) h) (not_le.mpr (hjB.trans hBk_lt_sig1)),
             fun h => absurd (rows_le hR (by decide) h) (not_le.mpr (hjB.trans hBk_lt_t1))⟩⟩
        · rw [hi_eq, hi', hj_eq, hj']
          exact ⟨⟨fun h => absurd h (not_le.mpr (Order.lt_succ _)),
                  fun h => absurd h (not_le.mpr ht0_lt_t1)⟩,
            ⟨fun h => absurd (rows_le hR (by decide) h) (not_le.mpr (Order.lt_succ _)),
             fun h => absurd (rows_le hR (by decide) h) (not_le.mpr ht0_lt_t1)⟩,
            ⟨fun h => absurd (rows_le hR (by decide) h) (not_le.mpr (Order.lt_succ _)),
             fun h => absurd (rows_le hR (by decide) h) (not_le.mpr ht0_lt_t1)⟩⟩
        · rw [hi_eq, hi', hj_eq, hj']
          exact ⟨⟨fun _ => le_rfl, fun _ => le_rfl⟩,
            ⟨fun _ => rows_refl hR Nat.one_pos (by decide) _,
             fun _ => rows_refl hR Nat.one_pos (by decide) _⟩,
            ⟨fun _ => rows_refl hR (by decide) (by decide) _,
             fun _ => rows_refl hR (by decide) (by decide) _⟩⟩
      intro hev'
      exact hev ((eval_congr hR p (m + n) _ _ (by simpa using hscope) hst).mpr hev')
  | _ :: _ :: _, hl => exact absurd hl (by simp)

/-- `σ + 1` is NOT a hard wall (hence not attained by any valid finite order-two code). -/
theorem sigma_add_one_not_hardWall {rows : Rows} (hR : presents (· ≤ 2) false rows) :
    ¬ HardWall rows (iterationSup + 1) := by
  intro hhw
  have hlt : iterationSup + 1 < iterationSup + 2 := by
    rw [show (2 : Ord) = 1 + 1 by norm_num, ← add_assoc]
    exact Order.lt_succ _
  exact hhw iterationSup le_self_add (iterationSup + 2) hlt (sigma_rows1_add_two hR)

/-- `σ + 1` is not attained by any valid finite order-two code. -/
theorem sigma_add_one_not_valueIs {rows : Rows} (hR : presents (· ≤ 2) false rows)
    (c : ℕ) (hc : pattern 2 c) : ¬ valueIs rows 2 c (iterationSup + 1) := by
  intro hv
  exact sigma_add_one_not_hardWall hR
    (hardWall_of_valueIs hR (by decide) (fun _ _ hr => hr) hc hv)

/-- The least canonical value `ν` above `σ` satisfies `σ + 1 < ν ≤ V(S_ω)`. -/
theorem sigma_add_one_lt_least_above_sigma {rows : Rows} (hR : presents (· ≤ 2) false rows)
    {v : canonicalRange 2} (hv : IsLeast {w : canonicalRange 2 | iterationSup < w.val} v) :
    iterationSup + 1 < v.val := by
  have hge : iterationSup + 1 ≤ v.val := Order.add_one_le_of_lt hv.1
  apply lt_of_le_of_ne hge
  intro heq
  obtain ⟨c, hc, hvc⟩ := v.2
  have hspec : valueIs rows 2 c (iterationSup + 1) := by
    rw [heq, ← hvc, ← codeValue_eq_canonical hR hc]
    exact codeValue_valueIs hR hc
  exact sigma_add_one_not_valueIs hR c hc hspec

#print axioms sOmegaCode_pattern
#print axioms iterationSup_lt_sOmegaValue
#print axioms sOmegaValue_lt_q2Value
#print axioms sigma_hierarchy_extended
#print axioms q2_not_least_above_sigma
#print axioms exists_least_above_sigma_le_sOmega
#print axioms sibling_add_succ
#print axioms sibling_mul_omega_le_succ
#print axioms sibling_one_mul_omega_pow_omega_le_sigma
#print axioms eps0_mul_omega_pow_omega_sq_add_omega_le_sigma
#print axioms sigma_add_indecomp
#print axioms sigma_mul_omega_lt
#print axioms sigma_rows1_succ
#print axioms sigma_rows1_add_two
#print axioms sigma_add_one_not_hardWall
#print axioms sigma_add_one_lt_least_above_sigma

end LogicUnity.CrossRepo.RnSigmaOmegaBound
