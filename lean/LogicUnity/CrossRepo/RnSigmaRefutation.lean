import LogicUnity.CrossRepo.RnCanonicalValueLimit
import LogicUnity.CrossRepo.RnAllRowCore313
import LogicUnity.CrossRepo.RnAncestorSupply

/-!
# Refutation of `ν = v5` and a strict 4-step hierarchy in `(σ, C(2, 0))`

`I1-RN-SIGMA-CUT.md` ("The next precise lemma") isolates the identification target:
whether the five-point code `RnSigmaIntervening.code` (value `v5`) attains the least
canonical value `ν` strictly above `σ = RnLimitIterationCode.iterationSup`.

We refute `ν = v5` unconditionally in every `presents (· ≤ 2) false rows` by
constructing three smaller valid original codes:

1. `q2Code` (3 points: `0 <_2 1`, `0 <_2 2`, `0 <_1 1`, `0 <_1 2`):
   two proper row-two targets from a single source.
2. `p3Code` (3 points: `0 <_2 1`, full row-one chain `i ≤ j`).
3. `dlimCode := RnSigmaIntervening.prefixCode 4` (4 points: `1 <_2 2`, full row-one chain).

Main results (zero `sorry`, standard axioms `[propext, Classical.choice, Quot.sound]`):
* `sigma_hierarchy`:
  `σ < V(Q_2) < V(P_3) = V(D_lim) < v_5 < C(2, 0)`.
* `v5_not_least_above_sigma`: refutes `I1-RN-SIGMA-CUT.md`'s target lemma for `v5`.
* `dlim_not_least_above_sigma`: `D_lim` (and `P_3`) are also not least above `σ`.
* `exists_least_above_sigma_le_q2`: sharpens `exists_least_above_iterationSup`
  from `ν ≤ v_5` down to `ν ≤ V(Q_2)`.
-/

namespace LogicUnity.CrossRepo.RnSigmaRefutation

open OriginalProblems.Patterns Ordinal
open LogicUnity.CrossRepo.RnCorrespondenceCap
open LogicUnity.CrossRepo.RnWrappingMinima
open LogicUnity.CrossRepo.RnCodedMinima
open LogicUnity.CrossRepo.RnLimitIterationCode
open LogicUnity.CrossRepo.RnSigmaIntervening
open LogicUnity.CrossRepo.RnCanonicalValueLimit
open LogicUnity.CrossRepo.RnAllRowCore313
open LogicUnity.CrossRepo.RnAncestorSupply
open Proofs.N61

/-! ## Helper: reflecting a proper row-two edge below a row-one source -/

/-- If `R 2 c b` with `c < b` and `R 1 b d` with `b < d`, then `c` already has a
proper row-two target strictly below `b`. -/
theorem exists_rowTwo_lt_of_rowOne_above {rows : Rows}
    (hR : presents (· ≤ 2) false rows) {c b d : Ord}
    (hcb : c < b) (hbd : b < d) (h2cb : rows 2 c b) (h1bd : rows 1 b d) :
    ∃ b' < b, c < b' ∧ rows 2 c b' := by
  have h1 : (· ≤ 2) (1 : ℕ) := by decide
  -- Formula `∃ y, ¬ ¬ (¬ (y ≤ c) ∧ R 2 c y)`, i.e. `∃ y, c < y ∧ R 2 c y`, with parameter `v 0 = c < b`.
  let mat : Matrix := .neg (.conj (.neg (.le 0 1)) (.row 2 1 0))
  have hscope : mat.inScope ([1].sum + 1) := by
    simp [mat, Matrix.inScope]
  let v : ℕ → Ord := fun _ => c
  have hv : ∀ i < 1, v i < b := fun _ _ => hcb
  have hsat_d : sigma rows (· ≤ 2) false d mat [1] v := by
    simp only [sigma]
    refine ⟨fun _ => b, fun _ => hbd, ?_⟩
    simp [mat, Matrix.eval, v, h2cb, not_le.mpr hcb]
  have hsat_b : sigma rows (· ≤ 2) false b mat [1] v :=
    (((hR.2 1 Nat.one_pos h1 b d).mp h1bd).2 [1] (by simp) 1 mat hscope v hv).mpr hsat_d
  simp only [sigma] at hsat_b
  obtain ⟨w, hw, heval⟩ := hsat_b
  simp [mat, Matrix.eval, v] at heval
  exact ⟨w 0, hw 0, heval.1, heval.2⟩

/-! ## 1. The 3-point code `Q_2` (`0 <_2 1`, `0 <_2 2`) -/

def q2Rel (i j : ℕ) : Prop := i = j ∨ i = 0

instance (i j : ℕ) : Decidable (q2Rel i j) := by
  unfold q2Rel; infer_instance

@[irreducible] def q2Code : ℕ :=
  encodeMatrix 2 3 (fun _ i j => decide (q2Rel i j))

theorem q2Code_size : size q2Code = 3 := by
  unfold q2Code; exact size_encodeMatrix _ _ _

theorem q2Code_first {i j : ℕ} (hi : i < 3) (hj : j < 3) :
    rel q2Code 1 i j ↔ q2Rel i j := by
  unfold q2Code
  rw [rel_encodeMatrix _ _ _ (by decide) (by decide) hi hj]
  simp

theorem q2Code_second {i j : ℕ} (hi : i < 3) (hj : j < 3) :
    rel q2Code 2 i j ↔ q2Rel i j := by
  unfold q2Code
  rw [rel_encodeMatrix _ _ _ (by decide) (by decide) hi hj]
  simp

theorem q2Code_pattern : pattern 2 q2Code := by
  refine ⟨by rw [q2Code_size]; decide, ?_⟩
  intro r hr x hx y hy z hz
  rw [q2Code_size] at hx hy hz
  have hz0 (a b : ℕ) : rel q2Code 0 a b ↔ a ≤ b := by simp [rel]
  rcases (show r = 0 ∨ r = 1 by omega) with rfl | rfl
  · simp only [zero_add, q2Code_first hx hx, q2Code_first hx hy,
      q2Code_first hy hz, q2Code_first hx hz, hz0]
    unfold q2Rel; omega
  · simp only [show 1 + 1 = 2 from rfl, q2Code_second hx hx,
      q2Code_second hx hy, q2Code_second hy hz, q2Code_second hx hz,
      q2Code_first hx hy, q2Code_first hy hz]
    unfold q2Rel; omega

def RealizesQ2 (rows : Rows) (f : Fin 3 → Ord) : Prop :=
  StrictMono f ∧ rows 2 (f 0) (f 1) ∧ rows 2 (f 0) (f 2)

noncomputable def q2Value : Ord := canonicalValue 2 q2Code

theorem q2Value_spec {rows : Rows} (hR : presents (· ≤ 2) false rows) :
    valueIs rows 2 q2Code q2Value := by
  rw [q2Value, ← codeValue_eq_canonical hR q2Code_pattern]
  exact codeValue_valueIs hR q2Code_pattern

def toQ2Idx (i : Fin 3) : Fin (size q2Code) :=
  ⟨i.val, by rw [q2Code_size]; exact i.isLt⟩

def fromQ2Idx (i : Fin (size q2Code)) : Fin 3 :=
  ⟨i.val, by rw [← q2Code_size]; exact i.isLt⟩

theorem q2Value_attained {rows : Rows} (hR : presents (· ≤ 2) false rows) :
    ∃ f : Fin 3 → Ord, RealizesQ2 rows f ∧ f 2 = q2Value := by
  obtain ⟨g, hg, hmax⟩ := (q2Value_spec hR).1
  let f := g ∘ toQ2Idx
  have hf_mono : StrictMono f := fun i j hij => hg.1 hij
  have hf01 : rows 2 (f 0) (f 1) :=
    hg.2 2 le_rfl (toQ2Idx 0) (toQ2Idx 1) ((q2Code_second (by decide) (by decide)).2 (Or.inr rfl))
  have hf02 : rows 2 (f 0) (f 2) :=
    hg.2 2 le_rfl (toQ2Idx 0) (toQ2Idx 2) ((q2Code_second (by decide) (by decide)).2 (Or.inr rfl))
  refine ⟨f, ⟨hf_mono, hf01, hf02⟩, le_antisymm (hmax.2 ⟨_, rfl⟩) ?_⟩
  obtain ⟨i, hi⟩ := hmax.1
  have hle := hf_mono.monotone (show fromQ2Idx i ≤ (2 : Fin 3) from
    show (fromQ2Idx i).val ≤ 2 by have := (fromQ2Idx i).isLt; omega)
  change g i ≤ f 2 at hle
  exact hi ▸ hle

theorem q2Value_le {rows : Rows} (hR : presents (· ≤ 2) false rows)
    {f : Fin 3 → Ord} (hf : RealizesQ2 rows f) : q2Value ≤ f 2 := by
  have h1 : (· ≤ 2) (1 : ℕ) := by decide
  have h2 : (· ≤ 2) (2 : ℕ) := by decide
  apply (q2Value_spec hR).2
  refine ⟨f ∘ fromQ2Idx, ⟨fun i j hij => hf.1 hij, ?_⟩, ⟨toQ2Idx 2, rfl⟩, ?_⟩
  · intro r hr i j hij
    have hi := (fromQ2Idx i).isLt
    have hj := (fromQ2Idx j).isLt
    rcases (show r = 0 ∨ r = 1 ∨ r = 2 by omega) with rfl | rfl | rfl
    · exact (hR.1 _ _).2 (hf.1.monotone (by simpa [rel, fromQ2Idx] using hij))
    · have hrel := (q2Code_first hi hj).1 hij
      rcases hrel with heq | h0
      · have : fromQ2Idx i = fromQ2Idx j := Fin.ext heq
        rw [Function.comp_apply, Function.comp_apply, this]
        exact (hR.2 1 Nat.one_pos h1 _ _).2 ⟨le_rfl, fun _ _ _ _ _ _ _ => Iff.rfl⟩
      · have hi0 : fromQ2Idx i = 0 := Fin.ext h0
        rw [Function.comp_apply, Function.comp_apply, hi0]
        match hfv : fromQ2Idx j with
        | ⟨0, _⟩ => exact (hR.2 1 Nat.one_pos h1 _ _).2 ⟨le_rfl, fun _ _ _ _ _ _ _ => Iff.rfl⟩
        | ⟨1, _⟩ => exact presented_row_down hR h1 h2 (by decide) hf.2.1
        | ⟨2, _⟩ => exact presented_row_down hR h1 h2 (by decide) hf.2.2
    · have hrel := (q2Code_second hi hj).1 hij
      rcases hrel with heq | h0
      · have : fromQ2Idx i = fromQ2Idx j := Fin.ext heq
        rw [Function.comp_apply, Function.comp_apply, this]
        exact (hR.2 2 (by decide) h2 _ _).2 ⟨le_rfl, fun _ _ _ _ _ _ _ => Iff.rfl⟩
      · have hi0 : fromQ2Idx i = 0 := Fin.ext h0
        rw [Function.comp_apply, Function.comp_apply, hi0]
        match hfv : fromQ2Idx j with
        | ⟨0, _⟩ => exact (hR.2 2 (by decide) h2 _ _).2 ⟨le_rfl, fun _ _ _ _ _ _ _ => Iff.rfl⟩
        | ⟨1, _⟩ => exact hf.2.1
        | ⟨2, _⟩ => exact hf.2.2
  · rintro _ ⟨i, rfl⟩
    exact hf.1.monotone (show fromQ2Idx i ≤ (2 : Fin 3) from
      show (fromQ2Idx i).val ≤ 2 by have := (fromQ2Idx i).isLt; omega)

/-- Every realization of `Q_2` already has its source coordinate at or above `σ`. -/
theorem iterationSup_le_q2Source {rows : Rows} (hR : presents (· ≤ 2) false rows)
    {f : Fin 3 → Ord} (hf : RealizesQ2 rows f) : iterationSup ≤ f 0 := by
  have h1 : (· ≤ 2) (1 : ℕ) := by decide
  have h2 : (· ≤ 2) (2 : ℕ) := by decide
  have hlim : Order.IsSuccLimit (f 2) :=
    strict_row_target_isLimit hR h2 le_rfl h2 (hf.1 (by decide : (0 : Fin 3) < 2)) hf.2.2
  obtain ⟨g, hg_mono, hg_lt, hg_r1⟩ :=
    ancestorSupply_of_second hR h1 h2 (hf.1 (by decide : (0 : Fin 3) < 1)) hf.2.1 1
  let r : Ord := g ⟨0, by decide⟩
  have hrc : r < f 0 := hg_lt ⟨0, by decide⟩
  have hr1c : rows 1 r (f 0) :=
    rowOne_between hR h1 hrc.le (hf.1 (by decide : (0 : Fin 3) < 1)).le (hg_r1 ⟨0, by decide⟩)
  have hc1b2 : rows 1 (f 0) (f 2) := presented_row_down hR h1 h2 (by decide) hf.2.2
  have hr1b2 : rows 1 r (f 2) := presented_row_trans hR h1 hr1c hc1b2
  apply Ordinal.iSup_le
  intro n
  have hcov := cov_of_pair_reaching_limit hR h1 h2 hrc
    (hf.1 (by decide : (0 : Fin 3) < 1))
    (hf.1 (by decide : (1 : Fin 3) < 2))
    hlim hr1b2 hc1b2 hf.2.1 (n + 1)
  have hsrc : minimumMap rows (RnLimitRowCode.diagram (n + 1)) (RnLimitRowCode.unitSource (n + 1)) ≤ f 0 := by
    simpa only [spanLabels_source] using minimumMap_le hcov (RnLimitRowCode.unitSource (n + 1))
  have hlt := (RnLimitRowCode.value_add_nat_lt_later_source hR (Nat.lt_succ_self n) 0).trans_le hsrc
  simpa only [Nat.cast_zero, add_zero] using hlt.le

/-- `σ < V(Q_2)`. -/
theorem iterationSup_lt_q2Value {rows : Rows} (hR : presents (· ≤ 2) false rows) :
    iterationSup < q2Value := by
  obtain ⟨f, hf, htop⟩ := q2Value_attained hR
  exact ((iterationSup_le_q2Source hR hf).trans_lt
    (hf.1 (by decide : (0 : Fin 3) < 2))).trans_eq htop

/-! ## 2. The 3-point code `P_3` (`0 <_2 1 <_1 2`) and 4-point code `D_lim` -/

def p3Second (i j : ℕ) : Prop := i = j ∨ i = 0 ∧ j = 1

instance (i j : ℕ) : Decidable (p3Second i j) := by
  unfold p3Second; infer_instance

@[irreducible] def p3Code : ℕ :=
  encodeMatrix 2 3 (fun r i j =>
    if r = 1 then decide (i ≤ j) else decide (p3Second i j))

theorem p3Code_size : size p3Code = 3 := by
  unfold p3Code; exact size_encodeMatrix _ _ _

theorem p3Code_first {i j : ℕ} (hi : i < 3) (hj : j < 3) :
    rel p3Code 1 i j ↔ i ≤ j := by
  unfold p3Code
  rw [rel_encodeMatrix _ _ _ (by decide) (by decide) hi hj]
  simp

theorem p3Code_second {i j : ℕ} (hi : i < 3) (hj : j < 3) :
    rel p3Code 2 i j ↔ p3Second i j := by
  unfold p3Code
  rw [rel_encodeMatrix _ _ _ (by decide) (by decide) hi hj]
  simp

theorem p3Code_pattern : pattern 2 p3Code := by
  refine ⟨by rw [p3Code_size]; decide, ?_⟩
  intro r hr x hx y hy z hz
  rw [p3Code_size] at hx hy hz
  have hz0 (a b : ℕ) : rel p3Code 0 a b ↔ a ≤ b := by simp [rel]
  rcases (show r = 0 ∨ r = 1 by omega) with rfl | rfl
  · simp only [zero_add, p3Code_first hx hx, p3Code_first hx hy,
      p3Code_first hy hz, p3Code_first hx hz, hz0]
    omega
  · simp only [show 1 + 1 = 2 from rfl, p3Code_second hx hx,
      p3Code_second hx hy, p3Code_second hy hz, p3Code_second hx hz,
      p3Code_first hx hy, p3Code_first hy hz]
    unfold p3Second; omega

def RealizesP3 (rows : Rows) (f : Fin 3 → Ord) : Prop :=
  StrictMono f ∧ rows 2 (f 0) (f 1) ∧ rows 1 (f 1) (f 2)

noncomputable def p3Value : Ord := canonicalValue 2 p3Code

theorem p3Value_spec {rows : Rows} (hR : presents (· ≤ 2) false rows) :
    valueIs rows 2 p3Code p3Value := by
  rw [p3Value, ← codeValue_eq_canonical hR p3Code_pattern]
  exact codeValue_valueIs hR p3Code_pattern

def toP3Idx (i : Fin 3) : Fin (size p3Code) :=
  ⟨i.val, by rw [p3Code_size]; exact i.isLt⟩

def fromP3Idx (i : Fin (size p3Code)) : Fin 3 :=
  ⟨i.val, by rw [← p3Code_size]; exact i.isLt⟩

theorem p3Value_attained {rows : Rows} (hR : presents (· ≤ 2) false rows) :
    ∃ f : Fin 3 → Ord, RealizesP3 rows f ∧ f 2 = p3Value := by
  obtain ⟨g, hg, hmax⟩ := (p3Value_spec hR).1
  let f := g ∘ toP3Idx
  have hf_mono : StrictMono f := fun i j hij => hg.1 hij
  have hf01 : rows 2 (f 0) (f 1) :=
    hg.2 2 le_rfl (toP3Idx 0) (toP3Idx 1) ((p3Code_second (by decide) (by decide)).2 (Or.inr ⟨rfl, rfl⟩))
  have hf12 : rows 1 (f 1) (f 2) :=
    hg.2 1 (by decide) (toP3Idx 1) (toP3Idx 2) ((p3Code_first (by decide) (by decide)).2 (by decide))
  refine ⟨f, ⟨hf_mono, hf01, hf12⟩, le_antisymm (hmax.2 ⟨_, rfl⟩) ?_⟩
  obtain ⟨i, hi⟩ := hmax.1
  have hle := hf_mono.monotone (show fromP3Idx i ≤ (2 : Fin 3) from
    show (fromP3Idx i).val ≤ 2 by have := (fromP3Idx i).isLt; omega)
  change g i ≤ f 2 at hle
  exact hi ▸ hle

theorem p3Value_le {rows : Rows} (hR : presents (· ≤ 2) false rows)
    {f : Fin 3 → Ord} (hf : RealizesP3 rows f) : p3Value ≤ f 2 := by
  have h1 : (· ≤ 2) (1 : ℕ) := by decide
  have h2 : (· ≤ 2) (2 : ℕ) := by decide
  have h101 : rows 1 (f 0) (f 1) := presented_row_down hR h1 h2 (by decide) hf.2.1
  have h102 : rows 1 (f 0) (f 2) := presented_row_trans hR h1 h101 hf.2.2
  apply (p3Value_spec hR).2
  refine ⟨f ∘ fromP3Idx, ⟨fun i j hij => hf.1 hij, ?_⟩, ⟨toP3Idx 2, rfl⟩, ?_⟩
  · intro r hr i j hij
    have hi := (fromP3Idx i).isLt
    have hj := (fromP3Idx j).isLt
    rcases (show r = 0 ∨ r = 1 ∨ r = 2 by omega) with rfl | rfl | rfl
    · exact (hR.1 _ _).2 (hf.1.monotone (by simpa [rel, fromP3Idx] using hij))
    · have hle : (fromP3Idx i).val ≤ (fromP3Idx j).val := (p3Code_first hi hj).1 hij
      rw [Function.comp_apply, Function.comp_apply]
      match hfi : fromP3Idx i, hfj : fromP3Idx j with
      | ⟨0, _⟩, ⟨0, _⟩ | ⟨1, _⟩, ⟨1, _⟩ | ⟨2, _⟩, ⟨2, _⟩ =>
        exact (hR.2 1 Nat.one_pos h1 _ _).2 ⟨le_rfl, fun _ _ _ _ _ _ _ => Iff.rfl⟩
      | ⟨0, _⟩, ⟨1, _⟩ => exact h101
      | ⟨0, _⟩, ⟨2, _⟩ => exact h102
      | ⟨1, _⟩, ⟨2, _⟩ => exact hf.2.2
      | ⟨1, _⟩, ⟨0, _⟩ | ⟨2, _⟩, ⟨0, _⟩ | ⟨2, _⟩, ⟨1, _⟩ =>
        simp [hfi, hfj] at hle
    · have hrel := (p3Code_second hi hj).1 hij
      rcases hrel with heq | ⟨hi0, hj1⟩
      · have : fromP3Idx i = fromP3Idx j := Fin.ext heq
        rw [Function.comp_apply, Function.comp_apply, this]
        exact (hR.2 2 (by decide) h2 _ _).2 ⟨le_rfl, fun _ _ _ _ _ _ _ => Iff.rfl⟩
      · have hi' : fromP3Idx i = 0 := Fin.ext hi0
        have hj' : fromP3Idx j = 1 := Fin.ext hj1
        rw [Function.comp_apply, Function.comp_apply, hi', hj']
        exact hf.2.1
  · rintro _ ⟨i, rfl⟩
    exact hf.1.monotone (show fromP3Idx i ≤ (2 : Fin 3) from
      show (fromP3Idx i).val ≤ 2 by have := (fromP3Idx i).isLt; omega)

/-- `V(Q_2) < V(P_3)`: reflecting `f 0 <_2 f 1` below `f 1 <_1 f 2` produces a cover
of `Q_2` with top `f 1 < f 2`. -/
theorem q2Value_lt_p3Value {rows : Rows} (hR : presents (· ≤ 2) false rows) :
    q2Value < p3Value := by
  obtain ⟨f, hf, htop⟩ := p3Value_attained hR
  obtain ⟨b', hb'lt, hcb', h2cb'⟩ :=
    exists_rowTwo_lt_of_rowOne_above hR
      (hf.1 (by decide : (0 : Fin 3) < 1))
      (hf.1 (by decide : (1 : Fin 3) < 2))
      hf.2.1 hf.2.2
  let g : Fin 3 → Ord := ![f 0, b', f 1]
  have hg : RealizesQ2 rows g := by
    refine ⟨?_, h2cb', hf.2.1⟩
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp [g] at hij ⊢
    · exact hcb'
    · exact hf.1 (by decide : (0 : Fin 3) < 1)
    · exact hb'lt
  exact (q2Value_le hR hg).trans_lt
    ((hf.1 (by decide : (1 : Fin 3) < 2)).trans_eq htop)

/-! ## 3. The 4-point code `D_lim := prefixCode 4` and equality `V(P_3) = V(D_lim)` -/

@[irreducible] def dlimCode : ℕ := prefixCode 4

theorem dlimCode_size : size dlimCode = 4 := by
  unfold dlimCode; exact prefixCode_size 4

theorem dlimCode_first {i j : ℕ} (hi : i < 4) (hj : j < 4) :
    rel dlimCode 1 i j ↔ i ≤ j := by
  unfold dlimCode; exact prefixCode_first hi hj

theorem dlimCode_second {i j : ℕ} (hi : i < 4) (hj : j < 4) :
    rel dlimCode 2 i j ↔ RnSigmaIntervening.second i j := by
  unfold dlimCode; exact prefixCode_second hi hj

theorem dlimCode_pattern : pattern 2 dlimCode := by
  refine ⟨by rw [dlimCode_size]; decide, ?_⟩
  intro r hr x hx y hy z hz
  rw [dlimCode_size] at hx hy hz
  have hz0 (a b : ℕ) : rel dlimCode 0 a b ↔ a ≤ b := by simp [rel]
  rcases (show r = 0 ∨ r = 1 by omega) with rfl | rfl
  · simp only [zero_add, dlimCode_first hx hx, dlimCode_first hx hy,
      dlimCode_first hy hz, dlimCode_first hx hz, hz0]
    omega
  · simp only [show 1 + 1 = 2 from rfl, dlimCode_second hx hx,
      dlimCode_second hx hy, dlimCode_second hy hz, dlimCode_second hx hz,
      dlimCode_first hx hy, dlimCode_first hy hz]
    unfold RnSigmaIntervening.second; omega

def RealizesDlim (rows : Rows) (f : Fin 4 → Ord) : Prop :=
  StrictMono f ∧
    (∀ i j : Fin 4, i ≤ j → rows 1 (f i) (f j)) ∧
    rows 2 (f 1) (f 2)

noncomputable def dlimValue : Ord := canonicalValue 2 dlimCode

theorem dlimValue_spec {rows : Rows} (hR : presents (· ≤ 2) false rows) :
    valueIs rows 2 dlimCode dlimValue := by
  rw [dlimValue, ← codeValue_eq_canonical hR dlimCode_pattern]
  exact codeValue_valueIs hR dlimCode_pattern

def toDlimIdx (i : Fin 4) : Fin (size dlimCode) :=
  ⟨i.val, by rw [dlimCode_size]; exact i.isLt⟩

def fromDlimIdx (i : Fin (size dlimCode)) : Fin 4 :=
  ⟨i.val, by rw [← dlimCode_size]; exact i.isLt⟩

theorem dlimValue_attained {rows : Rows} (hR : presents (· ≤ 2) false rows) :
    ∃ f : Fin 4 → Ord, RealizesDlim rows f ∧ f 3 = dlimValue := by
  obtain ⟨g, hg, hmax⟩ := (dlimValue_spec hR).1
  let f := g ∘ toDlimIdx
  have hf_mono : StrictMono f := fun i j hij => hg.1 hij
  have hf1 : ∀ i j : Fin 4, i ≤ j → rows 1 (f i) (f j) := fun i j hij =>
    hg.2 1 (by decide) (toDlimIdx i) (toDlimIdx j) ((dlimCode_first i.isLt j.isLt).2 hij)
  have hf2 : rows 2 (f 1) (f 2) :=
    hg.2 2 le_rfl (toDlimIdx 1) (toDlimIdx 2)
      ((dlimCode_second (by decide) (by decide)).2 (Or.inr ⟨rfl, rfl⟩))
  refine ⟨f, ⟨hf_mono, hf1, hf2⟩, le_antisymm (hmax.2 ⟨_, rfl⟩) ?_⟩
  obtain ⟨i, hi⟩ := hmax.1
  have hle := hf_mono.monotone (show fromDlimIdx i ≤ (3 : Fin 4) from
    show (fromDlimIdx i).val ≤ 3 by have := (fromDlimIdx i).isLt; omega)
  change g i ≤ f 3 at hle
  exact hi ▸ hle

theorem dlimValue_le {rows : Rows} (hR : presents (· ≤ 2) false rows)
    {f : Fin 4 → Ord} (hf : RealizesDlim rows f) : dlimValue ≤ f 3 := by
  have h2 : (· ≤ 2) (2 : ℕ) := by decide
  apply (dlimValue_spec hR).2
  refine ⟨f ∘ fromDlimIdx, ⟨fun i j hij => hf.1 hij, ?_⟩, ⟨toDlimIdx 3, rfl⟩, ?_⟩
  · intro r hr i j hij
    have hi := (fromDlimIdx i).isLt
    have hj := (fromDlimIdx j).isLt
    rcases (show r = 0 ∨ r = 1 ∨ r = 2 by omega) with rfl | rfl | rfl
    · exact (hR.1 _ _).2 (hf.1.monotone (by simpa [rel, fromDlimIdx] using hij))
    · exact hf.2.1 _ _ ((dlimCode_first hi hj).1 hij)
    · have hrel := (dlimCode_second hi hj).1 hij
      rcases hrel with heq | ⟨hi1, hj2⟩
      · have : fromDlimIdx i = fromDlimIdx j := Fin.ext heq
        rw [Function.comp_apply, Function.comp_apply, this]
        exact (hR.2 2 (by decide) h2 _ _).2 ⟨le_rfl, fun _ _ _ _ _ _ _ => Iff.rfl⟩
      · have hi' : fromDlimIdx i = 1 := Fin.ext hi1
        have hj' : fromDlimIdx j = 2 := Fin.ext hj2
        rw [Function.comp_apply, Function.comp_apply, hi', hj']
        exact hf.2.2
  · rintro _ ⟨i, rfl⟩
    exact hf.1.monotone (show fromDlimIdx i ≤ (3 : Fin 4) from
      show (fromDlimIdx i).val ≤ 3 by have := (fromDlimIdx i).isLt; omega)

/-- `V(P_3) = V(D_lim)`: the extra row-one ancestor `0` in `D_lim` is supplied freely
by `RnAncestorSupply.ancestorSupply_of_second`. -/
theorem p3Value_eq_dlimValue {rows : Rows} (hR : presents (· ≤ 2) false rows) :
    p3Value = dlimValue := by
  apply le_antisymm
  · obtain ⟨f, hf, htop⟩ := dlimValue_attained hR
    let g : Fin 3 → Ord := fun i => f ⟨i.val + 1, by omega⟩
    have hg : RealizesP3 rows g :=
      ⟨fun i j hij => hf.1 (show (⟨i.val + 1, _⟩ : Fin 4) < ⟨j.val + 1, _⟩ from
        Nat.succ_lt_succ hij),
       hf.2.2,
       hf.2.1 2 3 (by decide)⟩
    exact (p3Value_le hR hg).trans_eq htop
  · have h1 : (· ≤ 2) (1 : ℕ) := by decide
    have h2 : (· ≤ 2) (2 : ℕ) := by decide
    obtain ⟨f, hf, htop⟩ := p3Value_attained hR
    obtain ⟨a, _, ha_lt, ha_r1⟩ :=
      ancestorSupply_of_second hR h1 h2 (hf.1 (by decide : (0 : Fin 3) < 1)) hf.2.1 1
    let r : Ord := a ⟨0, by decide⟩
    have hrc : r < f 0 := ha_lt ⟨0, by decide⟩
    have hr1c : rows 1 r (f 0) :=
      rowOne_between hR h1 hrc.le (hf.1 (by decide : (0 : Fin 3) < 1)).le (ha_r1 ⟨0, by decide⟩)
    have h101 : rows 1 (f 0) (f 1) := presented_row_down hR h1 h2 (by decide) hf.2.1
    have h102 : rows 1 (f 0) (f 2) := presented_row_trans hR h1 h101 hf.2.2
    let g : Fin 4 → Ord := ![r, f 0, f 1, f 2]
    have hg_mono : StrictMono g := by
      intro i j hij
      fin_cases i <;> fin_cases j <;> simp [g] at hij ⊢
      · exact hrc
      · exact hrc.trans (hf.1 (by decide : (0 : Fin 3) < 1))
      · exact hrc.trans (hf.1 (by decide : (0 : Fin 3) < 2))
      · exact hf.1 (by decide : (0 : Fin 3) < 1)
      · exact hf.1 (by decide : (0 : Fin 3) < 2)
      · exact hf.1 (by decide : (1 : Fin 3) < 2)
    have hg_r1 : ∀ i j : Fin 4, i ≤ j → rows 1 (g i) (g j) := by
      intro i j hij
      fin_cases i <;> fin_cases j <;> simp [g] at hij ⊢
      · exact (hR.2 1 Nat.one_pos h1 _ _).2 ⟨le_rfl, fun _ _ _ _ _ _ _ => Iff.rfl⟩
      · exact hr1c
      · exact presented_row_trans hR h1 hr1c h101
      · exact presented_row_trans hR h1 hr1c h102
      · exact (hR.2 1 Nat.one_pos h1 _ _).2 ⟨le_rfl, fun _ _ _ _ _ _ _ => Iff.rfl⟩
      · exact h101
      · exact h102
      · exact (hR.2 1 Nat.one_pos h1 _ _).2 ⟨le_rfl, fun _ _ _ _ _ _ _ => Iff.rfl⟩
      · exact hf.2.2
      · exact (hR.2 1 Nat.one_pos h1 _ _).2 ⟨le_rfl, fun _ _ _ _ _ _ _ => Iff.rfl⟩
    exact (dlimValue_le hR ⟨hg_mono, hg_r1, hf.2.1⟩).trans_eq htop

/-- `V(D_lim) < v_5`: restricting an optimal cover of `P_5` to its first four points. -/
theorem dlimValue_lt_v5 {rows : Rows} (hR : presents (· ≤ 2) false rows) :
    dlimValue < RnSigmaIntervening.value := by
  obtain ⟨f, hf, htop⟩ := RnSigmaIntervening.value_attained hR
  let g : Fin 4 → Ord := fun i => f ⟨i.val, by omega⟩
  have hg : RealizesDlim rows g :=
    ⟨fun i j hij => hf.1 hij,
     fun i j hij => hf.2.1 ⟨i.val, by omega⟩ ⟨j.val, by omega⟩ hij,
     hf.2.2 1 2 (Or.inr ⟨rfl, rfl⟩)⟩
  exact (dlimValue_le hR hg).trans_lt
    ((hf.1 (by decide : (3 : Fin 5) < 4)).trans_eq htop)

/-! ## 4. Main hierarchy and refutation theorems -/

/-- Full strict hierarchy strictly between `σ` and `C(2, 0)`. -/
theorem sigma_hierarchy {rows : Rows} (hR : presents (· ≤ 2) false rows) :
    iterationSup < q2Value ∧
      q2Value < p3Value ∧
      p3Value = dlimValue ∧
      dlimValue < RnSigmaIntervening.value ∧
      RnSigmaIntervening.value < RnCrossBlockCode.value 2 0 :=
  ⟨iterationSup_lt_q2Value hR,
   q2Value_lt_p3Value hR,
   p3Value_eq_dlimValue hR,
   dlimValue_lt_v5 hR,
   RnSigmaIntervening.value_lt_chain_value hR⟩

/-- Refutation of `I1-RN-SIGMA-CUT.md`'s target lemma: `v_5` is NOT least above `σ`. -/
theorem v5_not_least_above_sigma {rows : Rows} (hR : presents (· ≤ 2) false rows) :
    ¬ ∀ c, pattern 2 c → iterationSup < canonicalValue 2 c →
      RnSigmaIntervening.value ≤ canonicalValue 2 c := by
  intro hall
  have hle := hall q2Code q2Code_pattern (iterationSup_lt_q2Value hR)
  have hlt := (q2Value_lt_p3Value hR).trans
    ((p3Value_eq_dlimValue hR).trans_lt (dlimValue_lt_v5 hR))
  exact (not_le.mpr hlt) hle

/-- Neither `D_lim` nor `P_3` is least above `σ`. -/
theorem dlim_not_least_above_sigma {rows : Rows} (hR : presents (· ≤ 2) false rows) :
    ¬ ∀ c, pattern 2 c → iterationSup < canonicalValue 2 c →
      dlimValue ≤ canonicalValue 2 c := by
  intro hall
  have hle := hall q2Code q2Code_pattern (iterationSup_lt_q2Value hR)
  have hlt := (q2Value_lt_p3Value hR).trans_eq (p3Value_eq_dlimValue hR)
  exact (not_le.mpr hlt) hle

/-- Sharpened upper bound on the least canonical value `ν` above `σ`:
`σ < ν ≤ V(Q_2) < V(P_3) = V(D_lim) < v_5 < C(2, 0)`. -/
theorem exists_least_above_sigma_le_q2 {rows : Rows} (hR : presents (· ≤ 2) false rows) :
    ∃ v : canonicalRange 2,
      IsLeast {w : canonicalRange 2 | iterationSup < w.val} v ∧
      v.val ≤ q2Value ∧
      valueIndex v = (⨆ k, valueIndex (B k)) ∧
      valueIndex v = (⨆ m : ℕ, valueIndex (B (2 ^ (m + 1) - 1))) := by
  obtain ⟨v, hv, _, hidx1, hidx2⟩ := exists_least_above_iterationSup hR
  refine ⟨v, hv, ?_, hidx1, hidx2⟩
  exact hv.2 (show iterationSup < (⟨q2Value, ⟨q2Code, q2Code_pattern, rfl⟩⟩ : canonicalRange 2).val
    from iterationSup_lt_q2Value hR)

#print axioms sigma_hierarchy
#print axioms v5_not_least_above_sigma
#print axioms dlim_not_least_above_sigma
#print axioms exists_least_above_sigma_le_q2

end LogicUnity.CrossRepo.RnSigmaRefutation
