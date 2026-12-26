-- Origin: logic-unity, module LogicUnity.CrossRepo.RnSigmaOmegaBound; 99 of 930 lines, cut by cut.py.
-- Author: Claude Opus 5.5 (co-author line of the commit).
import Mathlib.SetTheory.Ordinal.Notation
import LogicUnity.CrossRepo.RnAncestorSupply
import LogicUnity.CrossRepo.RnLimitIterationCode

/-! # RnSigmaOmegaBound

17 of the 43 declarations of the library file are kept. Used by other files, or end theorems, in the namespace LogicUnity.CrossRepo.RnSigmaOmegaBound:
`sOmegaCode`, `sOmegaCode_pattern`, `sOmegaValue`, `iterationSup_lt_sOmegaValue`.
-/

namespace LogicUnity.CrossRepo.RnSigmaOmegaBound

open OriginalProblems.Patterns Ordinal

open LogicUnity.CrossRepo.RnCorrespondenceCap

open LogicUnity.CrossRepo.RnWrappingMinima

open LogicUnity.CrossRepo.RnCodedMinima

open LogicUnity.CrossRepo.RnLimitIterationCode

open LogicUnity.CrossRepo.RnAncestorSupply

open Proofs.N61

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

end LogicUnity.CrossRepo.RnSigmaOmegaBound
