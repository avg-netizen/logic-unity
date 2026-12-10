import LogicUnity.TrackC.Derivation

/-!
# LogicUnity.TrackC.ProofsOrbit

Orbit-certificate theorems for the Collatz rewriting system `𝒯` (notes C-R06, C-R07),
all from the single derivation `cert47 : ◁202▷ →⁺ ◁20202▷`.

* `no_strict_of_dominating` : the general principle — if the corner entry at `◁20202▷` is
  at least the corner entry at `◁202▷`, no rule is strict.
* `theorem_S` : in every dimension, over the reals, if the matrices of the digits `0` and
  `2` have every diagonal entry at least 1 (and first diagonal entries are at least 1 for
  all symbols), no rule is strict.
* `target_theoremU` : the supervisor's target `Target_TheoremU` (unitriangular, every
  dimension) as a corollary.
* `dim2_natural` : dimension 2, matrices with natural-number entries and first diagonal
  entry at least 1, no assumption on shape: no rule is strict.

`Target_Dim2General` (real entries) is *not* proved: the pumping step `A * A ≥ A` fails
for a real matrix whose second diagonal entry lies strictly between 0 and 1.
-/

namespace LogicUnity.TrackC

open Matrix

variable {d : ℕ}

/-- The general principle: a potential that is not smaller at the end of `cert47` than at
its start cannot be lowered by any rule. -/
theorem no_strict_of_dominating (I : MatrixInterp d) (hw : I.WeaklyOrients)
    (h00 : ∀ σ, 1 ≤ I.mat σ 0 0)
    (hdom : I.eval s47 0 (Fin.last d) ≤ I.eval e425 0 (Fin.last d)) :
    ∀ r : Rule, ¬ I.StrictlyOrients r := by
  intro r hs
  obtain ⟨m₁, m₂, h1, h2, h3⟩ := cert47_uses r
  have a1 := I.rewrites_matGE hw h1 0 (Fin.last d)
  have a2 := I.step_strict hw h00 hs h2
  have a3 := I.rewrites_matGE hw h3 0 (Fin.last d)
  linarith

/-- A matrix with non-negative entries and diagonal entries at least 1 dominates the
identity. -/
theorem matGE_one_of_diag {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : ∀ i j, 0 ≤ A i j) (hd : ∀ i, 1 ≤ A i i) : MatGE A 1 := by
  intro i j
  by_cases h : i = j
  · subst h; simpa using hd i
  · simpa [Matrix.one_apply, h] using hA i j

theorem eval_s47 (I : MatrixInterp d) :
    I.eval s47 = I.eval [.lmark, .d2] * I.eval [.d0, .d2] * I.eval [.rmark] := by
  rw [← I.eval_append, ← I.eval_append]; rfl

theorem eval_e425 (I : MatrixInterp d) :
    I.eval e425 =
      I.eval [.lmark, .d2] * (I.eval [.d0, .d2] * I.eval [.d0, .d2]) * I.eval [.rmark] := by
  rw [← I.eval_append, ← I.eval_append, ← I.eval_append]; rfl

/-- If the block `02` satisfies `A * A ≥ A`, the end of `cert47` dominates its start. -/
theorem dominating_of_block (I : MatrixInterp d)
    (hblock : MatGE (I.eval [.d0, .d2] * I.eval [.d0, .d2]) (I.eval [.d0, .d2])) :
    I.eval s47 0 (Fin.last d) ≤ I.eval e425 0 (Fin.last d) := by
  rw [eval_s47, eval_e425]
  exact matGE_mul (matGE_mul (matGE_refl _) hblock (I.eval_nonneg _) (fun i j => by
      rw [← I.eval_append]; exact I.eval_nonneg _ i j))
    (matGE_refl _) (fun i j => by
      rw [← I.eval_append]; exact I.eval_nonneg _ i j) (I.eval_nonneg _) 0 (Fin.last d)

/-- **Theorem S** (LU-C-T6), every dimension, real entries: if the digits `0` and `2` are
interpreted by matrices with all diagonal entries at least 1, no rule of `𝒯` is strict. -/
theorem theorem_S (I : MatrixInterp d) (hw : I.WeaklyOrients) (h00 : ∀ σ, 1 ≤ I.mat σ 0 0)
    (h0 : ∀ i, 1 ≤ I.mat .d0 i i) (h2 : ∀ i, 1 ≤ I.mat .d2 i i) :
    ∀ r : Rule, ¬ I.StrictlyOrients r := by
  apply no_strict_of_dominating I hw h00
  apply dominating_of_block
  -- A = D₀ D₂ ≥ 1, hence A * A ≥ A * 1 = A
  have hA1 : MatGE (I.eval [.d0, .d2]) 1 := by
    have e : I.eval [.d0, .d2] = I.mat .d0 * I.mat .d2 := by simp [MatrixInterp.eval]
    rw [e]
    have := matGE_mul (matGE_one_of_diag (I.nonneg .d0) h0) (matGE_one_of_diag (I.nonneg .d2) h2)
      (fun i j => by simp only [Matrix.one_apply]; split_ifs <;> norm_num) (I.nonneg .d2)
    simpa using this
  have := matGE_mul (matGE_refl (I.eval [.d0, .d2])) hA1 (I.eval_nonneg _) (I.eval_nonneg _)
  simpa using this

/-- The target `Target_TheoremU` (LU-C-T3): unitriangular interpretations, every dimension. -/
theorem target_theoremU : Target_TheoremU := by
  intro d I hU hw
  exact theorem_S I hw (fun σ => (hU.2 σ 0).ge) (fun i => (hU.2 .d0 i).ge) (fun i => (hU.2 .d2 i).ge)

/-! ### Dimension 2 with natural entries -/

/-- All entries are natural numbers. -/
def MatrixInterp.IsNatural (I : MatrixInterp d) : Prop :=
  ∀ σ i j, ∃ k : ℕ, I.mat σ i j = (k : ℝ)

theorem natural_mul {n : ℕ} {A B : Matrix (Fin n) (Fin n) ℝ}
    (hA : ∀ i j, ∃ k : ℕ, A i j = (k : ℝ)) (hB : ∀ i j, ∃ k : ℕ, B i j = (k : ℝ)) :
    ∀ i j, ∃ k : ℕ, (A * B) i j = (k : ℝ) := by
  choose f hf using hA
  choose g hg using hB
  intro i j
  refine ⟨∑ k, f i k * g k j, ?_⟩
  simp [Matrix.mul_apply, hf, hg]

/-- For a 3×3 matrix with natural entries, first entry at least 1 and last row `(0,0,1)`:
`A * A ≥ A`. -/
theorem sq_ge_self_dim2 {A : Matrix (Fin 3) (Fin 3) ℝ}
    (hnat : ∀ i j, ∃ k : ℕ, A i j = (k : ℝ)) (h00 : 1 ≤ A 0 0)
    (hbot : ∀ j, A (Fin.last 2) j = if j = Fin.last 2 then 1 else 0) : MatGE (A * A) A := by
  have hnn : ∀ i j, 0 ≤ A i j := fun i j => by
    obtain ⟨k, hk⟩ := hnat i j; rw [hk]; exact Nat.cast_nonneg k
  have h20 : A 2 0 = 0 := by
    have h := hbot 0; rw [if_neg (by decide)] at h; exact h
  have h21 : A 2 1 = 0 := by
    have h := hbot 1; rw [if_neg (by decide)] at h; exact h
  have h22 : A 2 2 = 1 := by
    have h := hbot 2; rw [if_pos (by decide)] at h; exact h
  have he : A 1 1 ≤ A 1 1 * A 1 1 := by
    obtain ⟨k, hk⟩ := hnat 1 1
    rw [hk]
    rcases Nat.eq_zero_or_pos k with rfl | hpos
    · simp
    · have : (1 : ℝ) ≤ k := by exact_mod_cast hpos
      nlinarith
  intro i j
  simp only [Matrix.mul_apply, Fin.sum_univ_three]
  fin_cases i <;> fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;>
    nlinarith [hnn 0 0, hnn 0 1, hnn 0 2, hnn 1 0, hnn 1 1, hnn 1 2, h20, h21, h22, he, h00,
      mul_nonneg (hnn 0 1) (hnn 1 0), mul_nonneg (hnn 0 1) (hnn 1 1), mul_nonneg (hnn 0 1) (hnn 1 2),
      mul_nonneg (hnn 1 0) (hnn 0 1), mul_nonneg (hnn 1 0) (hnn 0 2), mul_nonneg (hnn 1 1) (hnn 1 0),
      mul_nonneg (hnn 1 1) (hnn 1 2), mul_nonneg (hnn 0 0) (hnn 0 2),
      mul_le_mul_of_nonneg_right h00 (hnn 0 0), mul_le_mul_of_nonneg_right h00 (hnn 0 1),
      mul_le_mul_of_nonneg_left h00 (hnn 1 0)]

/-- **Theorem N in dimension 2** (LU-C-T7): no matrix interpretation of dimension 2 with
natural entries and first diagonal entries at least 1 — no assumption on shape or size —
orients all rules of `𝒯` weakly and any rule strictly. -/
theorem dim2_natural (I : MatrixInterp 2) (hnat : I.IsNatural) (h00 : ∀ σ, 1 ≤ I.mat σ 0 0)
    (hw : I.WeaklyOrients) : ∀ r : Rule, ¬ I.StrictlyOrients r := by
  apply no_strict_of_dominating I hw h00
  apply dominating_of_block
  have e : I.eval [.d0, .d2] = I.mat .d0 * I.mat .d2 := by simp [MatrixInterp.eval]
  apply sq_ge_self_dim2
  · rw [e]; exact natural_mul (hnat .d0) (hnat .d2)
  · exact I.eval_first h00 _
  · exact I.eval_bottom [.d0, .d2]

end LogicUnity.TrackC

#print axioms LogicUnity.TrackC.cert47_runs
#print axioms LogicUnity.TrackC.theorem_S
#print axioms LogicUnity.TrackC.target_theoremU
#print axioms LogicUnity.TrackC.dim2_natural
