import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Tactic.Module

namespace LogicUnity.Lanes.AstraC4

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- A three-cycle of lines outside an invariant hyperplane creates a nonzero difference in
the hyperplane whose cube action comes from the one-dimensional quotient. The difference
cannot itself transform by the quotient scalar. -/
theorem ternary_cycle_contradiction (X : V ≃ₗ[ℝ] V) (W L₀ L₁ L₂ : Submodule ℝ V)
    (hW : Module.finrank ℝ (V ⧸ W) = 1) (hXW : W.map X.toLinearMap ≤ W)
    (hL₀ : Module.finrank ℝ L₀ = 1) (h₀₁ : L₀.map X.toLinearMap = L₁)
    (h₁₂ : L₁.map X.toLinearMap = L₂) (h₂₀ : L₂.map X.toLinearMap = L₀)
    (hne : L₀ ≠ L₁) (hout : ¬ L₀ ≤ W)
    (hroot : ∀ d ∈ W, d ≠ 0 → ∀ μ : ℝ, X (X (X d)) = μ ^ 3 • d → X d = μ • d) :
    False := by
  classical
  obtain ⟨x, hx, hxW⟩ := Set.not_subset.mp hout
  have hxq : W.mkQ x ≠ 0 := fun h => hxW ((Submodule.Quotient.mk_eq_zero W).mp h)
  have hx0 : x ≠ 0 := fun h => hxW (h ▸ W.zero_mem)
  letI : Module.Finite ℝ L₀ := Module.finite_of_finrank_pos (by rw [hL₀]; decide)
  have hspan : Submodule.span ℝ {x} = L₀ := by
    apply Submodule.eq_of_le_of_finrank_le ((Submodule.span_singleton_le_iff_mem x L₀).mpr hx)
    rw [hL₀, finrank_span_singleton hx0]
  let Q := W.mapQ W X.toLinearMap (Submodule.map_le_iff_le_comap.mp hXW)
  obtain ⟨μ, hμQ, _⟩ := LinearMap.existsUnique_eq_smul_id_of_finrank_eq_one hW Q
  have hquot (y : V) : W.mkQ (X y) = μ • W.mkQ y := by
    change Q (W.mkQ y) = _
    simp [hμQ]
  have hμ : μ ≠ 0 := by
    intro h
    apply hxq
    simpa [h] using hquot (X.symm x)
  have hquotCube (y : V) : W.mkQ (X (X (X y))) = μ ^ 3 • W.mkQ y := by
    simp only [hquot]
    module
  have nextMem {L M : Submodule ℝ V} (h : L.map X.toLinearMap = M) {y : V}
      (hy : y ∈ L) : X y ∈ M := by
    rw [← h]
    exact Submodule.mem_map_of_mem hy
  have hxCube := nextMem h₂₀ (nextMem h₁₂ (nextMem h₀₁ hx))
  rw [← hspan] at hxCube
  obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp hxCube
  have hcube : X (X (X x)) = μ ^ 3 • x := by
    have h := congrArg W.mkQ ha
    rw [map_smul, hquotCube] at h
    rw [← ha, smul_left_injective ℝ hxq h]
  let d := X x - μ • x
  have hdW : d ∈ W := by
    apply (Submodule.Quotient.mk_eq_zero W).mp
    change W.mkQ (X x - μ • x) = 0
    rw [map_sub, hquot, map_smul, sub_self]
  have hd0 : d ≠ 0 := by
    intro h
    apply hne
    have hXx : X.toLinearMap x = μ • x := sub_eq_zero.mp h
    rw [← h₀₁, ← hspan, Submodule.map_span, Set.image_singleton, hXx,
      Submodule.span_singleton_smul_eq (isUnit_iff_ne_zero.mpr hμ)]
  have hdCube : X (X (X d)) = μ ^ 3 • d := by
    simp only [d, map_sub, map_smul, hcube]
    module
  have hdX := hroot d hdW hd0 μ hdCube
  have hdXX : X (X d) = μ • (μ • d) := by rw [hdX, map_smul, hdX]
  have hsum : X (X d) + μ • X d + μ ^ 2 • d = 0 := by
    simp only [d, map_sub, map_smul, hcube]
    module
  have hzero : (3 * μ ^ 2) • d = 0 := calc
    _ = X (X d) + μ • X d + μ ^ 2 • d := by
      rw [hdXX, hdX]
      module
    _ = 0 := hsum
  exact (smul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero _ hμ)) hd0) hzero

/-- Scalar action on the hyperplane implies the required uniqueness of real cube roots. -/
theorem ternary_cycle_contradiction_of_scalar
    (X : V ≃ₗ[ℝ] V) (W L₀ L₁ L₂ : Submodule ℝ V)
    (hW : Module.finrank ℝ (V ⧸ W) = 1) (hXW : W.map X.toLinearMap ≤ W)
    (hL₀ : Module.finrank ℝ L₀ = 1) (h₀₁ : L₀.map X.toLinearMap = L₁)
    (h₁₂ : L₁.map X.toLinearMap = L₂) (h₂₀ : L₂.map X.toLinearMap = L₀)
    (hne : L₀ ≠ L₁) (hout : ¬ L₀ ≤ W)
    (hscalar : ∃ a : ℝ, ∀ d ∈ W, X d = a • d) : False := by
  apply ternary_cycle_contradiction X W L₀ L₁ L₂ hW hXW hL₀ h₀₁ h₁₂ h₂₀ hne hout
  obtain ⟨a, ha⟩ := hscalar
  intro d hd hd0 μ hdCube
  have hdX := ha d hd
  have hc : a ^ 3 • d = μ ^ 3 • d := by
    rw [← hdCube]
    simp only [hdX, map_smul]
    module
  have heq : a = μ := (show Odd (3 : ℕ) by decide).pow_injective
    (smul_left_injective ℝ hd0 hc)
  simpa [heq] using hdX

end LogicUnity.Lanes.AstraC4
