import LogicUnity.Lanes.AstraC2.Unipotent
import Mathlib.LinearAlgebra.Dimension.Constructions

namespace LogicUnity.Lanes.AstraC4

noncomputable section

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- A unit intertwined with its square and cube by units on a real plane is unipotent. -/
theorem translation_unipotent_dim_two [FiniteDimensional ℝ V]
    (hdim : Module.finrank ℝ V = 2) {X F A : Module.End ℝ V}
    (hx : IsUnit X) (hf : IsUnit F) (ha : IsUnit A)
    (h2 : X * F = F * X ^ 2) (h3 : X * A = A * X ^ 3) : (X - 1) ^ 3 = 0 := by
  classical
  have hdim' : Module.finrank ℝ (V × ℝ) = 3 := by
    rw [Module.finrank_prod, hdim, Module.finrank_self]
  let b := Module.finBasisOfFinrankEq ℝ (V × ℝ) hdim'
  let coord := LinearMap.toMatrixAlgEquiv b
  let pad := LinearMap.prodMapRingHom ℝ V ℝ
  let M := coord.toRingHom.comp pad
  let lift (G : Module.End ℝ V) : Module.End ℝ V × Module.End ℝ ℝ := (G, 1)
  have det_ne (G : Module.End ℝ V) (hg : IsUnit G) : (M (lift G)).det ≠ 0 := by
    have hunit : IsUnit (lift G) := Prod.isUnit_iff.mpr ⟨hg, isUnit_one⟩
    exact ((Matrix.isUnit_iff_isUnit_det (M (lift G))).mp (hunit.map M)).ne_zero
  have intertwine (G : Module.End ℝ V) (n : ℕ) (h : X * G = G * X ^ n) :
      M (lift X) * M (lift G) = M (lift G) * M (lift X) ^ n := by
    have hp : lift X * lift G = lift G * (lift X) ^ n := by
      apply Prod.ext
      · exact h
      · change (1 : Module.End ℝ ℝ) * 1 = 1 * 1 ^ n
        simp
    simpa only [map_mul, map_pow] using congrArg M hp
  have hu := AstraC2.translation_unipotent (det_ne X hx) (det_ne F hf) (det_ne A ha)
    (intertwine F 2 h2) (intertwine A 3 h3)
  have hpad : pad ((lift X - 1) ^ 3) = 0 := by
    apply coord.injective
    change M ((lift X - 1) ^ 3) = M 0
    simpa only [map_pow, map_sub, map_one, map_zero] using hu
  ext v
  exact congrArg Prod.fst (LinearMap.congr_fun hpad (v, (0 : ℝ)))

/-- A real eigenvector of the cube of a cubic unipotent is fixed by the original map. -/
theorem eq_one_and_apply_of_cube_scalar {X : Module.End ℝ V} (hu : (X - 1) ^ 3 = 0)
    {v : V} (hv : v ≠ 0) {μ : ℝ} (h : (X ^ 3) v = μ ^ 3 • v) :
    μ = 1 ∧ X v = μ • v := by
  let N := X - 1
  let D := X ^ 3 - 1
  have hn : N ^ 3 = 0 := hu
  have hx : X = N + 1 := by simp [N]
  have hfactor : D = N * ((3 : ℕ) • (1 + N)) := by
    change X ^ 3 - 1 = _
    rw [hx, show (N + 1) ^ 3 - 1 = N ^ 3 + N * ((3 : ℕ) • (1 + N)) by noncomm_ring,
      hn, zero_add]
  have hcomm : Commute N ((3 : ℕ) • (1 + N)) := by
    change N * ((3 : ℕ) • (1 + N)) = ((3 : ℕ) • (1 + N)) * N
    noncomm_ring
  have hd3 : D ^ 3 = 0 := by rw [hfactor, hcomm.mul_pow, hn, zero_mul]
  have hdv : D v = (μ ^ 3 - 1) • v := by
    change (X ^ 3 - (1 : Module.End ℝ V)) v = _
    rw [LinearMap.sub_apply, h, Module.End.one_apply, sub_smul, one_smul]
  have hc : (μ ^ 3 - 1) ^ 3 • v = 0 := by
    simpa only [pow_succ, pow_zero, one_mul, mul_assoc, Module.End.mul_apply, hdv,
      LinearMap.map_smul, smul_smul, LinearMap.zero_apply] using LinearMap.congr_fun hd3 v
  have hc0 : μ ^ 3 - 1 = 0 := by
    by_contra hne
    exact pow_ne_zero 3 hne ((smul_eq_zero.mp hc).resolve_right hv)
  have hμ : μ = 1 := (show Odd (3 : ℕ) by decide).pow_inj.mp (by
    simpa only [one_pow] using sub_eq_zero.mp hc0)
  have hfix : D v = 0 := by rw [hdv, hc0, zero_smul]
  have hinverse : D - N * D = (3 : ℕ) • N := by
    rw [hfactor, show N * ((3 : ℕ) • (1 + N)) - N * (N * ((3 : ℕ) • (1 + N))) =
      (3 : ℕ) • N - (3 : ℕ) • N ^ 3 by noncomm_ring, hn, smul_zero, sub_zero]
  have hnv : (3 : ℝ) • N v = 0 := by
    rw [show (3 : ℕ) • N = (3 : ℝ) • N by norm_cast] at hinverse
    have he := LinearMap.congr_fun hinverse v
    simpa only [LinearMap.sub_apply, Module.End.mul_apply, hfix, map_zero, sub_zero,
      LinearMap.smul_apply] using he.symm
  have hz : N v = 0 := (smul_eq_zero.mp hnv).resolve_left (by norm_num)
  refine ⟨hμ, ?_⟩
  rw [hμ, one_smul]
  exact sub_eq_zero.mp hz

end
end LogicUnity.Lanes.AstraC4
