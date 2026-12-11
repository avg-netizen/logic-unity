import LogicUnity.Lanes.AstraC4.TernaryImage
import LogicUnity.Lanes.AstraC4.TernaryCycle

namespace LogicUnity.Lanes.AstraC4

open Module

variable {V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]

/-- On a real plane with invertible binary digits, rank-one ternary digits
have a common kernel line and a common image line. Both binary digits preserve
each of these lines. -/
theorem rank_one_ternary_plane_geometry {F T A B C : Module.End ℝ V}
    (hV : finrank ℝ V = 2) (rel : LinearRadix F T A B C)
    (bf : Function.Bijective F) (bt : Function.Bijective T)
    (hA : finrank ℝ A.range = 1) :
    finrank ℝ A.ker = 1 ∧ B.ker = A.ker ∧ C.ker = A.ker ∧ A.ker.map F = A.ker ∧
      A.ker.map T = A.ker ∧ B.range = A.range ∧ C.range = A.range ∧
      A.range.map F = A.range ∧ A.range.map T = A.range := by
  obtain ⟨hrB, hrC, hFW, hTW⟩ := rel.common_image bf bt
  obtain ⟨fa, fb, fc, tc, ta, tb⟩ := rel.kernel_permutations bf bt
  have dimL : finrank ℝ A.ker = 1 := by
    have := A.finrank_range_add_finrank_ker
    omega
  have dimQ : finrank ℝ (V ⧸ A.range) = 1 := by
    have := A.range.finrank_quotient_add_finrank
    omega
  let f := LinearEquiv.ofBijective F bf
  let t := LinearEquiv.ofBijective T bt
  let X := t.trans f.symm
  have hw : A.range.map X.toLinearMap = A.range := by
    change A.range.map (f.symm.toLinearMap.comp T) = A.range
    rw [Submodule.map_comp, hTW, ternary_map_symm_eq f hFW]
  have h01 : A.ker.map X.toLinearMap = C.ker := by
    change A.ker.map (f.symm.toLinearMap.comp T) = C.ker
    rw [Submodule.map_comp, ta, ternary_map_symm_eq f fc]
  have h12 : C.ker.map X.toLinearMap = B.ker := by
    change C.ker.map (f.symm.toLinearMap.comp T) = B.ker
    rw [Submodule.map_comp, tc, ternary_map_symm_eq f fb]
  have h20 : B.ker.map X.toLinearMap = A.ker := by
    change B.ker.map (f.symm.toLinearMap.comp T) = A.ker
    rw [Submodule.map_comp, tb, ternary_map_symm_eq f fa]
  have eqC : A.ker = C.ker := by
    by_cases hLA : A.ker ≤ A.range
    · have eq : A.ker = A.range := Submodule.eq_of_le_of_finrank_le hLA (by rw [dimL, hA])
      rw [← h01, eq, hw]
    · by_contra ne
      apply ternary_cycle_contradiction_of_scalar X A.range A.ker C.ker B.ker
        dimQ hw.le dimL h01 h12 h20 ne hLA
      obtain ⟨a, ha, _⟩ := LinearMap.existsUnique_eq_smul_id_of_finrank_eq_one hA
        (ternaryRestrict A.range X.toLinearMap hw.le)
      exact ⟨a, fun v hv => congrArg Subtype.val (LinearMap.congr_fun ha ⟨v, hv⟩)⟩
  have eqB : B.ker = A.ker := by rw [← h12, ← eqC, h01, eqC]
  exact ⟨dimL, eqB, eqC.symm, fa, ta.trans eqB, hrB, hrC, hFW, hTW⟩

end LogicUnity.Lanes.AstraC4
