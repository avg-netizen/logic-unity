import LogicUnity.Lanes.AstraC4.TernaryImage
import LogicUnity.Lanes.AstraC4.TernarySubspace
import LogicUnity.Lanes.AstraC4.TernaryCycle
import LogicUnity.Lanes.AstraC4.TernarySpectrum

/-! The ternary kernel on the real three-dimensional binary image. -/

namespace LogicUnity.Lanes.AstraC4
open Module
noncomputable section

variable {V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]

private theorem disjoint_of_line_not_le (W L : Submodule ℝ V) (hL : finrank ℝ L = 1)
    (h : ¬ L ≤ W) : Disjoint W L := by
  rw [disjoint_iff]
  by_contra hne
  have hi := Submodule.one_le_finrank_iff.mpr hne
  have he : W ⊓ L = L := Submodule.eq_of_le_of_finrank_le inf_le_right (hL ▸ hi)
  exact h (he ▸ inf_le_left)

private theorem no_distinct_ternary_cycle {F T A B C : Module.End ℝ V}
    (hV : finrank ℝ V = 3) (rel : LinearRadix F T A B C)
    (f t X : V ≃ₗ[ℝ] V) (hf : f.toLinearMap = F) (ht : t.toLinearMap = T)
    (hft : ∀ v, F (X v) = T v)
    (hW : finrank ℝ A.range = 2) (hrB : B.range = A.range) (hrC : C.range = A.range)
    (hFW : A.range.map f.toLinearMap = A.range)
    (hTW : A.range.map t.toLinearMap = A.range)
    (hXW : A.range.map X.toLinearMap = A.range)
    (h01 : A.ker.map X.toLinearMap = C.ker) (h12 : C.ker.map X.toLinearMap = B.ker)
    (h20 : B.ker.map X.toLinearMap = A.ker) (hne : A.ker ≠ C.ker) : False := by
  let W := A.range
  have dimL : finrank ℝ A.ker = 1 := by
    have hh := A.finrank_range_add_finrank_ker
    omega
  have dimQ : finrank ℝ (V ⧸ W) = 1 := by
    have hn := W.finrank_quotient_add_finrank
    change finrank ℝ W = 2 at hW
    omega
  have hAw : W.map A ≤ W := LinearMap.map_le_range
  have hBw : W.map B ≤ W := LinearMap.map_le_range.trans hrB.le
  have hCw : W.map C ≤ W := LinearMap.map_le_range.trans hrC.le
  have hFW' : W.map F = W := hf ▸ hFW
  have hTW' : W.map T = W := ht ▸ hTW
  let fW := ternaryRestrict W F hFW'.le
  let tW := ternaryRestrict W T hTW'.le
  let aW := ternaryRestrict W A hAw
  let XW := ternaryRestrictEquiv W X hXW
  have relW := rel.restrict W hFW'.le hTW'.le hAw hBw hCw
  have bf : Function.Bijective fW := by
    subst F
    exact (ternaryRestrictEquiv W f hFW').bijective
  have bt : Function.Bijective tW := by
    subst T
    exact (ternaryRestrictEquiv W t hTW').bijective
  have hxW : fW * XW.toLinearMap = tW := by
    apply LinearMap.ext
    intro v
    apply Subtype.ext
    exact hft v
  by_cases hLA : A.ker ≤ W
  · have hLC : C.ker ≤ W := by
      rw [← h01]
      exact (Submodule.map_mono hLA).trans hXW.le
    have hLB : B.ker ≤ W := by
      rw [← h12]
      exact (Submodule.map_mono hLC).trans hXW.le
    let Y := aW.range
    have dimY : finrank ℝ Y = 1 := by
      have hk := (W.equivSubtypeMap aW.ker).finrank_eq
      rw [ternaryRestrict_ker, inf_eq_right.mpr hLA, dimL] at hk
      have hn := aW.finrank_range_add_finrank_ker
      change finrank ℝ W = 2 at hW
      change finrank ℝ Y + finrank ℝ aW.ker = finrank ℝ W at hn
      omega
    have dimWQ : finrank ℝ (W ⧸ Y) = 1 := by
      have hn := Y.finrank_quotient_add_finrank
      change finrank ℝ W = 2 at hW
      omega
    obtain ⟨_,_,hFY,hTY⟩ := relW.common_image bf bt
    have hXY : Y.map XW.toLinearMap = Y := by
      apply Submodule.map_injective_of_injective bf.1
      rw [← Submodule.map_comp]
      change Y.map (fW * XW.toLinearMap) = Y.map fW
      rw [hxW,hTY,hFY]
    let L₀ := A.ker.comap W.subtype
    let L₁ := C.ker.comap W.subtype
    let L₂ := B.ker.comap W.subtype
    have ldim : finrank ℝ L₀ = 1 := (ternary_comap_dim W hLA).trans dimL
    have l01 : L₀.map XW.toLinearMap = L₁ := ternary_map_comap W X hXW hLA h01
    have l12 : L₁.map XW.toLinearMap = L₂ := ternary_map_comap W X hXW hLC h12
    have l20 : L₂.map XW.toLinearMap = L₀ := ternary_map_comap W X hXW hLB h20
    have lne : L₀ ≠ L₁ := by
      intro h
      apply hne
      have eq := congrArg (fun L : Submodule ℝ W => L.map W.subtype) h
      simpa only [L₀,L₁,Submodule.map_comap_subtype,inf_eq_right.mpr hLA,inf_eq_right.mpr hLC] using eq
    have lout : ¬ L₀ ≤ Y := by
      intro h
      have eq := Submodule.eq_of_le_of_finrank_le h (by rw [ldim,dimY])
      apply lne
      rw [eq,← l01,eq,hXY]
    apply ternary_cycle_contradiction_of_scalar XW Y L₀ L₁ L₂
      dimWQ hXY.le ldim l01 l12 l20 lne lout
    obtain ⟨a,ha,_⟩ := LinearMap.existsUnique_eq_smul_id_of_finrank_eq_one dimY
      (ternaryRestrict Y XW.toLinearMap hXY.le)
    refine ⟨a,fun v hv => ?_⟩
    have he := LinearMap.congr_fun ha ⟨v,hv⟩
    exact congrArg Subtype.val he
  · have aunit := ternaryRestrict_isUnit_of_disjoint W hAw (disjoint_of_line_not_le W A.ker dimL hLA)
    obtain ⟨h2,h3⟩ := relW.translation_eq ((Module.End.isUnit_iff _).mpr bf)
      ((Module.End.isUnit_iff _).mpr bt) aunit hxW
    have un := translation_unipotent_dim_two hW ((Module.End.isUnit_iff _).mpr XW.bijective)
      ((Module.End.isUnit_iff _).mpr bf) aunit h2 h3
    apply ternary_cycle_contradiction X W A.ker C.ker B.ker dimQ hXW.le dimL h01 h12 h20 hne hLA
    intro d hd hdne μ cube
    let w : W := ⟨d,hd⟩
    have wne : w ≠ 0 := fun eq => hdne (congrArg Subtype.val eq)
    have cw : (XW.toLinearMap^3) w = μ^3 • w := by
      apply Subtype.ext
      change X (X (X d)) = μ^3 • d
      exact cube
    exact congrArg Subtype.val (eq_one_and_apply_of_cube_scalar un wne cw).2

/-- On the three-dimensional binary image, all ternary digits have a common
kernel line and image plane. Both subspaces are preserved by both binary digits. -/
theorem ternary_kernel_geometry {F T A B C : Module.End ℝ V} (hV : finrank ℝ V = 3)
    (rel : LinearRadix F T A B C) (bf : Function.Bijective F) (bt : Function.Bijective T)
    (hA : finrank ℝ A.range = 2) :
    finrank ℝ A.ker = 1 ∧ B.ker = A.ker ∧ C.ker = A.ker ∧ A.ker.map F = A.ker ∧
      A.ker.map T = A.ker ∧ B.range = A.range ∧ C.range = A.range ∧
      A.range.map F = A.range ∧ A.range.map T = A.range := by
  obtain ⟨hrB,hrC,hFW,hTW⟩ := rel.common_image bf bt
  obtain ⟨fa,fb,fc,tc,ta,tb⟩ := rel.kernel_permutations bf bt
  let f := LinearEquiv.ofBijective F bf
  let t := LinearEquiv.ofBijective T bt
  let X := t.trans f.symm
  have hw : A.range.map X.toLinearMap = A.range := by
    change A.range.map (f.symm.toLinearMap.comp T) = A.range
    rw [Submodule.map_comp,hTW,ternary_map_symm_eq f hFW]
  have h01 : A.ker.map X.toLinearMap = C.ker := by
    change A.ker.map (f.symm.toLinearMap.comp T) = C.ker
    rw [Submodule.map_comp,ta,ternary_map_symm_eq f fc]
  have h12 : C.ker.map X.toLinearMap = B.ker := by
    change C.ker.map (f.symm.toLinearMap.comp T) = B.ker
    rw [Submodule.map_comp,tc,ternary_map_symm_eq f fb]
  have h20 : B.ker.map X.toLinearMap = A.ker := by
    change B.ker.map (f.symm.toLinearMap.comp T) = A.ker
    rw [Submodule.map_comp,tb,ternary_map_symm_eq f fa]
  have eqC : A.ker = C.ker := by
    by_contra ne
    exact no_distinct_ternary_cycle hV rel f t X rfl rfl (fun v => by
      change f (f.symm (T v)) = T v
      exact f.apply_symm_apply _) hA hrB hrC hFW hTW hw h01 h12 h20 ne
  have eqB : B.ker = A.ker := by rw [← h12, ← eqC, h01, eqC]
  have dimL : finrank ℝ A.ker = 1 := by
    have := A.finrank_range_add_finrank_ker
    omega
  exact ⟨dimL,eqB,eqC.symm,fa,ta.trans eqB,hrB,hrC,hFW,hTW⟩

end
end LogicUnity.Lanes.AstraC4
