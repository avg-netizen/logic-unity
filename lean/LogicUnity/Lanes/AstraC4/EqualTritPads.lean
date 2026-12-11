import LogicUnity.Lanes.AstraC4.TwoPlusTwoComponents

/-! An invertible binary factor cancels the radix equation and turns a
commuting two-sided middle pad into an equal neighboring trit pad. -/
namespace LogicUnity.Lanes.AstraC4

open Matrix DifferenceSpace

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

theorem zero_one_pad_eq_of_unit_t {F T A B : Module.End K V}
    (fb : Commute F B) (p : B*(T-F) = 0)
    (radix : F*B=A*T) (ut : IsUnit T) : A=B := by
  have bp := p
  rw [mul_sub,sub_eq_zero] at bp
  exact ut.mul_right_cancel (radix.symm.trans (fb.eq.trans bp.symm))

theorem one_two_pad_eq_of_unit_f {F T B C : Module.End K V}
    (fb : Commute F B) (p : (T-F)*B = 0)
    (radix : T*B=C*F) (uf : IsUnit F) : C=B := by
  have bp := p
  rw [sub_mul,sub_eq_zero] at bp
  exact uf.mul_right_cancel (radix.symm.trans (bp.trans fb.eq))

/-- In dimension two, any two two-sided pads of a nonzero difference
operator commute. If one is nonzero, every other pad is its scalar multiple. -/
theorem two_sided_pads_commute_of_dim_two [FiniteDimensional K V]
    {E X Y : Module.End K V} (dim : Module.finrank K V = 2) (ne : E ≠ 0)
    (px : E*X = 0) (xp : X*E = 0) (py : E*Y = 0) (yp : Y*E = 0) :
    Commute X Y := by
  by_cases hy : Y = 0
  · simp [hy,Commute]
  have rangE : 1 ≤ Module.finrank K E.range := Submodule.one_le_finrank_iff.mpr
    (fun h => ne (LinearMap.range_eq_bot.mp h))
  have rangY : 1 ≤ Module.finrank K Y.range := Submodule.one_le_finrank_iff.mpr
    (fun h => hy (LinearMap.range_eq_bot.mp h))
  have kerE : Module.finrank K E.ker ≤ 1 := by
    have eq := E.finrank_range_add_finrank_ker
    omega
  have kerY : Module.finrank K Y.ker ≤ 1 := by
    have eq := Y.finrank_range_add_finrank_ker
    omega
  have EY : E.range ≤ Y.ker := by
    intro z hz
    obtain ⟨u,rfl⟩ := LinearMap.mem_range.mp hz
    exact LinearMap.mem_ker.mpr (LinearMap.congr_fun yp u)
  have EX : E.range ≤ X.ker := by
    intro z hz
    obtain ⟨u,rfl⟩ := LinearMap.mem_range.mp hz
    exact LinearMap.mem_ker.mpr (LinearMap.congr_fun xp u)
  have incl : Y.ker ≤ X.ker :=
    (Submodule.eq_of_le_of_finrank_le EY (kerY.trans rangE)).symm.le.trans EX
  obtain ⟨y,hy'⟩ : ∃ y, Y y ≠ 0 := by
    by_contra! h
    exact hy (LinearMap.ext (fun y => h y))
  have sy : Y y ∈ K ∙ Y y := Submodule.subset_span (by simp)
  have ey (z : V) : E (Y z) = 0 := LinearMap.congr_fun py z
  have ex (z : V) : E (X z) = 0 := LinearMap.congr_fun px z
  have span : K ∙ Y y = E.ker := by
    apply Submodule.eq_of_le_of_finrank_le
      ((Submodule.span_singleton_le_iff_mem (Y y) E.ker).mpr (LinearMap.mem_ker.mpr (ey y)))
    apply kerE.trans
    exact Submodule.one_le_finrank_iff.mpr (fun hz => hy' (by simpa [hz] using sy))
  obtain ⟨c,ce⟩ := Submodule.mem_span_singleton.mp
    (show X y ∈ K ∙ Y y by rw [span]; exact LinearMap.mem_ker.mpr (ex y))
  have rel : X = c • Y := by
    ext z
    obtain ⟨a,ae⟩ := Submodule.mem_span_singleton.mp
      (show Y z ∈ K ∙ Y y by rw [span]; exact LinearMap.mem_ker.mpr (ey z))
    have hz : z-a • y ∈ Y.ker := by
      apply LinearMap.mem_ker.mpr
      rw [map_sub,map_smul,ae,sub_self]
    have h := LinearMap.mem_ker.mp (incl hz)
    rw [map_sub,map_smul,sub_eq_zero] at h
    rw [LinearMap.smul_apply,h,← ce,← ae,smul_smul,smul_smul,mul_comm a c]
  rw [rel]
  change (c • Y) * Y = Y * (c • Y)
  ext z
  simp [Module.End.mul_apply,LinearMap.smul_apply]

end LogicUnity.Lanes.AstraC4

#print axioms LogicUnity.Lanes.AstraC4.zero_one_pad_eq_of_unit_t
#print axioms LogicUnity.Lanes.AstraC4.one_two_pad_eq_of_unit_f

#print axioms LogicUnity.Lanes.AstraC4.two_sided_pads_commute_of_dim_two
