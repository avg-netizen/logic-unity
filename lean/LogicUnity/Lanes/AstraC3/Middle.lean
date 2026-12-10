import LogicUnity.Lanes.AstraC3.Quotient

namespace LogicUnity.Lanes.AstraC3
open LogicUnity.TrackC LogicUnity.Lanes.AstraC2 Matrix
noncomputable section

private theorem same_right_image (L : Block) {M N : Block} (h : blockImage M = blockImage N) :
    blockImage (L*M) = blockImage (L*N) := by
  change LinearMap.range (L*M).mulVecLin = LinearMap.range (L*N).mulVecLin
  rw [Matrix.mulVecLin_mul,Matrix.mulVecLin_mul,LinearMap.range_comp,LinearMap.range_comp]
  exact congrArg (Submodule.map L.mulVecLin) h

private theorem middle_kernel {F T A B C : Block} (eq : RadixRelations F T A B C)
    (hb : B.det ≠ 0) (hFA : F.rank = A.rank) (hTC : T.rank = C.rank) :
    invOn F (blockImage F) ∧ ∀ v, F *ᵥ v = 0 → T *ᵥ v = 0 := by
  have unit := isUnit_iff_ne_zero.mpr hb
  have af : blockImage F = blockImage A := eq_img (by
    rw [← product_image_of_rank (Matrix.rank_mul_eq_left_of_isUnit_det B F unit),eq.f1]
    rintro _ ⟨v,rfl⟩;exact ⟨T *ᵥ v,mulVec_mulVec v A T⟩) hFA.ge
  have tc : blockImage T = blockImage C := eq_img (by
    rw [← product_image_of_rank (Matrix.rank_mul_eq_left_of_isUnit_det B T unit),eq.t1]
    rintro _ ⟨v,rfl⟩;exact ⟨F *ᵥ v,mulVec_mulVec v C F⟩) hTC.ge
  have ft : (F*T).rank = F.rank := calc
    (F*T).rank = (F*C).rank := congrArg (fun u : Submodule ℝ V4 => Module.finrank ℝ u) (same_right_image F tc)
    _ = (B*F).rank := congrArg Matrix.rank eq.f2
    _ = F.rank := Matrix.rank_mul_eq_right_of_isUnit_det B F unit
  have id : (F*T)*B = B*(F*F) := by rw [Matrix.mul_assoc,eq.t1,← Matrix.mul_assoc,eq.f2,Matrix.mul_assoc]
  have ff : (F*F).rank = F.rank := calc
    (F*F).rank = (B*(F*F)).rank := (Matrix.rank_mul_eq_right_of_isUnit_det B _ unit).symm
    _ = ((F*T)*B).rank := congrArg Matrix.rank id.symm
    _ = F.rank := (Matrix.rank_mul_eq_left_of_isUnit_det B _ unit).trans ft
  have inv := inv_of_onto (M:=F) (U:=blockImage F) (fun v _ => ⟨v,rfl⟩) (onto_image_of_rank ff)
  refine ⟨inv,?_⟩
  intro v hz
  have az : A *ᵥ v = 0 := inv.2 _ (af.ge ⟨v,rfl⟩) (by rw [mulVec_mulVec,eq.f0,← mulVec_mulVec,hz,Matrix.mulVec_zero])
  apply Matrix.eq_zero_of_mulVec_eq_zero hb
  rw [mulVec_mulVec,← eq.t0,← mulVec_mulVec,az,Matrix.mulVec_zero]

/-- A regular ternary middle digit is sufficient whenever binary zero and ternary
zero have equal ranks, and binary one and ternary two have equal ranks. -/
theorem middle_four {F T A B C : Block} (eq : RadixRelations F T A B C) (hb : B.det ≠ 0)
    (hFA : F.rank = A.rank) (hTC : T.rank = C.rank) (tr : F.trace ≠ 0) :
    let D := fun k : ℕ => F^k * (T-F)
    ∀ a b c d, D a * D b * D c * D d = 0 := by
  let K := LinearMap.ker F.mulVecLin
  obtain ⟨inv,ft⟩ := middle_kernel eq hb hFA hTC
  have f0 (v : V4) (hv : v ∈ K) : F *ᵥ v = 0 := hv
  have bK : acts B K := by
    intro v hv
    change F *ᵥ B *ᵥ v = 0
    rw [mulVec_mulVec,eq.f1,← mulVec_mulVec,ft v hv,Matrix.mulVec_zero]
  have binj := Matrix.mulVec_injective_iff_isUnit.mpr ((Matrix.isUnit_iff_isUnit_det B).mpr (isUnit_iff_ne_zero.mpr hb))
  apply quotient_four eq K f0 (fun v hv => ft v hv) _ bK _ _ _ tr
  · intro v hv
    change F *ᵥ A *ᵥ v = 0
    rw [mulVec_mulVec,eq.f0,← mulVec_mulVec,f0 _ hv,Matrix.mulVec_zero]
  · intro v hv
    change F *ᵥ C *ᵥ v = 0
    rw [mulVec_mulVec,eq.f2,← mulVec_mulVec,f0 _ hv,Matrix.mulVec_zero]
  · intro v hv
    exact inv.2 _ ⟨v,rfl⟩ hv
  · intro v hv
    obtain ⟨w,hw,e⟩ := onto_of_acts binj bK _ hv
    exact (binj e) ▸ hw

theorem no_strict_of_middle_matching (I : MatrixInterp 4) (hw : I.WeaklyOrients)
    (h00 : ∀ s, 1 ≤ I.mat s 0 0) (hb : (leading I .d1).det ≠ 0)
    (hFA : (componentDigit I .f).rank = (componentDigit I .d0).rank)
    (hTC : (componentDigit I .t).rank = (componentDigit I .d2).rank) :
    ∀ r, ¬ I.StrictlyOrients r := by
  have q := middle_four (radix_components I hw) ((component_det I (a:=.d1) trivial).trans_ne hb)
    hFA hTC (compressed_f_trace_pos I h00).ne'
  apply Moments4.no_strict_of_bitDegree4 I hw h00
  intro m hm
  simp [MatrixInterp.coef, five_differences_of_four I (lift_four_differences I q) m hm]

end
end LogicUnity.Lanes.AstraC3

#print axioms LogicUnity.Lanes.AstraC3.middle_four
#print axioms LogicUnity.Lanes.AstraC3.no_strict_of_middle_matching
