import LogicUnity.Lanes.AstraC4.CommonBinaryImage
import LogicUnity.Lanes.AstraC4.TernaryImage

namespace LogicUnity.Lanes.AstraC4

open LogicUnity.TrackC LogicUnity.Lanes.AstraC2 LogicUnity.Lanes.AstraC3 Matrix Module

noncomputable section

local notation "Block" => Matrix (Fin 4) (Fin 4) ℝ
local notation "V" => Fin 4 → ℝ

/-- The endomorphism on the subspace agrees with the original leading matrix. -/
def RestrictsTo {U : Submodule ℝ V} (M : Block) (X : Module.End ℝ U) : Prop :=
  ∀ x : U, (X x : V) = M.mulVecLin x

namespace RestrictsTo

variable {U : Submodule ℝ V} {M : Block} {X : Module.End ℝ U}

theorem map_subspace (h : RestrictsTo M X) (P : Submodule ℝ U) :
    (P.map X).map U.subtype = (P.map U.subtype).map M.mulVecLin := by
  have e : U.subtype.comp X = M.mulVecLin.comp U.subtype := LinearMap.ext h
  rw [← Submodule.map_comp, e, Submodule.map_comp]

theorem map_range (h : RestrictsTo M X) : X.range.map U.subtype = U.map M.mulVecLin := by
  simpa only [Submodule.map_top, Submodule.range_subtype] using h.map_subspace ⊤

theorem map_ker (h : RestrictsTo M X) : X.ker.map U.subtype = U ⊓ M.mulVecLin.ker := by
  have e : X.ker = M.mulVecLin.ker.comap U.subtype := by
    ext x
    change X x = 0 ↔ M.mulVecLin x = 0
    rw [← h]
    exact ⟨fun hx => congrArg Subtype.val hx, fun hx => Subtype.ext hx⟩
  rw [e, Submodule.map_comap_subtype]

private theorem bijective (h : RestrictsTo M X) (onto : U.map M.mulVecLin = U) :
    Function.Bijective X := by
  have surj : Function.Surjective X := by
    intro y
    have hy : (y : V) ∈ U.map M.mulVecLin := by rw [onto]; exact y.property
    obtain ⟨x,hx,he⟩ := Submodule.mem_map.mp hy
    exact ⟨⟨x,hx⟩, Subtype.ext ((h ⟨x,hx⟩).trans he)⟩
  exact ⟨LinearMap.injective_iff_surjective.mpr surj, surj⟩

private theorem mul_eq {N P Q : Block} {Y Z W : Module.End ℝ U}
    (hX : RestrictsTo M X) (hY : RestrictsTo N Y)
    (hZ : RestrictsTo P Z) (hW : RestrictsTo Q W) (e : M * N = P * Q) :
    X * Y = Z * W := by
  apply LinearMap.ext
  intro x
  apply Subtype.ext
  change ((X (Y x)) : V) = ((Z (W x)) : V)
  rw [hX,hZ,hY,hW]
  change M *ᵥ N *ᵥ (x : V) = P *ᵥ Q *ᵥ (x : V)
  rw [mulVec_mulVec, e, ← mulVec_mulVec]

end RestrictsTo

/-- The two binary and three ternary leading matrices induce an exact radix
system on the common three-dimensional binary image. Both binary digits are
bijective there, and the ternary zero digit has rank two. -/
theorem strict_exact_restricted_radix (I : MatrixInterp 4)
    (h00 : ∀ s, 1 ≤ I.mat s 0 0) (hw : I.WeaklyOrients)
    {r} (hs : I.StrictlyOrients r) (rel : ExactLeading I) :
    let G := leading I
    let U := (G .f).mulVecLin.range
    ∃ F T A B C : Module.End ℝ U,
      finrank ℝ U = 3 ∧ LinearRadix F T A B C ∧ Function.Bijective F ∧
      Function.Bijective T ∧ finrank ℝ A.range = 2 ∧
      RestrictsTo (G .f) F ∧ RestrictsTo (G .t) T ∧ RestrictsTo (G .d0) A ∧
      RestrictsTo (G .d1) B ∧ RestrictsTo (G .d2) C := by
  let G := leading I
  let U := (G .f).mulVecLin.range
  obtain ⟨dimU,imT,ontoF,ontoT,invA,invB,invC,rankFB,-,-⟩ :=
    strict_exact_common_binary_image I h00 hw hs rel
  let R (M : Block) (h : U.map M.mulVecLin ≤ U) : Module.End ℝ U :=
    ternaryRestrict U M.mulVecLin h
  have compat (M : Block) (h : U.map M.mulVecLin ≤ U) : RestrictsTo M (R M h) := fun _ => rfl
  have hF := compat (G .f) ontoF.le
  have hT := compat (G .t) ontoT.le
  have hA := compat (G .d0) invA
  have hB := compat (G .d1) invB
  have hC := compat (G .d2) invC
  refine ⟨_,_,_,_,_,dimU,?_,hF.bijective ontoF,hT.bijective ontoT,?_,hF,hT,hA,hB,hC⟩
  · exact ⟨hF.mul_eq hA hA hF rel.f0, hF.mul_eq hB hA hT rel.f1,
      hF.mul_eq hC hB hF rel.f2, hT.mul_eq hA hB hT rel.t0,
      hT.mul_eq hB hC hF rel.t1, hT.mul_eq hC hC hT rel.t2⟩
  · have rankA := (U.equivSubtypeMap (R (G .d0) invA).range).finrank_eq
    rw [ternaryRestrict_range U (G .d0).mulVecLin invA] at rankA
    have prod : (G .d0 * G .t).mulVecLin.range = U.map (G .d0).mulVecLin := by
      rw [Matrix.mulVecLin_mul, LinearMap.range_comp, imT]
    rw [← prod] at rankA
    exact rankA.trans ((congrArg Matrix.rank rel.f1.symm).trans rankFB)

end
end LogicUnity.Lanes.AstraC4
