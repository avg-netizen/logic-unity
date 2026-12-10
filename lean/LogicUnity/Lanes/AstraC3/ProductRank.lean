import LogicUnity.Lanes.AstraC3.RankRanges

namespace LogicUnity.Lanes.AstraC3
open LogicUnity.TrackC LogicUnity.Lanes.AstraC2 Matrix
noncomputable section

/-- Two four-dimensional maps of corank one have product rank at least two. -/
theorem product_rank_two {M N : Block} (m : M.rank = 3) (n : N.rank = 3) : 2 ≤ (M*N).rank := by
  let U := blockImage N
  let f := M.mulVecLin.comp U.subtype
  have imageEq : f.range = blockImage (M*N) := by
    simp only [f,blockImage,Matrix.mulVecLin_mul,LinearMap.range_comp,Submodule.range_subtype,U]
  let inc : f.ker →ₗ[ℝ] M.mulVecLin.ker :=
    { toFun := fun v => ⟨v.val.val,v.property⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have inj : Function.Injective inc := by
    intro x y e
    have h : x.val.val = y.val.val := congrArg (fun z : M.mulVecLin.ker => z.val) e
    exact Subtype.ext (Subtype.ext h)
  have le := LinearMap.finrank_le_finrank_of_injective (f:=inc) inj
  have total := M.mulVecLin.finrank_range_add_finrank_ker
  change M.rank + Module.finrank ℝ M.mulVecLin.ker = Module.finrank ℝ (Fin 4 → ℝ) at total
  rw [Module.finrank_fin_fun] at total
  have part := f.finrank_range_add_finrank_ker
  rw [imageEq] at part
  change (M*N).rank + Module.finrank ℝ f.ker = N.rank at part
  omega

end
end LogicUnity.Lanes.AstraC3

#print axioms LogicUnity.Lanes.AstraC3.product_rank_two
