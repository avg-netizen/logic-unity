import LogicUnity.Lanes.AstraC3.Residual
import Mathlib.LinearAlgebra.Eigenspace.Zero

namespace LogicUnity.Lanes.AstraC3
open LogicUnity.TrackC LogicUnity.Lanes.AstraC2 Matrix
noncomputable section

/-- A corank-one matrix with rank-stable square has a simple zero root.
The geometric nullity of any isospectral matrix is therefore at most one. -/
theorem rank_ge_three_of_square {F G : Block} (rf : F.rank = 3) (r2 : 3 ≤ (F^2).rank)
    (iso : G.charpoly = F.charpoly) : 3 ≤ G.rank := by
  let f := F.toLin'
  let g := G.toLin'
  have sum (M : Block) : M.rank + Module.finrank ℝ M.toLin'.ker = 4 := by
    rw [Matrix.toLin'_apply']
    have h := M.mulVecLin.finrank_range_add_finrank_ker
    change M.rank + Module.finrank ℝ M.mulVecLin.ker = Module.finrank ℝ (Fin 4 → ℝ) at h
    rw [Module.finrank_fin_fun] at h
    exact h
  have k := sum F
  have k2 := sum (F^2)
  change F.rank + Module.finrank ℝ f.ker = 4 at k
  rw [Matrix.toLin'_pow] at k2
  change (F^2).rank + Module.finrank ℝ (f^2).ker = 4 at k2
  have eq : f.ker = (f^2).ker := Submodule.eq_of_le_of_finrank_le (by
    intro v hv
    change f (f v)=0
    rw [show f v=0 from hv,map_zero]) (by omega)
  have c : (f^1).ker = (f^(Nat.succ 1)).ker := by simpa using eq
  have k4 := Module.End.ker_pow_constant c 3
  change (f^1).ker = (f^4).ker at k4
  rw [pow_one] at k4
  have hmax := LinearMap.finrank_maxGenEigenspace_eq f 0
  rw [Module.End.maxGenEigenspace_eq_genEigenspace_finrank,Module.finrank_fin_fun,
      Module.End.genEigenspace_zero_nat,← k4] at hmax
  have hg := LinearMap.finrank_eigenspace_le g 0
  rw [Module.End.eigenspace_zero] at hg
  have same : g.charpoly = f.charpoly := by simp only [g,f,Matrix.charpoly_toLin',iso]
  rw [same,← hmax] at hg
  have kg := sum G
  change G.rank + Module.finrank ℝ g.ker = 4 at kg
  omega

end
end LogicUnity.Lanes.AstraC3

#print axioms LogicUnity.Lanes.AstraC3.rank_ge_three_of_square
