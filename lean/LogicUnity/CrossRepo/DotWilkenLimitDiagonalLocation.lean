import LogicUnity.CrossRepo.DotWilkenThirdDiagonalLocation
import LogicUnity.CrossRepo.WilkenBridgeHigherPlaneWalls

/-! The first moving limit of the finite successor diagonals. -/
namespace LogicUnity.CrossRepo.DotWilkenLimitDiagonal
open Ordinal Order OriginalProblems.Patterns Wilken2021
open scoped Ordinal Classical
open DotAnswerCoreWall (O A admissible_epsilon)
open WilkenLocation DotWilkenThirdDiagonalBoundary DotWilkenThirdDiagonalLocation
open DotWilkenThirdDiagonalForward (plane_zero)
open RnKappaRecursion RnCarlsonRow2Recurrence DotWilkenHeight
open AnswerCoreFirstChainThreshold
open HeightThetaSvo hiding O
open RnTernaryVeblen
open FiniteArityVeblen (V Sec V_lt_svo base_fixes)
open WilkenBridgeFiniteArityVeblenMu (svo_isEps ternary_veblen_wilken_mu_limit_delta)
open WilkenBridgeBHODonorFanTower (muBase_le_muVal_of_lt_BHO)
open LogicUnity.Lanes.AstraA6 (smallVeblenOrdinal)
noncomputable section
set_option maxHeartbeats 6000000

def limitVertex : O := V (ω^·) [ω+ω,0] 0

theorem limitVertex_eps : IsEps limitVertex :=
  base_fixes (isNormal_opow one_lt_omega0) (by simp) (omega0_pos.trans_le le_self_add) [0] 0

theorem double_omega_below_epsilon {a : O} (E : IsEps a) : ω+ω<a := by
  have W := (isNormal_opow one_lt_omega0).strictMono (one_lt_of_eps E)
  rw [opow_one,E] at W
  exact (principal_of_eps E) W W

theorem limitVertex_svo : limitVertex<smallVeblenOrdinal := by
  apply V_lt_svo
  · simp only [List.mem_cons,List.not_mem_nil,or_false]
    rintro c (rfl|rfl)
    · exact double_omega_below_epsilon svo_isEps
    · exact (one_lt_of_eps svo_isEps).pos
  · exact (one_lt_of_eps svo_isEps).pos

theorem limitVertex_lt : limitVertex<nativeChainIndex 1 := by
  rw [HeightChainUpper.host,towerID_eq_thetaSup]
  exact limitVertex_svo.trans (svo_lt_bigTheta_std_two_three_zero.trans bigTheta_std_two_three_zero_lt_thetaSup)

theorem limitVertex_mu : muBase 1 limitVertex=limitVertex^(ω+ω) := by
  simpa only [limitVertex,opow_zero,mul_one] using
    ternary_veblen_wilken_mu_limit_delta (isSuccLimit_add _ isSuccLimit_omega0)
      (limitVertex_svo.trans svo_lt_oneInf) (double_omega_below_epsilon limitVertex_eps)
      (one_lt_of_eps limitVertex_eps).pos

theorem limitVertex_lower {R : Rows} (hR : presents (·≤2) false R) :
    limitVertex^(ω+ω)≤muVal R limitVertex :=
  limitVertex_mu.symm.trans_le (muBase_le_muVal_of_lt_BHO hR
    (limitVertex_lt.trans_eq HeightChainUpper.host) limitVertex_eps)

theorem finite_vertices_cofinal {b : O} (B : b<limitVertex) :
    ∃ n : ℕ,b<vertex (n+1) := by
  let f : O→O := fun δ=>Sec 1 (ω^·) δ 0
  have F : IsNormal f := RnSmallVeblenOrdinal.sec_diag_normal 1
    (isNormal_opow one_lt_omega0) (by simp)
  have E : limitVertex=f (ω+ω) := by
    simp [limitVertex,f,V,FiniteArityVeblen.sec_zero_len,veblenWith_zero]
  rw [E,F.apply_of_isSuccLimit (isSuccLimit_add ω isSuccLimit_omega0)] at B
  obtain ⟨u,U⟩ := Ordinal.lt_iSup_iff.1 B
  have Z (n : ℕ) : vertex n=f (ω+(n:O)) := by rw [vertex,plane_zero]; rfl
  rcases lt_or_ge u.1 ω with L|L
  · exact ⟨0,U.trans_le ((F.monotone (L.le.trans le_self_add)).trans_eq (Z 1).symm)⟩
  obtain ⟨s,S⟩ := exists_add_of_le L
  have W : s<ω := (add_lt_add_iff_left _).1 (S.symm.trans_lt (show u.1<ω+ω from u.2))
  obtain ⟨n,rfl⟩ := lt_omega0.1 W
  exact ⟨n,U.trans_le ((F.monotone (S.trans_le ((add_le_add_iff_left _).2
    (by rw [Nat.cast_succ]; exact (lt_add_one (n:O)).le)))).trans_eq (Z (n+1)).symm)⟩

theorem limit_first {R : Rows} (hR : presents (·≤2) false R) :
    IsLeast {a : O | a≤nativeChainIndex 1 ∧ IsEps a ∧ a^(ω+ω)≤muVal R a} limitVertex := by
  refine ⟨⟨limitVertex_lt.le,limitVertex_eps,limitVertex_lower hR⟩,?_⟩
  rintro a ⟨AH,E,Q⟩
  apply le_of_not_gt
  intro B
  obtain ⟨n,N⟩ := finite_vertices_cofinal B
  have L : ω+((n+1:ℕ):O)≤ω+ω := (add_le_add_iff_left _).2 (natCast_lt_omega0 _).le
  have D := ((isNormal_opow (one_lt_of_eps E)).monotone L).trans Q
  exact N.not_ge ((all_positive_finite_vertices hR n).1.2 ⟨AH,E,D⟩)

#print axioms limitVertex_mu
#print axioms finite_vertices_cofinal
#print axioms limit_first
end
end LogicUnity.CrossRepo.DotWilkenLimitDiagonal
