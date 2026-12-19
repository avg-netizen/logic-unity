import LogicUnity.CrossRepo.DotWilkenBridgeScaledNu
import LogicUnity.CrossRepo.DotWilkenBridgeNativeWallCoordinate
import LogicUnity.CrossRepo.DotWilkenBridgeArithmeticWallCoordinate

namespace LogicUnity.CrossRepo.DotWilkenBridgeWallQuotient
open Ordinal Order OriginalProblems.Patterns Wilken2021
open scoped Ordinal
open DotAnswerCoreWall (O A)
open RnKappaRecursion RnCarlsonRow2Recurrence
open DotWilkenHeight RelativeBelowEpsilon RelativeBelowEpsilonCaps NativeMuFirstLevel RelativeKappaWallRecurrence
open DotWilkenBridgeGlobalWall DotWilkenBridgeNextEpsilonCone
open DotWilkenBridgeEpsilonGridIdentity DotWilkenBridgeLowKappaLinear
open DotWilkenBridgeScaledNu DotWilkenBridgeNativeWallCoordinate
open DotWilkenBridgeArithmeticWallCoordinate DotWilkenBridgeRelativeWallAdd
open DotWilkenBridgeNativeEndpointCell
open Wilken2021W98RecursiveEmptyScopeKappa
open HeightStopsTerminalCaps (nextEps nextEps_isEps lt_nextEps)
noncomputable section
set_option maxHeartbeats 1400000

/-- Given endpoint admission agreement, the two actual global wall
coordinates agree. The residual between consecutive grid points
is not assumed to be the same on the two sides. -/
theorem native_repaired_wall_quotient_eq_of_mu_eq {R : Rows}
    (hR : presents (·≤2) false R) {a : O} (aA : a<A) (E : IsEps a)
    (H : a≤towerID 1) (M : muVal R a=muBase 1 a) :
    lhVal a/kappaVal R a=(trackingPair [] a).total/a := by
  let m := muBase 1 a
  let c := nextEps a
  let k := kappaVal R a
  have I := eps_first_sector_bho_inf H
  have A0 := (one_lt_of_eps E).pos
  have M1 : 1<m := one_lt_omega0.trans_le ((omega0_le_muVal hR aA E).trans_eq M)
  have C := mu_le_next_epsilon_through_BHO E H
  let S := singletonScope a E I
  have ν := repaired_principal_nu_next_epsilon E H (muBase_principal 1 a)
    M1 le_rfl C S (singleton_scope_mu E I)
  have Q : nuVal R a (muVal R a)/k=m := by
    have N := native_repaired_nu_index_quotients_agree hR aA E H
      (b:=m) M.ge le_rfl
    rw [ν,Ordinal.mul_div_cancel _ A0.ne'] at N
    simpa only [M] using N
  rcases C.lt_or_eq with small|top
  · have W := repaired_wall_coordinate_below_next E H M1 small
    change (trackingPair [] a).total/a=m+relativeWallIndex a (rhoOp (baseΩ a) m)/a at W
    obtain ⟨η,p,Mη⟩ := muVal_exists_opow hR aA E
    have mEq : (ω:O)^η=m := Mη.symm.trans M
    rcases Ordinal.zero_or_succ_or_isSuccLimit η with z|⟨ξ,U⟩|L
    · have Z : (1:O)=m := by simpa only [z,opow_zero] using mEq
      exact (M1.ne' Z.symm).elim
    · rw [←U,Order.succ_eq_add_one] at mEq Mη
      have n := native_terminal_wall_div_at_successor hR aA E Mη.symm
      have Mξ : (ω:O)^ξ<muVal R a := ((opow_lt_opow_iff_right one_lt_omega0).2
        (lt_add_one ξ)).trans_eq Mη.symm
      have rr := rho_terminal_successor_relative_cap hR aA E I Mξ (mEq.trans_lt small)
      rw [←mEq,rr,powerCap,Ordinal.mul_div_cancel _ A0.ne'] at W
      change lhVal a/k = nuVal R a (muVal R a)/k+powerWidthIdx R a ξ at n
      rw [n,Q,W,mEq]
    · have n := native_terminal_wall_div_at_limit hR aA E L Mη.symm
      have ρ : rhoOp (baseΩ a) m=a*η := mEq ▸ rho_at_limit_power (a:=a) L
      rw [ρ] at W
      change lhVal a/k = nuVal R a (muVal R a)/k+relativeWallIndex a (a*η)/a at n
      rw [n,Q,W]
  · have ce : IsEps c := nextEps_isEps a
    have eq : a=towerID 1 := H.antisymm (not_lt.1 (fun z =>
      (HeightRichWilkenMuTowerExact.muBase_one_lt_nextEps_of_lt_towerID_one E z).ne top))
    have AI : a*c=c := NativeMuFirstLevel.mul_absorb E ce (lt_nextEps a)
    have F : relativeWallIndex a (a*c)=c*(ω+1) := by
      rw [AI]
      unfold relativeWallIndex
      rw [(relKappa_nextEps (addIndec_of_eps E) (nextEps_spec a)).2,
        relLh_eq_of_isLh (relative_nextEps_exact_wall E)]
    have D : (c*(ω+1))/a=c*(ω+1) := by
      have Y : a*(c*(ω+1))=c*(ω+1) := by rw [←mul_assoc,AI]
      conv_lhs => rw [←Y,Ordinal.mul_div_cancel _ A0.ne']
    have V : (trackingPair [] a).total=c*(ω+1) := by
      simpa only [eq,c,mul_add_one] using BHO_global_wilken_wall_exact
    have T : (ω:O)^c=muVal R a :=
      (show (ω:O)^c=c from ce).trans (top.symm.trans M.symm)
    have n := native_terminal_wall_div_at_limit hR aA E (eps_isSuccLimit ce) T
    change lhVal a/k=nuVal R a (muVal R a)/k+relativeWallIndex a (a*c)/a at n
    have me : m=c := top
    rw [n,Q,F,D,V,D,me,mul_add_one,←add_assoc]
    have p : IsPrincipal (·+·) (c*ω) :=
      (eval_mul_principal (epsP₁₉ ce) ⟨isPrincipal_add_omega0,omega0_ne_zero⟩).1
    have u : c<c*ω := by
      simpa only [mul_one] using mul_lt_mul_of_pos_left one_lt_omega0 (one_lt_of_eps ce).pos
    rw [p.add_eq_right u]

#print axioms native_repaired_wall_quotient_eq_of_mu_eq
end
end LogicUnity.CrossRepo.DotWilkenBridgeWallQuotient
