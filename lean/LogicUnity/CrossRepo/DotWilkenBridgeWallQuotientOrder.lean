import LogicUnity.CrossRepo.DotWilkenBridgeWallQuotient
import LogicUnity.CrossRepo.DotWilkenBridgeScaledNu
import LogicUnity.CrossRepo.DotWilkenBridgeNativeWallCoordinate
import LogicUnity.CrossRepo.DotWilkenBridgeArithmeticWallCoordinate

namespace LogicUnity.CrossRepo.DotWilkenBridgeWallQuotientOrder
open Ordinal Order OriginalProblems.Patterns Wilken2021
open scoped Ordinal
open DotAnswerCoreWall (O A admissible_epsilon native_kappa_gt_one)
open RnKappaRecursion RnCarlsonRecurrence RnCarlsonRow2Recurrence
open DotWilkenHeight RelativeBelowEpsilon RelativeBelowEpsilonCaps NativeMuFirstLevel RelativeKappaWallRecurrence
open DotWilkenBridgeGlobalWall DotWilkenBridgeNextEpsilonCone
open DotWilkenBridgeEpsilonGridIdentity DotWilkenBridgeRepairedLowRho
open DotWilkenBridgeScaledNu DotWilkenBridgeNativeWallCoordinate
open DotWilkenBridgeArithmeticWallCoordinate DotWilkenBridgeRelativeWallAdd
open DotWilkenBridgeNativeEndpointCell DotWilkenBridgeWidthBeforeNextEps
open DotWilkenBridgeExactWidthBeforeNext DotWilkenBridgeCriticalSuccessorFactor
open Wilken2021W26PrincipalComponents (eval)
open Wilken2021W37FullLocalNu (fullNu_successor queried dualAt)
open DotWilkenBridgeNuRayReduction (fixedOffset)
open Wilken2021W98RecursiveEmptyScopeKappa
open HeightStopsTerminalCaps (nextEps nextEps_isEps lt_nextEps)
noncomputable section
set_option maxHeartbeats 1600000

theorem native_terminal_wall_coordinate_before_next {R : Rows}
    (hR : presents (·≤2) false R) {a : O} (aA : a<A) (E : IsEps a)
    (I : a < infOp 1) (M : muVal R a<nextEps a) :
    let k := kappaVal R a
    lhVal a/k=nuVal R a (muVal R a)/k+
      relativeWallIndex a (rhoOp (baseΩ a) (muVal R a))/a := by
  obtain ⟨η,p,F⟩ := muVal_exists_opow hR aA E
  rcases Ordinal.zero_or_succ_or_isSuccLimit η with z|⟨g,G⟩|L
  · exact (p.ne' z).elim
  · rw [←G,Order.succ_eq_add_one] at F
    have N := ((opow_lt_opow_iff_right one_lt_omega0).2 (lt_add_one g)).trans_eq F.symm
    have rho := rho_terminal_successor_relative_cap hR aA E I N (F.symm.trans_lt M)
    change lhVal a/kappaVal R a=nuVal R a (muVal R a)/kappaVal R a+
      relativeWallIndex a (rhoOp (baseΩ a) (muVal R a))/a
    rw [F,rho,powerCap,Ordinal.mul_div_cancel _ (one_lt_of_eps E).pos.ne',←F]
    exact native_terminal_wall_div_at_successor hR aA E F.symm
  · rw [show rhoOp (baseΩ a) (muVal R a)=a*η from F ▸ rho_at_limit_power L]
    exact native_terminal_wall_div_at_limit hR aA E L F.symm

theorem virtual_terminal_cap_le_native_nonterminal_power {R : Rows}
    (hR : presents (·≤2) false R) {a η : O} (aA : a<A) (E : IsEps a)
    (I : a < infOp 1) (P : 0<η) (N : (ω:O)^η<muVal R a) (C : (ω:O)^η<nextEps a) :
    relativeWallIndex a (rhoOp (baseΩ a) ((ω:O)^η))≤powerCap R a η := by
  rcases Ordinal.zero_or_succ_or_isSuccLimit η with z|⟨g,G⟩|L
  · exact (P.ne' z).elim
  · rw [←G,Order.succ_eq_add_one] at N C ⊢
    have M := ((opow_lt_opow_iff_right one_lt_omega0).2 (lt_add_one g)).trans N
    rw [rho_terminal_successor_relative_cap hR aA E I M C,powerCap_succ hR aA E N]
    exact le_self_add
  · rw [rho_at_limit_power L,native_powerCap_at_limit_before_next hR aA E I L
      ((right_le_opow _ one_lt_omega0).trans_lt C) N]
    split
    · exact le_rfl
    · exact le_self_add

private theorem mul_div_eq_grid {k x : O} (D : k∣x) : k*(x/k)=x := by
  have Q := Ordinal.div_add_mod x k
  rw [Ordinal.mod_eq_zero_of_dvd D,add_zero] at Q
  exact Q

private theorem div_strict_grid {k x y : O} (kp : 0<k) (X : k∣x) (Y : k∣y) (J : x<y) :
    x/k<y/k := by
  exact (mul_lt_mul_iff_right₀ kp).1
    ((mul_div_eq_grid X).trans_lt (J.trans_eq (mul_div_eq_grid Y).symm))

theorem native_nu_div_after_nonterminal_power {R : Rows}
    (hR : presents (·≤2) false R) {a η : O} (aA : a<A) (E : IsEps a)
    (M : (ω:O)^η<muVal R a) :
    let k := kappaVal R a
    nuVal R a ((ω:O)^η+1)/k = nuVal R a ((ω:O)^η)/k+powerWidthIdx R a η := by
  let k := kappaVal R a
  let v := nuVal R a ((ω:O)^η)
  obtain ⟨a1,ad⟩ := admissible_epsilon E
  have kp := (native_kappa_gt_one hR aA E).pos
  have V := mul_div_eq_grid (nuVal_mem_nuSet hR a1 aA ad M.le).2.1
  have W := nuWidth_endpoint hR aA E M
  rw [←powerWidthIdx_mul hR aA E M] at W
  change v+k*powerWidthIdx R a η=nuVal R a ((ω:O)^η+1) at W
  have F : nuVal R a ((ω:O)^η+1)=k*(v/k+powerWidthIdx R a η) := by
    rw [mul_add,V,W]
  change nuVal R a ((ω:O)^η+1)/k=v/k+powerWidthIdx R a η
  rw [F,Ordinal.mul_div_cancel _ kp.ne']

theorem native_wall_quotient_lt_repaired_of_mu_lt {R : Rows}
    (hR : presents (·≤2) false R) {a : O} (aA : a<A) (E : IsEps a)
    (H : a≤towerID 1) (N : muVal R a<muBase 1 a) :
    lhVal a/kappaVal R a<(trackingPair [] a).total/a := by
  let m := muVal R a
  let r := rhoOp (baseΩ a) m
  have I := eps_first_sector_bho_inf H
  have ap := (one_lt_of_eps E).pos
  have C := mu_le_next_epsilon_through_BHO E H
  have mc := N.trans_le C
  have M1 := (one_lt_omega0.trans_le (omega0_le_muVal hR aA E)).trans N
  have L := isSuccLimit_of_isPrincipal_add M1 (muBase_principal 1 a).1
  have m1 := L.add_one_lt N
  have m2 := L.add_one_lt m1
  have V := native_repaired_nu_index_quotients_agree hR aA E H (b:=m) le_rfl N.le
  have F := native_terminal_wall_coordinate_before_next hR aA E I mc
  change lhVal a/kappaVal R a=nuVal R a m/kappaVal R a+relativeWallIndex a r/a at F
  rw [V] at F
  have qC : queried a m < nextEps a := by
    have T := (evalMuBounds (.inl rfl : IsE1 (1:O)) E (one_lt_of_eps E) I).2
    rw [queried,rhoExt_of_ne (N.trans T).ne]
    have m0 := (zero_lt_one.trans (one_lt_omega0.trans_le (omega0_le_muVal hR aA E))).ne'
    have l := ((right_le_opow _ one_lt_omega0).trans_eq (opow_logend m0)).trans (tEnd_le m0)
    apply (lemma_3_12 m).trans_lt
    rw [baseΩ_zero]
    exact eps_mul_lt (nextEps_isEps a) (lt_nextEps a) (l.trans_lt mc)
  have G := (fixedOffset_sameGrid_relative E H N qC).1
  have T := (evalMuBounds (.inl rfl : IsE1 (1:O)) E (one_lt_of_eps E) I).2
  rw [queried,rhoExt_of_ne (N.trans T).ne] at G
  change fixedOffset a m/a=relativeWallIndex a r/a at G
  have W : fixedOps.nu [a] (m+1)=
      fixedOps.nu [a] m+fixedOffset a m+(dualAt a m:O)*a := by
    rw [fixed_singleton_fullNu E I m1.le,fullNu_successor,←fixed_singleton_fullNu E I N.le]
    change fixedOps.nu [a] m+fixedOffset a m+(dualAt a m:O)*eval [a]=_
    rw [←DotWilkenBridgePrincipalGridBound.first_sector_fixed_kappa_eval (epsP₁₉ E) I,
      first_sector_epsilon_grid_identity E H]
  have A' : lhVal a/kappaVal R a≤fixedOps.nu [a] (m+1)/a := by
    rw [F,←G,←Ordinal.mul_add_div _ ap.ne',mul_div_eq_grid (fixed_nu_singleton_dvd_through_bho E H N.le)]
    exact Ordinal.div_le_left (W.symm ▸ (le_self_add : _≤_)) _
  have step := repaired_nu_strict_through_BHO E H _ _ (lt_add_one (m+1)) m2.le
  have B' := div_strict_grid ap (fixed_nu_singleton_dvd_through_bho E H m1.le)
    (fixed_nu_singleton_dvd_through_bho E H m2.le) step
  have T' : fixedOps.nu [a] (m+1+1)≤(trackingPair [] a).total := by
    rw [global_epsilon_wall_formula E I M1]
    have S := (repaired_nu_strict_through_BHO E H _ _ m2 le_rfl).le
    exact S.trans (le_self_add.trans le_add_self)
  exact (A'.trans_lt B').trans_le (Ordinal.div_le_left T' _)

theorem repaired_wall_quotient_lt_native_of_mu_lt {R : Rows}
    (hR : presents (·≤2) false R) {a : O} (aA : a<A) (E : IsEps a)
    (H : a≤towerID 1) (N : muBase 1 a<muVal R a) :
    (trackingPair [] a).total/a<lhVal a/kappaVal R a := by
  let m := muBase 1 a
  let r := rhoOp (baseΩ a) m
  let c := nextEps a
  let k := kappaVal R a
  have I := eps_first_sector_bho_inf H
  have ap := (one_lt_of_eps E).pos
  have kp := (native_kappa_gt_one hR aA E).pos
  obtain ⟨a1,ad⟩ := admissible_epsilon E
  have θ := evalTheta (.inl rfl : IsE1 (1:O)) (epsP₁₉ E) a1.le I
  rw [baseΩ_one] at θ
  have d := Wilken2021W43CanonicalLambda.epsilon_delta_ne_zero (.inl rfl : IsE1 (1:O)) E a1
    (by simpa only [baseΩ_one] using θ)
  have M1 : 1<m := by
    simpa only [m,muBase,baseΩ_one] using
      one_lt_muOp stdLadder (baseLadder (.inr E)) (baseΩ_zero a) θ (by simpa only [baseΩ_one] using d)
  have C := mu_le_next_epsilon_through_BHO E H
  let S := DotWilkenBridgeLowKappaLinear.singletonScope a E I
  have V := repaired_principal_nu_next_epsilon E H (muBase_principal 1 a)
    M1 le_rfl C S (DotWilkenBridgeLowKappaLinear.singleton_scope_mu E I)
  have n0 := native_repaired_nu_index_quotients_agree hR aA E H (b:=m) N.le le_rfl
  rw [V,Ordinal.mul_div_cancel _ ap.ne'] at n0
  obtain ⟨u,up,Um⟩ := muVal_exists_opow hR aA E
  have nlim : IsSuccLimit (muVal R a) := Um.symm ▸ isSuccLimit_omega0_opow up
  have m1 := nlim.add_one_lt N
  have m2 := nlim.add_one_lt m1
  rcases C.lt_or_eq with small|top
  · have W := repaired_wall_coordinate_below_next E H M1 small
    obtain ⟨η,F⟩ := (isPrincipal_add_iff_zero_or_omega0_opow.1 (muBase_principal 1 a).1).resolve_left
      (muBase_principal 1 a).2
    change (ω:O)^η=m at F
    have E0 : 0<η := (opow_lt_opow_iff_right one_lt_omega0).1 (by rw [opow_zero,F]; exact M1)
    have cap := virtual_terminal_cap_le_native_nonterminal_power hR aA E I E0
      (F.trans_lt N) (F.trans_lt small)
    change relativeWallIndex a (rhoOp (baseΩ a) ((ω:O)^η))≤powerCap R a η at cap
    rw [F] at cap
    have idx : relativeWallIndex a r/a≤powerWidthIdx R a η :=
      Ordinal.div_le_of_le_mul cap
    have next := native_nu_div_after_nonterminal_power hR aA E (F.trans_lt N)
    change nuVal R a ((ω:O)^η+1)/k=nuVal R a ((ω:O)^η)/k+powerWidthIdx R a η at next
    rw [F,n0] at next
    have D : (trackingPair [] a).total/a≤nuVal R a (m+1)/k := by
      rw [W,next]
      exact (add_le_add_iff_left _).2 idx
    have J1 := nuVal_mem_nuSet hR a1 aA ad m1.le
    have J2 := nuVal_mem_nuSet hR a1 aA ad m2.le
    have T := (nuVal_lt_nuVal_iff hR a1 aA ad m1.le m2.le).2 (lt_add_one _)
    exact (D.trans_lt (div_strict_grid kp J1.2.1 J2.2.1 T)).trans_le
      (Ordinal.div_le_left J2.1.2 _)
  · have eq : a=towerID 1 := H.antisymm (not_lt.1 (fun z =>
      (HeightRichWilkenMuTowerExact.muBase_one_lt_nextEps_of_lt_towerID_one E z).ne top))
    have mc : m=c := top
    have ce : IsEps c := nextEps_isEps a
    let e := c*(ω+1)
    have W : (trackingPair [] a).total=e := by
      simpa only [e,c,eq,mul_add_one] using BHO_global_wilken_wall_exact
    have ac := NativeMuFirstLevel.mul_absorb E ce (lt_nextEps a)
    have ae : a*e=e := by change a*(c*(ω+1))=c*(ω+1); rw [←mul_assoc,ac]
    have ed : e/a=e := by nth_rw 1 [←ae]; rw [Ordinal.mul_div_cancel _ ap.ne']
    have n : c<muVal R a := mc ▸ N
    have co : (ω:O)^c=c := ce
    have F := nonterminal_nextEps_power_cap_exact hR aA E n
    have FI : powerWidthIdx R a c=e+1 := by
      apply mul_left_cancel₀ ap.ne'
      change powerCap R a c=a*(e+1)
      exact F.trans (show a*(e+1)=e+a by rw [mul_add_one,ae]).symm
    have next := native_nu_div_after_nonterminal_power hR aA E (co.symm ▸ n)
    change nuVal R a ((ω:O)^c+1)/k=nuVal R a ((ω:O)^c)/k+powerWidthIdx R a c at next
    rw [co,FI,←mc,n0,mc] at next
    have CPr : IsPrincipal (·+·) (c*ω) :=
      (eval_mul_principal (epsP₁₉ ce) ⟨isPrincipal_add_omega0,omega0_ne_zero⟩).1
    have cl : c<c*ω := by
      simpa only [mul_one] using mul_lt_mul_of_pos_left one_lt_omega0 (one_lt_of_eps ce).pos
    have absorption : c+e=e := by
      change c+c*(ω+1)=c*(ω+1)
      rw [mul_add_one,←add_assoc,CPr.add_eq_right cl]
    have next2 : nuVal R a (c+1)/k=c+(e+1) := by simpa only [top,add_assoc] using next
    rw [←add_assoc,absorption] at next2
    rw [W,ed]
    exact ((lt_add_one e).trans_eq next2.symm).trans_le
      (Ordinal.div_le_left (nuVal_mem_nuSet hR a1 aA ad (nlim.add_one_lt n).le).1.2 _)

theorem native_mu_eq_iff_normalized_wall_eq {R : Rows}
    (hR : presents (·≤2) false R) {a : O} (aA : a<A) (E : IsEps a)
    (H : a≤towerID 1) :
    muVal R a=muBase 1 a ↔ lhVal a/kappaVal R a=(trackingPair [] a).total/a := by
  constructor
  · exact DotWilkenBridgeWallQuotient.native_repaired_wall_quotient_eq_of_mu_eq hR aA E H
  · intro walls
    rcases lt_trichotomy (muVal R a) (muBase 1 a) with lo|eq|hi
    · exact ((native_wall_quotient_lt_repaired_of_mu_lt hR aA E H lo).ne walls).elim
    · exact eq
    · exact ((repaired_wall_quotient_lt_native_of_mu_lt hR aA E H hi).ne walls.symm).elim

#print axioms native_mu_eq_iff_normalized_wall_eq
#print axioms repaired_wall_quotient_lt_native_of_mu_lt
#print axioms native_terminal_wall_coordinate_before_next
#print axioms virtual_terminal_cap_le_native_nonterminal_power
#print axioms native_nu_div_after_nonterminal_power
#print axioms native_wall_quotient_lt_repaired_of_mu_lt
end
end LogicUnity.CrossRepo.DotWilkenBridgeWallQuotientOrder
