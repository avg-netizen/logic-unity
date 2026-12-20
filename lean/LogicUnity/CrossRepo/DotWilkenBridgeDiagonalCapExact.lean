import LogicUnity.CrossRepo.DotWilkenBridgeDiagonalCapDetector
import LogicUnity.CrossRepo.WilkenBridgeBHODonorFanTower

namespace LogicUnity.CrossRepo.DotWilkenBridgeDiagonalCapExact
open Ordinal Order OriginalProblems.Patterns Wilken2021 Proofs.N27 Proofs.N61
open scoped Ordinal Classical
open DotAnswerCoreWall (O A admissible_epsilon native_kappa_gt_one)
open DotWilkenHeight RnKappaRecursion RnCarlsonRecurrence RnCarlsonRow2Recurrence RnCarlsonIncompressible
open RnKappaIndex (laws)
open RelativeBelowEpsilon RelativeBelowEpsilonCaps RelativeKappaWallRecurrence RnCarlson2016Part1Sec2
open DotWilkenBridgeRelativeWallAdd DotWilkenBridgePowerCapBaseChange
open DotWilkenBridgeUniformRestartCore DotWilkenBridgeUniformRestartFan DotWilkenBridgeLimitCapRelative
open DotWilkenBridgeRankedCapRaw DotWilkenBridgeRankedCapWidth DotWilkenBridgeGridCoordinates
open DotWilkenBridgeNativeCellFold (bar_bounds in_bar_lower)
open DotWilkenBridgeNativeCycleLimitRoom DotWilkenBridgeSecondStrictNativeWall
open DotWilkenBridgeDiagonalCapRaw DotWilkenBridgeDiagonalCapDetector
open DotWilkenBridgeWeakDiagonalSolved
open WilkenBridgeSecondTowerMuExact (secOmegaSuccZero secOmegaSuccZero_wilken_mu)
open WilkenBridgeBHODonorFanTower (muBase_le_muVal_of_lt_BHO)
open AnswerCoreFirstChainThreshold
noncomputable section
set_option maxHeartbeats 5700000

def diagonalCrest (R : Rows) (a : O) : O :=
  nuVal R a (diagonalNext a)+a*(diagonalExp a+1)

theorem actual_later_diagonal_carry {R : Rows} (hR : presents (·≤2) false R)
    {a : O} (AH : a≤nativeChainIndex 1) (E : IsEps a) (Q : diagonalNext a≤muVal R a) :
    (∃ x,0<x ∧ LaterGridCarry R x (diagonalCrest R a)) ∧
      diagonalCrest R a≤lhVal a ∧ (diagonalNext a<muVal R a→diagonalCrest R a<lhVal a) := by
  have AA := AH.trans_lt (nativeChainIndex_lt_A 1)
  have K := HeightStopsTernaryVeblen.kappa_fixed_of_eps_le_nativeChainIndex_one hR AH E
  obtain ⟨a1,ai⟩ := admissible_epsilon E
  let q := diagonalNext a
  let e := diagonalExp a
  let v := nuVal R a q
  let p := v+a*e
  let t := diagonalCrest R a
  have ap := a1.pos
  have V := nuVal_mem_nuSet hR a1 AA ai Q
  have vp : 0<v := ap.trans_le (K.symm.trans_le V.1.1)
  have q0 : diagonalPower a<muVal R a :=
    ((isNormal_opow one_lt_omega0).strictMono (lt_add_one (diagonalExp a))).trans_le Q
  have C0 := diagonal_nonterminal_cap_exact hR AA E q0
  have Nonterm (N : q<muVal R a) : t<nuVal R a (q+1) := by
    have C := powerCap_succ hR AA E N
    rw [C0] at C
    have W : nuWidth R a q=a*(e+1)+a := by
      change nuWidth R a ((ω:O)^(e+1))=_
      rw [←powerWidthIdx_mul hR AA E N,K]
      change powerCap R a (e+1)=_
      exact C
    have T := nuWidth_endpoint hR AA E N
    rw [W,←add_assoc] at T
    exact (lt_add_of_pos_right t ap).trans_eq T
  have Bar : t∈blockJBar R a q := by
    unfold blockJBar
    rcases Q.lt_or_eq with N|N
    · rw [if_pos N]; exact ⟨le_self_add,Nonterm N⟩
    · rw [if_neg N.not_lt]
      obtain ⟨r,_,C⟩ := terminal_succ_cap hR AA E N
      rw [C0] at C
      have X : a*(e+1)≤lowerChart R a v (lhVal a) := by
        change a*(e+1)≤terminalCap R a (e+1)
        rw [C]
        exact le_self_add
      have H := (chart_adjunction hR AA E V.1.2).2 X
      rw [←add_zero (a*(e+1)),lift_mul_add ap,K,kappaVal_zero hR,add_zero] at H
      exact ⟨le_self_add,H⟩
  have P : p<t := (add_lt_add_iff_left _).2 ((isNormal_mul_right ap).strictMono (lt_add_one e))
  have Jp : v+kappaVal R a*(e+1)+kappaVal R 0∈blockJBar R a q := by
    rw [K,kappaVal_zero hR,add_zero]; exact Bar
  have EP : 0<e := zero_le.trans_lt (lt_add_of_pos_right _ ap)
  have Raw := (native_grid_to_residual hR AA E Q EP (by rw [kappaVal_zero hR]; exact
    (native_kappa_gt_one hR AA E).pos) Jp).1.2
  rw [kIndex_kappaVal hR AA.pos,kappaVal_zero hR,add_zero,add_zero] at Raw
  have RP : R 1 p t := by
    change R 1 (nuVal R a (diagonalNext a)+a*e) (nuVal R a (diagonalNext a)+a*(e+1))
    simpa only [K] using Raw (raw_diagonal_adjacent_grid E).2.2.1
  let y := v+a*(a*ω)
  let z := v+a*(a*ω+1)
  let s := z+1
  let d := v+a*(a*ω+2)
  have vy : v<y := lt_add_of_pos_right _ (mul_pos ap (mul_pos ap omega0_pos))
  have yz : y<z := (add_lt_add_iff_left v).2 ((isNormal_mul_right ap).strictMono (lt_add_one _))
  have zs : z<s := lt_add_one _
  have sd : s<d := by
    have J : z+a=d := by
      change v+a*(a*ω+1)+a=v+a*(a*ω+2)
      rw [add_assoc,←mul_add_one,add_assoc (a*ω),one_add_one_eq_two]
    exact ((add_lt_add_iff_left z).2 a1).trans_eq J
  have da : d<p := (add_lt_add_iff_left v).2 ((isNormal_mul_right ap).strictMono
    ((add_lt_add_iff_left (a*ω)).2 ((by simpa only [Nat.cast_two] using natCast_lt_omega0 2 : (2:O)<ω).trans_le
      (omega0_le_of_opow_self E))))
  have R2 (i : O) (L : v+a*i≤t) : R 2 v (v+a*i) :=
    (rowTwo_nuVal_iff_mem_bar_dvd hR a1 AA ai Q).2
      ⟨bar_bounds Bar le_self_add L,K.symm ▸ dvd_add (show a∣v from K ▸ V.2.1) (dvd_mul_right a i)⟩
  have RS : R 1 y s := by
    have SB := bar_bounds Bar (vy.trans (yz.trans zs)).le (sd.le.trans (da.le.trans P.le))
    have SS : v+kappaVal R a*(a*ω+1)+1∈blockJBar R a q := by rwa [K]
    have T := (native_grid_to_residual hR AA E Q (i:=a*ω) (mul_pos ap omega0_pos)
      (native_kappa_gt_one hR AA E) SS).1.2
    obtain ⟨_,W,_⟩ := relative_first_cycle_limit_exact_lh E
    simp only [relative_first_cycle_limit_ordinal E] at W
    rw [show kIndex (1:O)=1 from by simpa using kIndex_nat 1,mul_add_one] at T
    simpa only [K] using T W.1
  have RT := bar_rowone hR a1 AA ai Q Bar
  have TL := ((mem_compI_iff_exists_blockJBar hR a1 AA ai).2 ⟨q,Q,Bar⟩).2
  refine ⟨⟨v,vp,y,z,s,d,p,⟨vy,yz,zs,sd,R2 _ (yz.le.trans (zs.le.trans (sd.le.trans (da.le.trans P.le)))),
    R2 _ (zs.le.trans (sd.le.trans (da.le.trans P.le))),R2 _ (da.le.trans P.le),RS⟩,
    da,P,R2 _ P.le,R2 _ le_rfl,RP,RT⟩,TL,fun I=>?_⟩
  exact (Nonterm I).trans_le (nuVal_mem_nuSet hR a1 AA ai (add_one_le_of_lt I)).1.2

theorem first_diagonal_exact_mu_and_wall {R : Rows} (hR : presents (·≤2) false R) :
    let a := secOmegaSuccZero
    muVal R a=muBase 1 a ∧ muVal R a=diagonalNext a ∧ lhVal a=diagonalCrest R a := by
  let a := secOmegaSuccZero
  have AH := arithmetic_diagonal_below_native_host
  have E : IsEps a := arithmetic_diagonal_eps
  have A : a<towerID 1 := AH.trans_eq HeightChainUpper.host
  have MU : muBase 1 a=diagonalNext a := secOmegaSuccZero_wilken_mu.trans (diagonal_next_eq E).symm
  have Low : diagonalNext a≤muVal R a := MU.symm.trans_le (muBase_le_muVal_of_lt_BHO hR A E)
  obtain ⟨P,TL,Strict⟩ := actual_later_diagonal_carry hR AH.le E Low
  have AA := AH.trans (nativeChainIndex_lt_A 1)
  have K := HeightStopsTernaryVeblen.kappa_fixed_of_eps_le_nativeChainIndex_one hR AH.le E
  have Reach : R 1 a (lhVal a) := by
    have H := (kappaVal_spec hR AA).2.1.1
    change R 1 (kappaVal R a) (lhVal a) at H
    exact Eq.mp (congrArg (fun u : O=>R 1 u (lhVal a)) (show kappaVal R a=a from K)) H
  have No : ¬diagonalCrest R a<lhVal a := by
    intro T
    obtain ⟨t,TA,x,X,J⟩ := reflect_later_grid_carry hR Reach T P
    obtain ⟨b,BT,BH,BE,BM⟩ := later_carry_forces_diagonal_power hR (TA.trans AH) X J
    have C := (actual_weak_order_through_first_diagonal hR).1.2
      ⟨BH,BE,(diagonal_power_eq BE).symm.trans_le BM⟩
    exact (BT.trans TA).not_ge C
  have V := (le_of_not_gt (fun H=>No (Strict H))).antisymm Low
  exact ⟨V.trans MU.symm,V,(le_of_not_gt No).antisymm TL⟩

#print axioms actual_later_diagonal_carry
#print axioms first_diagonal_exact_mu_and_wall
end
end LogicUnity.CrossRepo.DotWilkenBridgeDiagonalCapExact
