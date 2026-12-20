import LogicUnity.CrossRepo.DotWilkenBridgePostDiagonalFan
import LogicUnity.CrossRepo.DotWilkenBridgeDiagonalCapDetector
import LogicUnity.CrossRepo.WilkenBridgeBHODonorFanTower

namespace LogicUnity.CrossRepo.DotWilkenBridgePostDiagonalRealize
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
open DotWilkenBridgePostDiagonalGeometry DotWilkenBridgePostDiagonalFan
open HeightStopsTerminalCaps (nextEps_isEps lt_nextEps nextEps)
noncomputable section
set_option maxHeartbeats 5700000

theorem actual_post_diagonal_fan_at_root {R : Rows} (hR : presents (·≤2) false R)
    {a : O} {n : ℕ} (AH : a≤nativeChainIndex 1) (E : IsEps a) (Q : postPower a n≤muVal R a) :
    (0<nuVal R a (postPower a n) ∧ PostFan R (nuVal R a (postPower a n)) n (postCrest R a n)) ∧
      postCrest R a n≤lhVal a ∧ (postPower a n<muVal R a→postCrest R a n<lhVal a) := by
  have AA := AH.trans_lt (nativeChainIndex_lt_A 1)
  have K := HeightStopsTernaryVeblen.kappa_fixed_of_eps_le_nativeChainIndex_one hR AH E
  obtain ⟨a1,ai⟩ := admissible_epsilon E
  let q := postPower a n
  let e := diagonalExp a
  let v := nuVal R a q
  let p := v+a*e
  let t0 := v+a*(e+1)
  let t := postCrest R a n
  have ap := a1.pos
  have V := nuVal_mem_nuSet hR a1 AA ai Q
  have vp : 0<v := ap.trans_le (K.symm.trans_le V.1.1)
  have T0 : t0≤t := (add_le_add_iff_left v).2
    (mul_le_mul_right (add_le_add_left (le_self_add : e≤e+(n:O)) 1) a)
  have Nonterm (N : q<muVal R a) : t<nuVal R a (q+1) := by
    have T := nuWidth_endpoint hR AA E N
    rw [post_nonterminal_width hR AA E N,K,mul_add_one,←add_assoc] at T
    exact (lt_add_of_pos_right t ap).trans_eq T
  have Bar : t∈blockJBar R a q := by
    unfold blockJBar
    rcases Q.lt_or_eq with N|N
    · rw [if_pos N]; exact ⟨le_self_add,Nonterm N⟩
    · rw [if_neg N.not_lt]
      have B := (post_terminal_cap_bounds hR AA E N.symm).1
      have X : a*postExp a n≤lowerChart R a v (lhVal a) := B
      have H := (chart_adjunction hR AA E V.1.2).2 X
      rw [←add_zero (a*postExp a n),lift_mul_add ap,K,kappaVal_zero hR,add_zero] at H
      exact ⟨le_self_add,H⟩
  have P : p<t0 := (add_lt_add_iff_left _).2 ((isNormal_mul_right ap).strictMono (lt_add_one e))
  have Bar0 : t0∈blockJBar R a q := bar_bounds Bar le_self_add T0
  have Jp : v+kappaVal R a*(e+1)+kappaVal R 0∈blockJBar R a q := by
    rw [K,kappaVal_zero hR,add_zero]; exact Bar0
  have EP : 0<e := zero_le.trans_lt (lt_add_of_pos_right _ ap)
  have Raw := (native_grid_to_residual hR AA E Q EP (by rw [kappaVal_zero hR]; exact
    (native_kappa_gt_one hR AA E).pos) Jp).1.2
  rw [kIndex_kappaVal hR AA.pos,kappaVal_zero hR,add_zero,add_zero] at Raw
  have RP : R 1 p t0 := by
    change R 1 (nuVal R a (postPower a n)+a*e) (nuVal R a (postPower a n)+a*(e+1))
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
    have SB := bar_bounds Bar (vy.trans (yz.trans zs)).le (sd.le.trans (da.le.trans (P.le.trans T0)))
    have SS : v+kappaVal R a*(a*ω+1)+1∈blockJBar R a q := by rwa [K]
    have T := (native_grid_to_residual hR AA E Q (i:=a*ω) (mul_pos ap omega0_pos)
      (native_kappa_gt_one hR AA E) SS).1.2
    obtain ⟨_,W,_⟩ := relative_first_cycle_limit_exact_lh E
    simp only [relative_first_cycle_limit_ordinal E] at W
    rw [show kIndex (1:O)=1 from by simpa using kIndex_nat 1,mul_add_one] at T
    simpa only [K] using T W.1
  have RT := bar_rowone hR a1 AA ai Q Bar0
  have TL := ((mem_compI_iff_exists_blockJBar hR a1 AA ai).2 ⟨q,Q,Bar⟩).2
  have Base : LaterGridCarry R v t0 :=
    ⟨y,z,s,d,p,⟨vy,yz,zs,sd,R2 _ (yz.le.trans (zs.le.trans (sd.le.trans (da.le.trans (P.le.trans T0))))),
      R2 _ (zs.le.trans (sd.le.trans (da.le.trans (P.le.trans T0)))),R2 _ (da.le.trans (P.le.trans T0)),RS⟩,
      da,P,R2 _ (P.le.trans T0),R2 _ T0,RP,RT⟩
  have Chain : ∀ k≤n,PostFan R v k (v+a*postExp a k) := by
    intro k
    induction k with
    | zero =>
      intro _
      simpa only [PostFan,postExp,Nat.cast_zero,add_zero] using Base
    | succ k IH =>
      intro KN
      have L : postExp a k<postExp a (k+1) := by rw [postExp,postExp,Nat.cast_succ,←add_assoc]; exact lt_add_one _
      have B : v+a*postExp a (k+1)≤t := by
        unfold postExp
        exact (add_le_add_iff_left v).2 (mul_le_mul_right
           (add_le_add_left ((add_le_add_iff_left _).2 (by exact_mod_cast KN)) 1) a)
      refine ⟨_,IH (Nat.le_of_succ_le KN),(add_lt_add_iff_left _).2 ((isNormal_mul_right ap).strictMono L),
        R2 _ B,bar_rowone hR a1 AA ai Q (bar_bounds Bar le_self_add B)⟩
  exact ⟨⟨vp,Chain n le_rfl⟩,TL,fun I=>(Nonterm I).trans_le
    (nuVal_mem_nuSet hR a1 AA ai (add_one_le_of_lt I)).1.2⟩

theorem actual_post_diagonal_fan {R : Rows} (hR : presents (·≤2) false R)
    {a : O} {n : ℕ} (AH : a≤nativeChainIndex 1) (E : IsEps a) (Q : postPower a n≤muVal R a) :
    (∃ x,0<x ∧ PostFan R x n (postCrest R a n)) ∧
      postCrest R a n≤lhVal a ∧ (postPower a n<muVal R a→postCrest R a n<lhVal a) := by
  obtain ⟨⟨P,F⟩,T,S⟩ := actual_post_diagonal_fan_at_root hR AH E Q
  exact ⟨⟨_,P,F⟩,T,S⟩

theorem first_post_diagonal_finite_host_exact {R : Rows} (hR : presents (·≤2) false R)
    {n : ℕ} (NP : 0<n) {a : O}
    (L : IsLeast {b : O | b≤nativeChainIndex 1 ∧ IsEps b ∧ postPower b n≤muVal R b} a) :
    muVal R a=postPower a n ∧ lhVal a=postCrest R a n := by
  obtain ⟨AH,E,Q⟩ := L.1
  have AA := AH.trans_lt (nativeChainIndex_lt_A 1)
  have K : kappaVal R a=a := HeightStopsTernaryVeblen.kappa_fixed_of_eps_le_nativeChainIndex_one hR AH E
  have Reach : R 1 a (lhVal a) := Eq.mp (congrArg (fun u : O=>R 1 u (lhVal a)) K) (kappaVal_spec hR AA).2.1.1
  obtain ⟨P,T,Strict⟩ := actual_post_diagonal_fan hR AH E Q
  have No : ¬postCrest R a n<lhVal a := by
    intro L0
    obtain ⟨t,TA,x,X,F⟩ := reflect_post_fan hR Reach L0 P
    obtain ⟨b,BT,BH,B,BQ⟩ := post_fan_normalizes_to_host hR NP (TA.trans_le AH) X F
    exact (BT.trans TA).not_ge (L.2 ⟨BH,B,BQ⟩)
  exact ⟨(le_of_not_gt fun H=>No (Strict H)).antisymm Q,(le_of_not_gt No).antisymm T⟩

theorem every_post_diagonal_finite_mode_has_exact_first_host {R : Rows} (hR : presents (·≤2) false R)
    {n : ℕ} (NP : 0<n) :
    ∃ a,IsLeast {b : O | b≤nativeChainIndex 1 ∧ IsEps b ∧ postPower b n≤muVal R b} a ∧
      a<nativeChainIndex 1 ∧ muVal R a=postPower a n ∧ lhVal a=postCrest R a n := by
  let H := nativeChainIndex 1
  obtain ⟨_,E,M⟩ := (NativeMuFirstLevel.nativeChainIndex_one_isLeast_mu hR).1
  have H0 : postExp H n<nextEps H := by
    have C := nextEps_isEps H
    exact (principal_of_eps C)
      ((principal_of_eps C) (diagonal_exp_lt_next E) ((natCast_lt_omega0 n).trans
        ((omega0_le_of_opow_self E).trans_lt (lt_nextEps H))))
      (one_lt_of_eps C)
  have HT := ((isNormal_opow one_lt_omega0).strictMono H0).trans_eq (nextEps_isEps H)
  let S := {b : O | b≤H ∧ IsEps b ∧ postPower b n≤muVal R b}
  have HV : H∈S := ⟨le_rfl,E,HT.le.trans M⟩
  let a := sInf S
  have L : IsLeast S a := isLeast_csInf ⟨H,HV⟩
  obtain ⟨U,V⟩ := first_post_diagonal_finite_host_exact hR NP L
  refine ⟨a,L,(L.2 HV).lt_of_ne ?_,U,V⟩
  intro Eq
  have J : postPower H n=muVal R H := Eq ▸ U.symm
  exact (HT.trans_le M).ne J

#print axioms actual_post_diagonal_fan_at_root
#print axioms actual_post_diagonal_fan
#print axioms first_post_diagonal_finite_host_exact
#print axioms every_post_diagonal_finite_mode_has_exact_first_host
end
end LogicUnity.CrossRepo.DotWilkenBridgePostDiagonalRealize
