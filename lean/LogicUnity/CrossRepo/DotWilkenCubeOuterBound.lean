import LogicUnity.CrossRepo.DotWilkenCubeOuterRoom
import LogicUnity.CrossRepo.DotWilkenCubeInnerRead

/-! Widths and terminal grid separation before every positive outer coefficient. -/
namespace LogicUnity.CrossRepo.DotWilkenCubeOuterBound
open Ordinal Order OriginalProblems.Patterns Wilken2021
open scoped Ordinal Classical
open DotAnswerCoreWall (O A admissible_epsilon native_kappa_gt_one)
open RnKappaIndex (laws)
open DotWilkenHeight RnKappaRecursion RnCarlsonRow2Recurrence RnCarlsonRecurrence RnCarlsonIncompressible
open RnCarlson2016Part1Sec2 (div_rem_unique)
open AnswerCoreFirstChainThreshold
open DotWilkenCubeOuterRaw DotWilkenCubeOuterTail DotWilkenCubeOuterCaps DotWilkenCubeOuterRoom
open DotWilkenCubeInnerWidths DotWilkenCubeInnerGeometry DotWilkenCubeInnerRooms
open DotWilkenCubeInnerRead (cube_grid_def cubeGridExp)
open DotWilkenQuaternaryCubeGeometry (CubeHost)
open DotWilkenQuaternaryIntervalRepair (cubeMode cubeGrid)
open DotWilkenAckermannEndpointRaw (ackExp)
open DotWilkenAckermannEndpointExact (ackQ ack_cap_previous)
open HeightStopsTerminalCaps (nextEps)
open WilkenLocation (modeExp modeExp_lt)
open private one_add_eq_modeExp from LogicUnity.CrossRepo.WilkenBridgeHigherPlaneWalls
noncomputable section
set_option maxHeartbeats 6800000

theorem cOuter_split {a c u : O} (P : 0<a) (L : ackExp a≤u) (U : u<outerExp a c) :
    ∃ b<c,∃ r<a,u=outerExp a b+r := by
  obtain ⟨x,X⟩ := exists_add_of_le L
  have XL : x<a*c := (add_lt_add_iff_left _).1 (X.symm.trans_lt U)
  let b := x/a
  let r := x%a
  have Q : a*b+r=x := Ordinal.div_add_mod x a
  have BC : b<c := (mul_lt_mul_iff_right₀ P).1
    (le_self_add.trans_lt (Q.trans_lt XL))
  exact ⟨b,BC,r,Ordinal.mod_lt _ P.ne',by rw [X,outerExp,add_assoc,Q]⟩

theorem cOuter_grid_lt_next_coefficient {a b r : O} (E : IsEps a) (R : r<a) :
    outerInnerBase a b r+1<outerExp a (b+1) := by
  have L := NativeMuFirstLevel.eps_limit E (one_lt_of_eps E).pos
  have B : r+outerPadding b r+1<a := by
    unfold outerPadding
    split
    · exact L.add_one_lt (L.add_one_lt R)
    · rw [add_zero]; exact L.add_one_lt R
  simpa only [outerInnerBase,outerExp,mul_add_one,add_assoc] using
    (add_lt_add_iff_left (ackExp a+a*b)).2 B

theorem cOuter_width_before {R : Rows} (hR : presents (·≤2) false R)
    {a c e : O} (AH : a≤nativeChainIndex 1) (E : IsEps a) (C : c<a) (CP : 0<c)
    (Cut : ackQ a≤muVal R a) (U : e<outerExp a c)
    (NT : (ω:O)^e<muVal R a) : powerCap R a e≤a*outerExp a c := by
  have AA := AH.trans_lt (nativeChainIndex_lt_A 1)
  have Ap := (one_lt_of_eps E).pos
  have L : ackExp a+2<outerExp a c := by
    have T : (2:O)<a := (natCast_lt_omega0 2).trans_le (omega0_le_of_opow_self E)
    exact (add_lt_add_iff_left _).2
      (T.trans_le ((mul_one a).symm.trans_le (mul_le_mul_right (one_le_iff_pos.2 CP) a)))
  rcases lt_or_ge e (ackExp a) with B|B
  · have Q : (ω:O)^ackExp a<muVal R a :=
      ((isNormal_opow one_lt_omega0).strictMono (lt_add_one _)).trans_le Cut
    exact ((powerCap_strict hR AA E B Q).le.trans_eq (ack_cap_previous hR AA E Cut)).trans
      (mul_le_mul_right L.le _)
  obtain ⟨b,BC,r,RA,X⟩ := cOuter_split Ap B U
  rcases eq_zero_or_pos b with rfl|BP
  · rw [outerExp,mul_zero,add_zero] at X
    rw [X] at NT ⊢
    rw [cube_power_width hR AA E r RA NT]
    have W := (widthOff_bounds r).2.trans_lt
      (by rw [←show (1:O)+1=2 by norm_num,←add_assoc]; exact
        (NativeMuFirstLevel.eps_limit E Ap).add_one_lt ((NativeMuFirstLevel.eps_limit E Ap).add_one_lt RA))
    exact mul_le_mul_right ((add_lt_add_iff_left _).2 (W.trans_le
      ((mul_one a).symm.trans_le (mul_le_mul_right (one_le_iff_pos.2 CP) a)))).le _
  · rw [X] at NT ⊢
    rw [cube_outer_nonterminal_cap hR AA E BP (BC.trans C) r RA NT]
    have Y := cOuter_grid_lt_next_coefficient E (b:=b) RA
    exact mul_le_mul_right (Y.le.trans ((add_le_add_iff_left _).2 (mul_le_mul_right (add_one_le_of_lt BC) a))) a

theorem cOuter_nonterminal_width {R : Rows} (hR : presents (·≤2) false R)
    {a ξ : O} (AH : a≤nativeChainIndex 1) (E : IsEps a) (NT : ξ<muVal R a)
    (P : 0<ξ) :
    ∃ e,(ω:O)^e≤ξ ∧ nuWidth R a ξ=powerCap R a e := by
  have AA := AH.trans_lt (nativeChainIndex_lt_A 1)
  have K := HeightStopsTernaryVeblen.kappa_fixed_of_eps_le_nativeChainIndex_one hR AH E
  obtain ⟨e,n,J⟩ := exact_last_power P
  have Q : (ω:O)^e≤ξ := by
    rw [J]
    simpa only [mul_one] using mul_le_mul_right (one_le_iff_pos.2 (lt_add_one n).bot_lt) ((ω:O)^e)
  refine ⟨e,Q,?_⟩
  have W := powerWidthIdx_mul hR AA E (Q.trans_lt NT)
  rw [K] at W
  change powerCap R a e=nuWidth R a ((ω:O)^e) at W
  have X : ξ=(ω:O)^e*n+(ω:O)^e := J.trans (mul_add_one _ _)
  rw [X,nuWidth_shift hR AA E (opow_pos _ omega0_pos) (X ▸ NT),←W]

theorem cOuter_grid_before_threshold {R : Rows} (hR : presents (·≤2) false R)
    {a c ξ p j : O} (AH : a≤nativeChainIndex 1) (E : IsEps a) (CP : 0<c) (C : c<a)
    (Low : ackQ a≤muVal R a) (Small : muVal R a<(ω:O)^outerExp a c)
    (Q : ξ≤muVal R a) (B : p∈blockJBar R a ξ) (J : p=nuVal R a ξ+kappaVal R a*j) :
    j<outerExp a c := by
  have AA := AH.trans_lt (nativeChainIndex_lt_A 1)
  have K := HeightStopsTernaryVeblen.kappa_fixed_of_eps_le_nativeChainIndex_one hR AH E
  obtain ⟨a1,ai⟩ := admissible_epsilon E
  obtain ⟨u,_,M⟩ := muVal_exists_opow hR AA E
  let F := (isNormal_opow one_lt_omega0).strictMono
  have U : u<outerExp a c := F.lt_iff_lt.1 (M.symm.trans_lt Small)
  have G : ackExp a+1≤u := F.le_iff_le.1 (Low.trans_eq M)
  have Ap := a1.pos
  rcases Q.lt_or_eq with NT|T
  · have W : nuWidth R a ξ≤a*outerExp a c := by
      rcases eq_zero_or_pos ξ with rfl|XP
      · have L := nuWidth_endpoint hR AA E NT
        rw [nuVal_succ_eq_lh2_add_kappa hR a1 AA ai NT,lh2_nuVal_zero hR a1 AA ai] at L
        rw [nuVal_zero hR a1 AA ai] at L
        have W0 := add_left_cancel L
        rw [W0,K]
        simpa only [mul_one] using mul_le_mul_right
          (one_le_iff_pos.2 ((mul_pos Ap CP).trans_le le_add_self : 0<outerExp a c)) a
      obtain ⟨e,F0,W⟩ := cOuter_nonterminal_width hR AH E NT XP
      have eU : e<u := F.lt_iff_lt.1 ((F0.trans_lt NT).trans_eq M)
      exact W.trans_le (cOuter_width_before hR AH E C CP Low (eU.trans U) (F0.trans_lt NT))
    rw [blockJBar,if_pos NT,←nuWidth_endpoint hR AA E NT,J,K] at B
    exact (mul_lt_mul_iff_right₀ Ap).1
      ((add_lt_add_iff_left _).1 (B.2.trans_le ((add_le_add_iff_left _).2 W)))
  obtain ⟨b,BC,r,Ra,X⟩ := cOuter_split Ap (le_self_add.trans G) U
  have P : liftChart R a (nuVal R a ξ) (a*j)=p := by
    rw [←add_zero (a*j),lift_mul_add Ap,kappaVal_zero hR,add_zero,J]
  have W := ((mem_compI_iff_exists_blockJBar hR a1 AA ai).2 ⟨ξ,Q,B⟩).2
  rcases eq_zero_or_pos b with rfl|BP
  · rw [outerExp,mul_zero,add_zero] at X
    obtain ⟨d,DE⟩ := exists_add_of_le ((add_le_add_iff_left _).1 (G.trans_eq X))
    have LT : d<a := le_add_self.trans_lt (DE.symm.trans_lt Ra)
    have Eq : cubeMode a d=muVal R a := by
      rw [cubeMode,←one_add_eq_modeExp,←DE,←X,M]
    obtain ⟨s,S,H⟩ := cube_inner_terminal hR AH E LT Eq.symm
    rw [J,K,T,←Eq,H,cubeCrest,cube_grid_def] at W
    have J0 : j<cubeGridExp a d+1 := by
      have L := W.trans_lt (show nuVal R a (cubeMode a d)+a*cubeGridExp a d+s<
        nuVal R a (cubeMode a d)+a*(cubeGridExp a d+1) by
          rw [mul_add_one,←add_assoc]; exact (add_lt_add_iff_left _).2 S)
      exact (mul_lt_mul_iff_right₀ Ap).1 ((add_lt_add_iff_left _).1 L)
    have Lm := NativeMuFirstLevel.eps_limit E Ap
    have D0 : (2:O)+d+1<a := Lm.add_one_lt ((principal_of_eps E)
      ((natCast_lt_omega0 2).trans_le (omega0_le_of_opow_self E)) LT)
    have J1 : cubeGridExp a d+1<outerExp a c := by
      rw [add_assoc] at D0
      simp only [cubeGridExp,outerExp,add_assoc]
      exact (add_lt_add_iff_left _).2 (D0.trans_le
        ((mul_one a).symm.trans_le (mul_le_mul_right (one_le_iff_pos.2 CP) a)))
    exact J0.trans J1
  · have L := (chart_adjunction hR AA E (nuVal_mem_nuSet hR a1 AA ai Q).1.2).1 (P.trans_le W)
    change a*j≤lowerChart R a (nuVal R a ξ) (lhVal a) at L
    rw [T,M] at L
    change a*j≤terminalCap R a u at L
    rw [X] at L
    have M0 := (cube_outer_terminal_bounds hR AA E BP (BC.trans C) Ra
      (M.trans (congrArg ((ω:O)^·) X))).2
    have MID := (mul_lt_mul_iff_right₀ Ap).1 (L.trans_lt M0)
    exact MID.trans_le ((cOuter_grid_lt_next_coefficient E Ra).le.trans
      ((add_le_add_iff_left _).2 (mul_le_mul_right (add_one_le_of_lt BC) a)))

#print axioms cOuter_width_before
#print axioms cOuter_grid_before_threshold
end
end LogicUnity.CrossRepo.DotWilkenCubeOuterBound

