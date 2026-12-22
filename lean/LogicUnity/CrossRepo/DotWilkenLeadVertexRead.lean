import LogicUnity.CrossRepo.DotWilkenFiniteDegreeGrid

namespace LogicUnity.CrossRepo.DotWilkenLeadVertexRead
open Ordinal Order OriginalProblems.Patterns Wilken2021
open scoped Ordinal Classical
open DotAnswerCoreWall (O A rel1 on_grid native_kappa_gt_one admissible_epsilon)
open RnCarlsonRow2Recurrence RnCarlsonRecurrence RnKappaRecursion RnCarlsonIncompressible
open DotWilkenHeight
open DotWilkenBridgeNativeCellFold (in_bar_lower bar_bounds)
open DotWilkenBridgeGridCoordinates
open DotWilkenBridgeRankedCapRaw (ReachWall cutExp)
open DotWilkenAckermannEndpointExact (ackQ)
open DotWilkenBridgeDiagonalCapRaw (diagonalExp)
open WilkenLocation (edge_one CarryChain chain_grid)
open DotWilkenBridgeRelativeWallAdd (relativeWallIndex)
open DotWilkenAckermannEndpointRaw
open DotWilkenQuaternaryCubeArithmetic
open DotWilkenCubeOuterBound DotWilkenCubeOuterRaw DotWilkenCubeOuterTail
open DotWilkenCubeOuterLeadingCut DotWilkenMovingCoefficientTail
open DotWilkenBridgeMixedCapGeometry
open DotWilkenBridgeEpsilonHullOrdinalOps
open HeightStopsTerminalCaps (nextEps lt_nextEps nextEps_isEps)
open AnswerCoreFirstChainThreshold
noncomputable section
set_option maxHeartbeats 8000000

theorem raw_lead_exp (a : O) : outerExp a a=ackExp a*2 := by rw [outerExp,Ordinal.mul_two,ackExp]

theorem raw_after_cube_before_next {a i : O} (E : IsEps a)
    (L : ackExp a < i) (U : i < ackExp a*2) :
    ∀ z,rel1 a (a*i) z → z < a*(i+2) := by
  intro z Z
  have ap := (one_lt_of_eps E).pos
  have U' : i < outerExp a a := U.trans_eq (raw_lead_exp a).symm
  obtain ⟨c,C,r,R,X⟩ := cOuter_split ap L.le U'
  rcases eq_zero_or_pos r with rfl|RP
  · rw [add_zero] at X
    have CP : 0 < c := by
      apply pos_iff_ne_zero.2
      intro H
      have Eq : i=ackExp a := by rw [X,H,outerExp,mul_zero,add_zero]
      exact L.ne Eq.symm
    have H := (raw_outer_grid E CP C).2.2.2 (show rel1 a (outerGrid a c) z from by
      change rel1 a (a*outerExp a c) z
      rwa [←X])
    rw [outerGrid,←X] at H
    rw [show (2:O)=1+1 by norm_num,←add_assoc,mul_add_one,mul_add_one]
    exact H.trans_lt ((add_lt_add_iff_left _).2 ((Wilken2021.logend_le_self c).trans_lt C))
  · have CA : a*c < nextEps a := (epsMult₁₉ (nextEps_isEps a)).1 (lt_nextEps a) (C.trans (lt_nextEps a))
    have Start : relativeWallIndex a (tailGrid a (a*c)) ≤ tailGrid a (a*c)+a+a := by
      rcases eq_zero_or_pos c with rfl|CP
      · simpa only [mul_zero,tailGrid,tailExp,add_zero,mul_add,Ordinal.mul_two,add_assoc] using
          (raw_ack_cube E).2.1.le
      · exact cube_outer_tail_start E CP C
    have W : tailGrid a (a*c+r)=a*i := by rw [tailGrid,tailExp,←add_assoc,←outerExp,←X]
    have H := (cube_tail_reach E CA Start RP R).2 (W.symm ▸ Z)
    rw [W] at H
    have I : logend r < a := (Wilken2021.logend_le_self r).trans_lt R
    rw [show (2:O)=1+1 by norm_num,←add_assoc,mul_add_one,mul_add_one]
    exact (H.trans_lt ((add_lt_add_iff_left _).2 I)).trans_le le_self_add

theorem before_leading_grid {R : Rows} (hR : presents (· ≤ 2) false R)
    {a ξ z i : O} (AH : a ≤ nativeChainIndex 1) (E : IsEps a) (H : ackQ a ≤ muVal R a)
    (L : muVal R a < (ω:O)^(ackExp a*2)) (Q : ξ ≤ muVal R a)
    (B : z∈blockJBar R a ξ) (X : z=nuVal R a ξ+kappaVal R a*i) :
    i < ackExp a*2 := by
  have ap := (one_lt_of_eps E).pos
  obtain ⟨m,_,M⟩ := muVal_exists_opow hR (AH.trans_lt (nativeChainIndex_lt_A 1)) E
  have ML := (isNormal_opow one_lt_omega0).strictMono.lt_iff_lt.1 (M.symm.trans_lt L)
  have N : IsNormal (fun c : O=>outerExp a c) :=
    (isNormal_add_right _).comp (isNormal_mul_right ap)
  have Lim := NativeMuFirstLevel.eps_limit E ap
  obtain ⟨c,C,T⟩ := (N.lt_iff_exists_lt Lim).1 (ML.trans_eq (raw_lead_exp a).symm)
  have C' := Lim.add_one_lt C
  have CP : 0 < c+1 := (lt_add_one c).bot_lt
  have V := T.trans (N.strictMono (lt_add_one c))
  have K := cOuter_grid_before_threshold hR AH E CP C' H
    (M.trans_lt ((isNormal_opow one_lt_omega0).strictMono V)) Q B X
  exact K.trans ( (N.strictMono C').trans_eq (raw_lead_exp a))

/-- A row-one crossing of two subsequent row-two grid positions below the
leading cut can start only at the first cube, not somewhere between cubes. -/
theorem two_step_locates_first_cube {R : Rows} (hR : presents (· ≤ 2) false R)
    {a ξ p t q : O} (AH : a ≤ nativeChainIndex 1) (E : IsEps a) (H : ackQ a ≤ muVal R a)
    (L : muVal R a < (ω:O)^(ackExp a*2)) (Q : ξ ≤ muVal R a)
    (D : nuVal R a ξ+a*diagonalExp a ≤ p) (PT : p < t) (TQ : t < q)
    (RP : R 2 (nuVal R a ξ) p) (RT : R 2 (nuVal R a ξ) t) (RQ : R 2 (nuVal R a ξ) q)
    (Reach : R 1 p q) : p=nuVal R a ξ+a*ackExp a := by
  have AA := AH.trans_lt (nativeChainIndex_lt_A 1)
  have K := HeightStopsTernaryVeblen.kappa_fixed_of_eps_le_nativeChainIndex_one hR AH E
  obtain ⟨a1,ai⟩ := admissible_epsilon E
  have VD := (nuVal_mem_nuSet hR a1 AA ai Q).2.1
  have KP := (native_kappa_gt_one hR AA E).pos
  have PB := (rowTwo_nuVal_iff_mem_bar_dvd hR a1 AA ai Q).1 RP
  have TB := (rowTwo_nuVal_iff_mem_bar_dvd hR a1 AA ai Q).1 RT
  have QB := (rowTwo_nuVal_iff_mem_bar_dvd hR a1 AA ai Q).1 RQ
  obtain ⟨i,I⟩ := on_grid KP VD PB.2 (in_bar_lower PB.1)
  obtain ⟨j,J⟩ := on_grid KP VD TB.2 (in_bar_lower TB.1)
  obtain ⟨k,Z⟩ := on_grid KP VD QB.2 (in_bar_lower QB.1)
  have U := before_leading_grid hR AH E H L Q PB.1 I
  rw [K] at I J Z
  have A0 := (isNormal_mul_right a1.pos).strictMono
  have A1 : diagonalExp a ≤ i := A0.le_iff_le.1 ((add_le_add_iff_left _).1 (D.trans_eq I))
  have IJ : i < j := A0.lt_iff_lt.1 ((add_lt_add_iff_left _).1 (I.symm.trans_lt (PT.trans_eq J)))
  have JK : j < k := A0.lt_iff_lt.1 ((add_lt_add_iff_left _).1 (J.symm.trans_lt (TQ.trans_eq Z)))
  have Dp : 0 < diagonalExp a := by
    unfold diagonalExp cutExp
    exact (mul_pos a1.pos omega0_pos).trans_le le_self_add
  have IP : 0 < i := Dp.trans_le A1
  have GB : nuVal R a ξ+kappaVal R a*k+kappaVal R 0∈blockJBar R a ξ := by
    rw [K,kappaVal_zero hR,add_zero,←Z]
    exact QB.1
  have M := (native_grid_to_residual hR AA E Q (i:=i) (j:=k) IP
    (kappaVal_strictMono hR a1.pos AA) GB).1.1
  rw [kIndex_kappaVal hR (a1.pos.trans AA),kappaVal_zero hR,add_zero,K,←I,←Z] at M
  have RR : rel1 a (a*i) (a*k) := by simpa only [add_zero] using M Reach
  have IK : i+2 ≤ k := by
    rw [show (2:O)=1+1 by norm_num,←add_assoc]
    exact (add_le_add_left (add_one_le_of_lt IJ) 1).trans (add_one_le_of_lt JK)
  have No (T : a*k < a*(i+2)) : False := ((mul_le_mul_right IK a)).not_gt T
  rcases lt_trichotomy i (ackExp a) with LT|Eq|GT
  · exact (No (by simpa only [show (2:O)=1+1 by norm_num,←add_assoc] using
        pre_ack_grid_wall_bound E A1 LT _ RR)).elim
  · exact I.trans (by rw [Eq])
  · exact (No (raw_after_cube_before_next E GT U _ RR)).elim

#print axioms raw_after_cube_before_next
#print axioms before_leading_grid
#print axioms two_step_locates_first_cube
end
end LogicUnity.CrossRepo.DotWilkenLeadVertexRead
