import LogicUnity.CrossRepo.DotWilkenAckermannWeakComplete
import LogicUnity.CrossRepo.DotWilkenBridgeDisjointPacketExact
import LogicUnity.CrossRepo.DotWilkenBridgeSuccessorDegreeReverse
import LogicUnity.CrossRepo.DotWilkenOrdinaryWeakComplete
import LogicUnity.CrossRepo.DotWilkenFinitePlanesComplete
import LogicUnity.CrossRepo.WilkenLocationTwoTerms
import LogicUnity.CrossRepo.DotWilkenBridgeMixedBranchWeak

/-! Ordinary weak carriers below the first limit diagonal. -/

namespace LogicUnity.CrossRepo.DotWilkenNonweakPhaseGrid
open DotWilkenBridgePolyPhase hiding phase
open DotWilkenBridgePolyRooms hiding crest Room
open DotWilkenBridgeCarryNormalForm DotWilkenBridgeDisjointPacketExact
open DotWilkenBridgeNativeCellFold (in_bar_lower bar_bounds)
open RnCarlsonIncompressible DotWilkenBridgeGridCoordinates
open DotWilkenBridgePolyPhase (phase)
open RnKappaIndex RelativeKappaWallRecurrence
open DotWilkenBridgePolyDerivative
open DotWilkenBridgeFiniteGuardReflection
open DotWilkenAckermannFirstLocation DotWilkenAckermannEndpointRepaired
open DotWilkenTernaryTerminalComplete DotWilkenAckermannFirstComplete
open DotWilkenOrdinaryWeak (lowBlock)
open WilkenLocation DotWilkenLimitDiagonal DotWilkenLimitDiagonalAgreement DotWilkenFinitePlanesRanges DotWilkenFinitePlanesMu DotWilkenFinitePlanesComplete
open Ordinal Order OriginalProblems.Patterns Wilken2021
open scoped Ordinal Classical
open DotAnswerCoreWall (O)
open DotWilkenHeight RnKappaRecursion RnCarlsonRow2Recurrence
open DotWilkenBridgeStrictRoomCore DotWilkenBridgeStrictRoomOrder
open DotWilkenBridgeStrictRoomOvershootSolved DotWilkenBridgeStrictRoomClassification
open DotWilkenBridgeNativeSecondTower (G G_normal G_eps)
open DotWilkenBridgeNativeCycleLimitRoom DotWilkenBridgeWeakCycleOrder
open DotWilkenBridgeWeakCycleRoomOrder DotWilkenBridgeTransfiniteWeakOrder
open DotWilkenBridgeHighStarts
open AnswerCoreFirstChainThreshold
open DotWilkenBridgeLimitWeakSolved
open DotWilkenBridgeUniformRestartArithmetic DotWilkenBridgeUniformRestartLimit
open DotWilkenBridgeUniformRestartCore DotWilkenBridgeUniformRestartSuccessor
open DotWilkenBridgeUniformRestartOrder DotWilkenBridgeUniformRestartComparison
open DotWilkenBridgeUniformRestartReduction
open private prefixIso from LogicUnity.CrossRepo.DotWilkenBridgeUniformRestartReduction
open WilkenBridgeSecondTowerMuExact (secOmegaSuccZero)
open DotWilkenBridgeWeakDiagonalSolved DotWilkenBridgeWeakDiagonalConsequences
open DotWilkenBridgeMixedBranchArgument DotWilkenBridgeMixedBranchMu DotWilkenBridgeMixedBranchWall
open DotWilkenBridgeMixedCapGeometry DotWilkenBridgeMixedCapExact DotWilkenBridgeRankedCapRaw
open DotWilkenBridgeMixedRoomReduction DotWilkenBridgeMixedRoomOrder
open DotWilkenBridgeTransfiniteStrictWall DotWilkenBridgeNextCycleFull
open Wilken2021W98RecursiveEmptyScopeKappa
open Wilken2021W43CanonicalLambda (lambda_in_segment)
open Wilken2021W82CountableBlockKappaDepth
open Wilken2021W177CriticalKappaEvaluation (tracking_pair_from_state)
open DotWilkenBridgeLowKappaLinear (primaryBlock singletonScope)
open DotWilkenBridgeEpsilonGridIdentity DotWilkenBridgeNextEpsilonCone
open DotWilkenBridgeGlobalWall DotWilkenBridgeFullCommonNu
open DotWilkenBridgeFiniteBranchWallsTracking
open DotWilkenBridgeOrdinaryWallLogEnd
open DotWilkenBridgeSecondTowerTheta (Ω)
open HeightThetaSvo hiding O
open Wilken2021W22Witness hiding A
open DotWilkenBridgeMixedRoomCopy DotWilkenBridgeMixedRoomRead
open WilkenBridgeBelowBHOPriorElimination
open private omega_lt_epsilon from LogicUnity.CrossRepo.WilkenBridgeSecondTowerMuExact
noncomputable section
set_option maxHeartbeats 5500000

open DotWilkenBridgeMixedRoomRecurrence DotWilkenBridgeMixedRoomRank DotWilkenBridgeMixedRoomWall
open DotWilkenBridgeMixedBranchLocal (logend_add_tail)


open private logend_eq_of_last_power from LogicUnity.CrossRepo.DotWilkenHeightLowRhoBridge
open private first_coeff_mul_add_base from LogicUnity.CrossRepo.DotWilkenHeightCyclePower

open DotAnswerCoreWall (A rel1 admissible_epsilon native_kappa_gt_one)
open DotWilkenBridgeHigherPhaseBar (width_of_folded_power)
open DotWilkenThirdDiagonalRoom (modeExp_pos)
open DotWilkenHeight (relative_cycle_wall_mul_nat relative_grid_restart_lh relative_cell_classifier)

def lowExp (a : O) (n : ℕ) : O := a*((n+1:ℕ):O)
def lowGridExp (n : ℕ) (a δ : O) : O := lowExp a n+modeExp δ
def lowMode (n : ℕ) (a δ : O) : O := (ω:O)^lowGridExp n a δ
def lowGrid (n : ℕ) (a δ : O) : O := a*lowGridExp n a δ
def lowCrest (n : ℕ) (R : Rows) (a δ : O) : O := nuVal R a (lowMode n a δ)+lowGrid n a δ
def LowHost (n : ℕ) (R : Rows) (δ a : O) : Prop :=
  δ<a ∧ a≤nativeChainIndex 1 ∧ IsEps a ∧ lowMode n a δ≤muVal R a
def LowRoom (n : ℕ) (R : Rows) (a δ r : O) : Prop := r<a ∧ lowCrest n R a δ+r≤lhVal a

theorem low_mode_phase {a : O} (E : IsEps a) (n : ℕ) (δ : O) :
    lowMode n a δ=phase a (n+1) (modeExp δ) :=
  (phase_power E (n+1) (modeExp δ)).symm

theorem low_exp_lt_omega {a δ : O} (E : IsEps a) (D : δ<a) (n : ℕ) :
    lowGridExp n a δ<a*ω :=
  exponent_lt_corridor E (n+1) (modeExp_lt E D)

theorem low_grid_width {R : Rows} (hR : presents (·≤2) false R)
    {a δ : O} (AA : a<A) (E : IsEps a) (D : δ<a) {n : ℕ}
    (Q : lowMode n a δ<muVal R a) :
    nuWidth R a (lowMode n a δ)=kappaVal R a*(lowGridExp n a δ+1) := by
  change nuWidth R a ((ω:O)^lowGridExp n a δ)=_
  exact width_of_folded_power hR AA E (low_exp_lt_omega E D n) Q

theorem low_grid_room_bar {R : Rows} (hR : presents (·≤2) false R)
    {a δ r p : O} (AH : a≤nativeChainIndex 1) (E : IsEps a) (D : δ<a) {n : ℕ}
    (Q : lowMode n a δ≤muVal R a) (H : LowRoom n R a δ r)
    (L : nuVal R a (lowMode n a δ)≤p) (U : p≤lowCrest n R a δ+r) :
    p∈blockJBar R a (lowMode n a δ) := by
  have AA := AH.trans_lt (nativeChainIndex_lt_A 1)
  have K := HeightStopsTernaryVeblen.kappa_fixed_of_eps_le_nativeChainIndex_one hR AH E
  unfold blockJBar
  rcases Q.lt_or_eq with N|T
  · rw [if_pos N]
    have U0 := nuWidth_endpoint hR AA E N
    rw [low_grid_width hR AA E D N,K,mul_add_one,←add_assoc] at U0
    exact ⟨L,(U.trans_lt ((add_lt_add_iff_left _).2 H.1)).trans_eq U0⟩
  · rw [if_neg T.not_lt]
    exact ⟨L,U.trans H.2⟩

theorem low_room_all_of_strict {R : Rows} (hR : presents (·≤2) false R)
    {a δ r : O} (AH : a≤nativeChainIndex 1) (E : IsEps a) (D : δ<a) {n : ℕ}
    (Q : lowMode n a δ<muVal R a) (R0 : r<a) : LowRoom n R a δ r := by
  have AA := AH.trans_lt (nativeChainIndex_lt_A 1)
  have K := HeightStopsTernaryVeblen.kappa_fixed_of_eps_le_nativeChainIndex_one hR AH E
  obtain ⟨a1,ai⟩ := admissible_epsilon E
  have U0 := nuWidth_endpoint hR AA E Q
  rw [low_grid_width hR AA E D Q,K,mul_add_one,←add_assoc] at U0
  have L : lowCrest n R a δ+r<nuVal R a (lowMode n a δ+1) :=
    ((add_lt_add_iff_left _).2 R0).trans_eq U0
  exact ⟨R0,L.le.trans (nuVal_mem_nuSet hR a1 AA ai (add_one_le_of_lt Q)).1.2⟩

theorem low_grid_terminal_geometry {R : Rows} (hR : presents (·≤2) false R)
    {a δ : O} (AH : a≤nativeChainIndex 1) (E : IsEps a) (D : δ<a) {n : ℕ}
    (Q : muVal R a=lowMode n a δ) :
    ∃ r<a,lhVal a=lowCrest n R a δ+r := by
  have AA := AH.trans_lt (nativeChainIndex_lt_A 1)
  have K := HeightStopsTernaryVeblen.kappa_fixed_of_eps_le_nativeChainIndex_one hR AH E
  have D' := modeExp_lt E D
  have Q' := (low_mode_phase E n δ).symm.trans Q.symm
  obtain ⟨r,R,J⟩ := phase_terminal_wall_residue hR AA E (modeExp_pos δ) D' Q'
  rw [DotWilkenBridgePolyRooms.crest,←low_mode_phase E n δ,K] at J
  exact ⟨r,R.trans_eq K,J⟩

theorem low_grid_read {R : Rows} (hR : presents (·≤2) false R)
    {a δ ξ p j : O} (AH : a≤nativeChainIndex 1) (E : IsEps a) {n : ℕ} (D : δ<a)
    (Low : lowMode n a 0≤muVal R a) (Small : muVal R a≤lowMode n a δ)
    (Q : ξ≤muVal R a) (P : R 2 (nuVal R a ξ) p)
    (G : p=nuVal R a ξ+kappaVal R a*j) :
    j≤lowGridExp n a δ ∧ (j=lowGridExp n a δ→ξ=muVal R a ∧ muVal R a=lowMode n a δ) := by
  have AA := AH.trans_lt (nativeChainIndex_lt_A 1)
  have K := HeightStopsTernaryVeblen.kappa_fixed_of_eps_le_nativeChainIndex_one hR AH E
  obtain ⟨a1,ai⟩ := admissible_epsilon E
  let v := nuVal R a ξ
  have PB := (rowTwo_nuVal_iff_mem_bar_dvd hR a1 AA ai Q).1 P
  obtain ⟨u,_,M⟩ := muVal_exists_opow hR AA E
  let F := (isNormal_opow one_lt_omega0).strictMono
  have L : lowExp a n+1≤u := F.le_iff_le.1 (by
    have L' := Low.trans_eq M
    rwa [lowMode,lowGridExp,modeExp,if_pos omega0_pos,zero_add] at L')
  have U : u≤lowGridExp n a δ := F.le_iff_le.1 (M.symm.trans_le Small)
  have W := low_exp_lt_omega E D n
  have UA := U.trans_lt W
  rcases Q.lt_or_eq with NT|T
  · have BC : j<u := by
      rcases eq_zero_or_pos ξ with rfl|XP
      · have Z := lh2_nuVal_zero hR a1 AA ai
        have Y := (isLhK_two_lh2_of_mem_compI hR AA (nuVal_mem_nuSet hR a1 AA ai NT.le).1).2 _ P
        have G' := G
        rw [nuVal_zero hR a1 AA ai] at G'
        rw [Z,G'] at Y
        have Eq : j=0 := nonpos_iff_eq_zero.1 ((mul_le_mul_iff_right₀ (native_kappa_gt_one hR AA E).pos).1
          ((add_le_add_iff_left _).1 (by rw [mul_zero,add_zero]; exact Y)))
        exact Eq ▸ (lt_add_one (lowExp a n)).bot_lt.trans_le L
      · have H := opow_logend XP.ne'
        have I := tEnd_le XP.ne'
        change (lastSplit ξ).2≤ξ at I
        rw [←H] at I
        have D := F.lt_iff_lt.1 (I.trans_lt (NT.trans_eq M))
        have Cap := powerCap_first_cycles hR AA E (D.trans UA) (I.trans_lt NT)
        have LC := native_lh2_from_powerCap_at_exponent hR AA E NT XP rfl Cap
        have Y := (isLhK_two_lh2_of_mem_compI hR AA (nuVal_mem_nuSet hR a1 AA ai NT.le).1).2 _ P
        rw [LC,G] at Y
        exact ((mul_le_mul_iff_right₀ (native_kappa_gt_one hR AA E).pos).1 ((add_le_add_iff_left _).1 Y)).trans_lt D
    exact ⟨BC.le.trans U,fun J=>(BC.not_ge (J.symm ▸ U)).elim⟩
  obtain ⟨r,Ur⟩ := exists_add_of_le ((le_self_add : lowExp a n≤lowExp a n+1).trans L)
  have RP : 0<r := zero_lt_one.trans_le ((add_le_add_iff_left _).1 (L.trans_eq Ur))
  have RA : r<a := ((add_le_add_iff_left _).1 (Ur.symm.trans_le U)).trans_lt (modeExp_lt E D)
  have MC : phase a (n+1) r=muVal R a := (phase_power E _ _).trans ((congrArg ((ω:O)^·) Ur).symm.trans M.symm)
  obtain ⟨b,B,WB⟩ := phase_terminal_wall_residue hR AA E RP RA MC
  have WB' : lhVal a=v+kappaVal R a*u+b := by
    rw [WB,DotWilkenBridgePolyRooms.crest,MC,←T]
    change v+kappaVal R a*(lowExp a n+r)+b=_
    rw [←Ur]
  have P' : p≤lhVal a := ((mem_compI_iff_exists_blockJBar hR a1 AA ai).2 ⟨ξ,Q,PB.1⟩).2
  have H : j<u+1 := (mul_lt_mul_iff_right₀ (native_kappa_gt_one hR AA E).pos).1
    ((add_lt_add_iff_left _).1 (G.symm.trans_lt (P'.trans_lt (by
      rw [WB',mul_add_one,←add_assoc]; exact (add_lt_add_iff_left _).2 B))))
  have H' := Order.lt_add_one_iff.1 H
  exact ⟨H'.trans U,fun J=>⟨T,M.trans (congrArg ((ω:O)^·) ((J.symm ▸ H').antisymm' U))⟩⟩

theorem finite_restart_crest {a : O} (E : IsEps a) (n : ℕ) :
    a*(a+1)*((n+1:ℕ):O)=a*(lowExp a n+1) := by
  have L := (principal_of_eps E).add_eq_right (one_lt_of_eps E)
  rw [mul_assoc,show ((n+1:ℕ):O)=(n:O)+1 from Nat.cast_succ n,mul_add_one,←add_assoc,
    first_coeff_mul_add_base L n,lowExp]

theorem low_raw_tail {a d : O} (E : IsEps a) (DP : 0<d) (D : d<a) (n : ℕ) :
    ReachWall (rel1 a) (a*(lowExp a n+d)) (a*(lowExp a n+d)+logend d) := by
  have a1 := one_lt_of_eps E
  have Lim := NativeMuFirstLevel.eps_limit E a1.pos
  obtain ⟨s,S⟩ := exists_add_of_le (one_le_iff_pos.2 DP)
  let b := a*(lowExp a n+1)
  have B : Wall (rel1 a) b := by
    change Wall (rel1 a) (a*(lowExp a n+1))
    rw [←finite_restart_crest E n]
    exact relative_cycle_wall_mul_nat E (n+1)
  have T : a*(lowExp a n+d)=b+a*s := by rw [S,←add_assoc,mul_add]
  have SD : s<a := (le_add_self.trans_eq S.symm).trans_lt D
  have Log : logend d=logend s := by rw [S,DotWilkenFinitePlanesWall.logend_one_add]
  rw [T,Log,add_assoc]
  apply relative_grid_restart_lh a1.pos (dvd_mul_right _ _) B
  rcases eq_zero_or_pos s with rfl|SP
  · rw [mul_zero,show logend (0:O)=0 by simp [logend],add_zero]
    exact rel_isLh_zero a1.pos
  · obtain ⟨k,m,L⟩ := exact_last_power SP
    have M : logend s=k := logend_eq_of_last_power L
    rw [M]
    exact (relative_cell_classifier Lim (SD.trans_eq E.symm) SP k m L).2

#print axioms low_grid_read
#print axioms low_raw_tail
end
end LogicUnity.CrossRepo.DotWilkenNonweakPhaseGrid
