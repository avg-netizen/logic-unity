import LogicUnity.CrossRepo.DotWilkenAckermannWeakComplete
import LogicUnity.CrossRepo.DotWilkenBridgeDisjointPacketExact
import LogicUnity.CrossRepo.DotWilkenBridgeSuccessorDegreeReverse
import LogicUnity.CrossRepo.DotWilkenOrdinaryWeakComplete
import LogicUnity.CrossRepo.DotWilkenFinitePlanesComplete
import LogicUnity.CrossRepo.WilkenLocationTwoTerms
import LogicUnity.CrossRepo.DotWilkenBridgeMixedBranchWeak

/-! Binary phase geometry: no outer polynomial term. -/

namespace LogicUnity.CrossRepo.DotWilkenBinaryPhaseGrid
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

def binGridExp (n : ℕ) (a δ : O) : O := modeExp δ
def binMode (n : ℕ) (a δ : O) : O := (ω:O)^binGridExp n a δ
def binGrid (n : ℕ) (a δ : O) : O := a*binGridExp n a δ
def binCrest (n : ℕ) (R : Rows) (a δ : O) : O := nuVal R a (binMode n a δ)+binGrid n a δ
def BinHost (n : ℕ) (R : Rows) (δ a : O) : Prop :=
  δ<a ∧ a≤nativeChainIndex 1 ∧ IsEps a ∧ binMode n a δ≤muVal R a
def BinRoom (n : ℕ) (R : Rows) (a δ r : O) : Prop := r<a ∧ binCrest n R a δ+r≤lhVal a

theorem bin_mode_phase {a : O} (E : IsEps a) (n : ℕ) (δ : O) :
    binMode n a δ=phase a 0 (modeExp δ) :=
  by simpa only [binMode,binGridExp,Nat.cast_zero,mul_zero,zero_add] using (phase_power E 0 (modeExp δ)).symm

theorem bin_exp_lt_omega {a δ : O} (E : IsEps a) (D : δ<a) (n : ℕ) :
    binGridExp n a δ<a*ω :=
  by simpa [binGridExp] using (exponent_lt_corridor E 0 (modeExp_lt E D))

theorem bin_grid_width {R : Rows} (hR : presents (·≤2) false R)
    {a δ : O} (AA : a<A) (E : IsEps a) (D : δ<a) {n : ℕ}
    (Q : binMode n a δ<muVal R a) :
    nuWidth R a (binMode n a δ)=kappaVal R a*(binGridExp n a δ+1) := by
  change nuWidth R a ((ω:O)^binGridExp n a δ)=_
  exact width_of_folded_power hR AA E (bin_exp_lt_omega E D n) Q

theorem bin_grid_room_bar {R : Rows} (hR : presents (·≤2) false R)
    {a δ r p : O} (AH : a≤nativeChainIndex 1) (E : IsEps a) (D : δ<a) {n : ℕ}
    (Q : binMode n a δ≤muVal R a) (H : BinRoom n R a δ r)
    (L : nuVal R a (binMode n a δ)≤p) (U : p≤binCrest n R a δ+r) :
    p∈blockJBar R a (binMode n a δ) := by
  have AA := AH.trans_lt (nativeChainIndex_lt_A 1)
  have K := HeightStopsTernaryVeblen.kappa_fixed_of_eps_le_nativeChainIndex_one hR AH E
  unfold blockJBar
  rcases Q.lt_or_eq with N|T
  · rw [if_pos N]
    have U0 := nuWidth_endpoint hR AA E N
    rw [bin_grid_width hR AA E D N,K,mul_add_one,←add_assoc] at U0
    exact ⟨L,(U.trans_lt ((add_lt_add_iff_left _).2 H.1)).trans_eq U0⟩
  · rw [if_neg T.not_lt]
    exact ⟨L,U.trans H.2⟩

theorem bin_room_all_of_strict {R : Rows} (hR : presents (·≤2) false R)
    {a δ r : O} (AH : a≤nativeChainIndex 1) (E : IsEps a) (D : δ<a) {n : ℕ}
    (Q : binMode n a δ<muVal R a) (R0 : r<a) : BinRoom n R a δ r := by
  have AA := AH.trans_lt (nativeChainIndex_lt_A 1)
  have K := HeightStopsTernaryVeblen.kappa_fixed_of_eps_le_nativeChainIndex_one hR AH E
  obtain ⟨a1,ai⟩ := admissible_epsilon E
  have U0 := nuWidth_endpoint hR AA E Q
  rw [bin_grid_width hR AA E D Q,K,mul_add_one,←add_assoc] at U0
  have L : binCrest n R a δ+r<nuVal R a (binMode n a δ+1) :=
    ((add_lt_add_iff_left _).2 R0).trans_eq U0
  exact ⟨R0,L.le.trans (nuVal_mem_nuSet hR a1 AA ai (add_one_le_of_lt Q)).1.2⟩

theorem bin_grid_terminal_geometry {R : Rows} (hR : presents (·≤2) false R)
    {a δ : O} (AH : a≤nativeChainIndex 1) (E : IsEps a) (D : δ<a) {n : ℕ}
    (Q : muVal R a=binMode n a δ) :
    ∃ r<a,lhVal a=binCrest n R a δ+r := by
  have AA := AH.trans_lt (nativeChainIndex_lt_A 1)
  have K := HeightStopsTernaryVeblen.kappa_fixed_of_eps_le_nativeChainIndex_one hR AH E
  have D' := modeExp_lt E D
  have Q' := (bin_mode_phase E n δ).symm.trans Q.symm
  obtain ⟨r,R,J⟩ := phase_terminal_wall_residue hR AA E (modeExp_pos δ) D' Q'
  rw [DotWilkenBridgePolyRooms.crest,←bin_mode_phase E n δ,K] at J
  exact ⟨r,R.trans_eq K,by simpa [binCrest,binGrid,binGridExp] using J⟩

theorem bin_grid_read {R : Rows} (hR : presents (·≤2) false R)
    {a δ ξ p j : O} (AH : a≤nativeChainIndex 1) (E : IsEps a) {n : ℕ} (D : δ<a)
    (Low : binMode n a 0≤muVal R a) (Small : muVal R a≤binMode n a δ)
    (Q : ξ≤muVal R a) (P : R 2 (nuVal R a ξ) p)
    (G : p=nuVal R a ξ+kappaVal R a*j) :
    j≤binGridExp n a δ ∧ (j=binGridExp n a δ→ξ=muVal R a ∧ muVal R a=binMode n a δ) := by
  have AA := AH.trans_lt (nativeChainIndex_lt_A 1)
  have K := HeightStopsTernaryVeblen.kappa_fixed_of_eps_le_nativeChainIndex_one hR AH E
  obtain ⟨a1,ai⟩ := admissible_epsilon E
  let v := nuVal R a ξ
  have PB := (rowTwo_nuVal_iff_mem_bar_dvd hR a1 AA ai Q).1 P
  obtain ⟨u,_,M⟩ := muVal_exists_opow hR AA E
  let F := (isNormal_opow one_lt_omega0).strictMono
  have L : 1≤u := F.le_iff_le.1 (by
    have L' := Low.trans_eq M
    rwa [binMode,binGridExp,modeExp,if_pos omega0_pos,zero_add] at L')
  have U : u≤binGridExp n a δ := F.le_iff_le.1 (M.symm.trans_le Small)
  have W := bin_exp_lt_omega E D n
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
        exact Eq ▸ zero_lt_one.trans_le L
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
  have UP : 0<u := zero_lt_one.trans_le L
  have UB : u<a := U.trans_lt (modeExp_lt E D)
  have MC : phase a 0 u=muVal R a := (phase_power E _ _).trans (by simpa only [Nat.cast_zero,mul_zero,zero_add] using M.symm)
  obtain ⟨b,B,WB⟩ := phase_terminal_wall_residue hR AA E UP UB MC
  have WB' : lhVal a=v+kappaVal R a*u+b := by
    rw [WB,DotWilkenBridgePolyRooms.crest,MC,←T]
    simp [v]
  have P' : p≤lhVal a := ((mem_compI_iff_exists_blockJBar hR a1 AA ai).2 ⟨ξ,Q,PB.1⟩).2
  have H : j<u+1 := (mul_lt_mul_iff_right₀ (native_kappa_gt_one hR AA E).pos).1
    ((add_lt_add_iff_left _).1 (G.symm.trans_lt (P'.trans_lt (by
      rw [WB',mul_add_one,←add_assoc]; exact (add_lt_add_iff_left _).2 B))))
  have H' := Order.lt_add_one_iff.1 H
  exact ⟨H'.trans U,fun J=>⟨T,M.trans (congrArg ((ω:O)^·) ((J.symm ▸ H').antisymm' U))⟩⟩

theorem bin_raw_tail {a d : O} (E : IsEps a) (DP : 0<d) (D : d<a) (n : ℕ) :
    ReachWall (rel1 a) (a*d) (a*d+logend d) := by
  obtain ⟨k,m,L⟩ := exact_last_power DP
  have M : logend d=k := logend_eq_of_last_power L
  rw [M]
  exact (relative_cell_classifier (NativeMuFirstLevel.eps_limit E (one_lt_of_eps E).pos)
    (D.trans_eq E.symm) DP k m L).2

#print axioms bin_grid_read
#print axioms bin_raw_tail
end
end LogicUnity.CrossRepo.DotWilkenBinaryPhaseGrid
