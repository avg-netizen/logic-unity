import LogicUnity.CrossRepo.DotWilkenFinitePlanesComplete
import LogicUnity.CrossRepo.WilkenLocationTwoTerms
import LogicUnity.CrossRepo.DotWilkenBridgeMixedBranchWeak

/-! Ordinary weak carriers below the first limit diagonal. -/

namespace LogicUnity.CrossRepo.DotWilkenOrdinaryWeak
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
open Wilken2021W22Witness
open DotWilkenBridgeMixedRoomCopy DotWilkenBridgeMixedRoomRead
open WilkenBridgeBelowBHOPriorElimination
open private omega_lt_epsilon from LogicUnity.CrossRepo.WilkenBridgeSecondTowerMuExact
noncomputable section
set_option maxHeartbeats 5500000

def lowBlock (δ : O) (D : δ<Ω) : WilkenLocation.Block where
  coeffs := [ω,δ]
  arg := phaseArg δ
  f := phaseB δ
  bound := by
    simp only [List.mem_cons,List.not_mem_nil,or_false]
    rintro c (rfl|rfl)
    · exact omega0_lt_Ω₁
    · exact D
  nonzero := ⟨ω,by simp,omega0_ne_zero⟩
  dvd := dvd_mul_right _ _
  eq_poly := phaseArg_poly δ
  eq_V := phaseB_V δ
  normal := phaseB_normal δ
  eps := phaseB_eps δ

theorem low_argument {δ i : O} (D : δ<phaseB δ i) (B : phaseB δ i<limitVertex)
    (I : i<phaseB δ i) :
    argD stdΩ (phaseB δ i)=phaseArg δ ∧ zetaDeg stdΩ (phaseB δ i)=logend i := by
  have bound : phaseB δ i<Ω :=
    ((B.trans limitVertex_svo).trans svo_lt_oneInf).trans (oneInf_lt stdLadder)
  have base : δ≤phaseB δ 0 :=
    (isNormal_veblenWith_zero G_normal (one_lt_of_eps (G_eps 0)).pos).strictMono.id_le δ
  refine (lowBlock δ (D.trans bound)).zeta_and_arg_above bound ?_ ?_ I
  · change ∀ c∈([ω,δ] : List O),c≤phaseB δ 0
    simp only [List.mem_cons,List.not_mem_nil,or_false]
    rintro c (rfl|rfl)
    · exact (omega_lt_epsilon (phaseB_eps _ _)).le
    · exact base
  · change ∀ c∈([ω,δ] : List O),c<phaseB δ i
    simp only [List.mem_cons,List.not_mem_nil,or_false]
    rintro c (rfl|rfl)
    · exact omega_lt_epsilon (phaseB_eps _ _)
    · exact D

theorem low_mu_lambda {δ i : O}
    (D0 : δ<phaseB δ i) (B : phaseB δ i<limitVertex) (I : i<phaseB δ i) :
    let a := phaseB δ i
    muBase 1 a=mixedIndex a δ ∧
      lambdaOp stdΩ (baseΩ a) a=a*cutExp a δ+logend i := by
  let a := phaseB δ i
  have E := phaseB_eps δ i
  have aI := (B.trans limitVertex_svo).trans svo_lt_oneInf
  obtain ⟨AD,Z⟩ := low_argument D0 B I
  have Mu := repaired_mu_of_mixed_branch_argument E D0 aI AD
  refine ⟨Mu,?_⟩
  let L := stdLadder
  let M := baseLadder (.inr E)
  have AI : a < infOp 1 := by rwa [infOp_one]
  have T : IsTheta0 stdΩ a := by
    simpa only [baseΩ_one] using evalTheta (.inl rfl : IsE1 (1:O)) (epsP₁₉ E)
      (one_lt_of_eps E).le AI
  have Nz : argD stdΩ a≠0 := AD.trans_ne (mul_pos Ω₁_pos
    ((mul_pos Ω₁_pos omega0_pos).trans_le le_self_add)).ne'
  have P : muOp stdΩ (baseΩ a) a=mixedIndex a δ := by
    simpa only [muBase,baseΩ_one] using Mu
  rw [(lemma_3_14a L M (baseΩ_zero a) T Nz).2,P,repaired_mixed_branch_rho E D0,Z]

#print axioms lowBlock
#print axioms low_argument
#print axioms low_mu_lambda
end
end LogicUnity.CrossRepo.DotWilkenOrdinaryWeak
