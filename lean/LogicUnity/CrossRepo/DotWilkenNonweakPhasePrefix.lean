import LogicUnity.CrossRepo.DotWilkenNonweakPhaseGrid
import LogicUnity.CrossRepo.DotWilkenSuccessorOuterRank
import LogicUnity.CrossRepo.DotWilkenBridgeDisjointPacketExact
import LogicUnity.CrossRepo.DotWilkenBridgeSuccessorDegreeReverse
import LogicUnity.CrossRepo.DotWilkenOrdinaryWeakComplete
import LogicUnity.CrossRepo.DotWilkenFinitePlanesComplete
import LogicUnity.CrossRepo.WilkenLocationTwoTerms
import LogicUnity.CrossRepo.DotWilkenBridgeMixedBranchWeak

/-! Ordinary weak carriers below the first limit diagonal. -/

namespace LogicUnity.CrossRepo.DotWilkenNonweakPhasePrefix
open DotWilkenNonweakPhaseGrid DotWilkenBridgeWideTailGeometry
open DotWilkenCompositeCoefficientSupport
open DotWilkenBridgeMarkedNativeCut (native_marked_carry_at_restart)
open DotWilkenBridgePacketDescent (no_proper_three_chain_below_native_first_host)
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


def LowPrefix (R : Rows) (n : ℕ) (x j t : O) : Prop :=
  Disjoint R (n+1) x j ∧ x<j ∧ j≤t ∧ R 2 x j ∧ R 1 x t

theorem low_prefix_bounds {R : Rows} {n : ℕ} {x j t : O} (P : LowPrefix R n x j t) :
    x<j ∧ j≤t ∧ R 2 x j ∧ R 1 x t := by

  exact P.2

theorem low_prefix_support {R : Rows} {n : ℕ} {x j t : O} (P : LowPrefix R n x j t) :
    ∃ U : Finset O,x∈U ∧ j∈U ∧ t∈U ∧ (∀ p∈U,x≤p ∧ p≤t) ∧
      ∀ f : O→O,IsCovering R U f → LowPrefix R n (f x) (f j) (f t) := by
  obtain ⟨⟨x0,y0,W,G⟩,XJ,JT,RJ,RT⟩ := P
  let S := ((Finset.univ.image x0)∪(Finset.univ.image y0))
  let U := insert x (insert j (insert t S))
  have X : x∈U := by simp [U]
  have J : j∈U := by simp [U]
  have T : t∈U := by simp [U]
  have XX (i : Fin (n+1)) : x0 i∈U := by simp [U,S]
  have YY (i : Fin (n+1)) : y0 i∈U := by simp [U,S]
  refine ⟨U,X,J,T,?_,?_⟩
  · intro p H
    simp only [U,S,Finset.mem_insert,Finset.mem_union,Finset.mem_image] at H
    rcases H with rfl|rfl|rfl|(⟨i,_,rfl⟩|⟨i,_,rfl⟩)
    · exact ⟨le_rfl,XJ.le.trans JT⟩
    · exact ⟨XJ.le,JT⟩
    · exact ⟨XJ.le.trans JT,le_rfl⟩
    · exact ⟨(W i).1.le,(W i).2.1.le.trans ((W i).2.2.1.trans JT)⟩
    · exact ⟨((W i).1.trans (W i).2.1).le,(W i).2.2.1.trans JT⟩
  · intro f F
    refine ⟨⟨f∘x0,f∘y0,?_,fun i j H=>F.1 _ (YY i) _ (XX j) (G i j H)⟩,
      F.1 _ X _ J XJ,cover_mono_le F J T JT,F.2.2 _ X _ J RJ,F.2.1 _ X _ T RT⟩
    intro i
    obtain ⟨L,M,B,R1,R2,R3⟩ := W i
    exact ⟨F.1 _ X _ (XX i) L,F.1 _ (XX i) _ (YY i) M,cover_mono_le F (YY i) J B,
      F.2.2 _ X _ (XX i) R1,F.2.2 _ X _ (YY i) R2,F.2.1 _ (XX i) _ (YY i) R3⟩

theorem low_prefix_actual {R : Rows} (hR : presents (·≤2) false R)
    {a δ r : O} {n : ℕ} (H : LowHost n R δ a) (Room : LowRoom n R a δ r) :
    let ξ := lowMode n a δ
    let v := nuVal R a ξ
    LowPrefix R n v (v+a*(lowExp a n+1)) (lowCrest n R a δ+r) := by
  obtain ⟨D,AH,E,Q⟩ := H
  have AA := AH.trans_lt (nativeChainIndex_lt_A 1)
  have K := HeightStopsTernaryVeblen.kappa_fixed_of_eps_le_nativeChainIndex_one hR AH E
  obtain ⟨a1,ai⟩ := admissible_epsilon E
  let ξ := lowMode n a δ
  let v := nuVal R a ξ
  let g (i : O) := v+a*i
  let j := g (lowExp a n+1)
  let t := lowCrest n R a δ+r
  have Gm : StrictMono g := fun _ _ L=>(add_lt_add_iff_left _).2 ((isNormal_mul_right a1.pos).strictMono L)
  have Z : g 0=v := by simp [g]
  have G (i : O) (H : i≤lowExp a n+1) : g i∈blockJBar R a ξ :=
    low_grid_room_bar hR AH E D Q Room le_self_add ((Gm.monotone
      (H.trans ((add_le_add_iff_left _).2 (one_le_iff_pos.2 (modeExp_pos δ))))).trans le_self_add)
  have Va : a∣v := (congrArg (fun k=>k∣v) K).mp (nuVal_mem_nuSet hR a1 AA ai Q).2.1
  have Row (i : O) (H : i≤lowExp a n+1) : R 2 v (g i) :=
    (rowTwo_nuVal_iff_mem_bar_dvd hR a1 AA ai Q).2 ⟨G i H,by rw [K]; exact dvd_add Va (dvd_mul_right _ _)⟩
  let u (i : Fin (n+1)) : O := a*((i.val+1:ℕ):O)
  have uL (i : Fin (n+1)) : u i≤lowExp a n :=
    mul_le_mul_right (by exact_mod_cast Nat.succ_le_of_lt i.isLt) a
  have up (i : Fin (n+1)) : 0<u i := mul_pos a1.pos (by exact_mod_cast Nat.succ_pos i.val)
  have u1 (i : Fin (n+1)) : u i+1≤lowExp a n+1 := add_le_add_left (uL i) 1
  have Xp : 0<lowExp a n := mul_pos a1.pos (by exact_mod_cast Nat.succ_pos n)
  have JV : j≤t := (Gm.monotone ((add_le_add_iff_left _).2 (one_le_iff_pos.2 (modeExp_pos δ)))).trans le_self_add
  have TB : t∈blockJBar R a ξ :=
    low_grid_room_bar hR AH E D Q Room (le_self_add.trans le_self_add) le_rfl
  refine ⟨⟨(fun i=>g (u i)),(fun i=>g (u i+1)),?_,?_⟩,
    Z.symm.trans_lt (Gm (lt_add_one _).bot_lt),JV,Row _ le_rfl,bar_rowone hR a1 AA ai Q TB⟩
  · intro i
    have B : DotWilkenBridgeMarkedNativeCut.cutGrid R a ξ (u i+1)∈blockJBar R a ξ := by
      simpa only [DotWilkenBridgeMarkedNativeCut.cutGrid,K] using G _ (u1 i)
    exact ⟨Z.symm.trans_lt (Gm (up i)),Gm (lt_add_one _),Gm.monotone (u1 i),
      Row _ ((lt_add_one _).le.trans (u1 i)),Row _ (u1 i),by
        simpa only [g,DotWilkenBridgeMarkedNativeCut.cutGrid,K] using (native_marked_carry_at_restart hR AA E Q i.val B).1⟩
  · intro i k IK
    apply Gm
    have L : u i≤a*(k.val:O) := mul_le_mul_right (by exact_mod_cast Nat.succ_le_of_lt IK) a
    change u i+1<a*((k.val+1:ℕ):O)
    rw [Nat.cast_succ,mul_add_one]
    exact (add_le_add_left L 1).trans_lt ((add_lt_add_iff_left _).2 a1)

theorem low_prefix_read {R : Rows} (hR : presents (·≤2) false R)
    {a ξ j t : O} (AH : a≤nativeChainIndex 1) (E : IsEps a) (Q : ξ≤muVal R a)
    {n : ℕ} (P : LowPrefix R n (nuVal R a ξ) j t) :
    lowMode n a 0≤muVal R a ∧ nuVal R a ξ+a*(lowExp a n+1)≤j := by
  have AA := AH.trans_lt (nativeChainIndex_lt_A 1)
  have K := HeightStopsTernaryVeblen.kappa_fixed_of_eps_le_nativeChainIndex_one hR AH E
  obtain ⟨a1,ai⟩ := admissible_epsilon E
  have Q0 := raw_disjoint_at_nu_forces_phase hR AA E Q (Nat.succ_pos n) P.1
  have M : lowMode n a 0=phase a (n+1) 1 := by
    rw [low_mode_phase E,modeExp,if_pos omega0_pos,zero_add]
  refine ⟨M.trans_le Q0,le_of_not_gt fun Sm=>?_⟩
  let v := nuVal R a ξ
  let g (i : O) := v+a*i
  obtain ⟨x,y,H,L⟩ := P.1
  have KP := (native_kappa_gt_one hR AA E).pos
  have Vd := (nuVal_mem_nuSet hR a1 AA ai Q).2.1
  have Grid {q} (U : R 2 v q) :
      ∃ k,q=g k := by
    have B := (rowTwo_nuVal_iff_mem_bar_dvd hR a1 AA ai Q).1 U
    obtain ⟨k,H⟩ := DotAnswerCoreWall.on_grid KP Vd B.2 (in_bar_lower B.1)
    exact ⟨k,H.trans (congrArg (fun k':O=>v+k'*k) K)⟩
  choose u U using fun i=>Grid (H i).2.2.2.1
  choose w W using fun i=>Grid (H i).2.2.2.2.1
  have Gm : StrictMono g := fun _ _ L=>(add_lt_add_iff_left _).2 ((isNormal_mul_right a1.pos).strictMono L)
  have G0 : g 0=v := by simp [g]
  have XP (i) : 0<u i := Gm.lt_iff_lt.1 (G0.trans_lt ((H i).1.trans_eq (U i)))
  have UW (i) : u i<w i := Gm.lt_iff_lt.1 ((U i).symm.trans_lt ((H i).2.1.trans_eq (W i)))
  have Wb (i) : w i<lowExp a n+1 := Gm.lt_iff_lt.1 ((W i).symm.trans_lt ((H i).2.2.1.trans_lt Sm))
  have F0 (i) : w i<a*ω := (Wb i).trans_le (by
    have N := low_exp_lt_omega E (δ:=0) a1.pos n
    simpa only [lowGridExp,modeExp,if_pos omega0_pos,zero_add] using N.le)
  have XW (i) : rel1 a (a*u i) (a*w i) := by
    have B := (rowTwo_nuVal_iff_mem_bar_dvd hR a1 AA ai Q).1 (H i).2.2.2.2.1
    have B' : v+kappaVal R a*w i+0∈blockJBar R a ξ := by rw [K,add_zero]; change g (w i)∈_; rw [←W i]; exact B.1
    have T := (native_grid_to_residual hR AA E Q (i:=u i) (j:=w i) (XP i) KP B').1.1
    rw [RnCarlsonIncompressible.kIndex_zero,add_zero,K,add_zero] at T
    apply T
    change R 1 (g (u i)) (g (w i))
    rw [←U i,←W i]
    exact (H i).2.2.2.2.2
  choose f F using fun i=>grid_carry_form_before_limit E (UW i) (F0 i) (XW i)
  have ub (i) : f i<n := by
    have A : u i<lowExp a n := (UW i).trans_le (Order.lt_add_one_iff.1 (Wb i))
    rw [(F i).1,lowExp] at A
    have J : f i+1<n+1 := by exact_mod_cast (mul_lt_mul_iff_right₀ a1.pos).1 A
    omega
  have sm : StrictMono f := by
    intro i k IK
    have D := Gm.lt_iff_lt.1 ((U i).symm.trans_lt (((H i).2.1.trans (L i k IK)).trans_eq (U k)))
    rw [(F i).1,(F k).1] at D
    have T : f i+1<f k+1 := by exact_mod_cast (mul_lt_mul_iff_right₀ a1.pos).1 D
    omega
  let e (i : Fin (n+1)) : Fin n := ⟨f i,ub i⟩
  have I : Function.Injective e := fun i j Q=>sm.injective (congrArg Fin.val Q)
  have X := Fintype.card_le_of_injective e I
  simp only [Fintype.card_fin] at X
  omega

#print axioms low_prefix_support
#print axioms low_prefix_actual
#print axioms low_prefix_read
end
end LogicUnity.CrossRepo.DotWilkenNonweakPhasePrefix
