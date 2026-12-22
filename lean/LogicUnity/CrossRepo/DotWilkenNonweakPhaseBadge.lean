import LogicUnity.CrossRepo.DotWilkenNonweakPhaseSuffix
import LogicUnity.CrossRepo.DotWilkenLimitInnerFan
import LogicUnity.CrossRepo.DotWilkenSuccessorOuterSuffix
import LogicUnity.CrossRepo.DotWilkenBridgeDisjointPacketExact
import LogicUnity.CrossRepo.DotWilkenBridgeSuccessorDegreeReverse
import LogicUnity.CrossRepo.DotWilkenOrdinaryWeakComplete
import LogicUnity.CrossRepo.DotWilkenFinitePlanesComplete
import LogicUnity.CrossRepo.WilkenLocationTwoTerms
import LogicUnity.CrossRepo.DotWilkenBridgeMixedBranchWeak

/-! Ordinary weak carriers below the first limit diagonal. -/

namespace LogicUnity.CrossRepo.DotWilkenNonweakPhaseBadge
open DotWilkenNonweakPhaseSuffix DotWilkenLimitInnerFan
open WilkenBridgePostDiagonalTransfiniteHosts (logend_wordValue_eq_lastRank)
open DotWilkenBridgeMixedRoomRead (mark_read_gives_grid mark_read_support)
open DotWilkenBridgeMixedRoomDemand (mark_read_end_mono)
open DotWilkenCompositeCoefficientSupport
open DotWilkenNonweakPhaseGrid DotWilkenNonweakPhasePrefix DotWilkenNonweakPhaseBaseline
open DotWilkenSuccessorOuterSuffix
open DotWilkenBridgeMixedCapCNF DotWilkenBridgeMixedCapWord DotWilkenBridgeMixedCapExact DotWilkenBridgeMixedCapPacket
open DotWilkenBridgeMixedRoomWall (positive_last_exponent_divisibility)
open DotWilkenBridgeOrdinaryFiniteRoom (aligned_room_next_index)
open DotWilkenBridgeRankedCapPressure (SeedRank seeded_rank_read_inside_any_grid_cell)
open DotWilkenBridgeStrictRoomDemands (shift_positive_seed_at_grid)
open DotWilkenBridgeSeededTailNormalize (SeedMap)
open RnSerialCalibration (rows_refl)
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

theorem low_finite_grid (a : O) (n : ℕ) (m : ℕ) :
    lowGridExp n a (m:O)=lowExp a n+1+(m:O) := by
  rw [lowGridExp,modeExp,if_pos (natCast_lt_omega0 m),add_assoc]
  exact congrArg (lowExp a n+·) (by exact_mod_cast (Nat.add_comm m 1))

theorem low_fan_read {R : Rows} (hR : presents (·≤2) false R)
    {n : ℕ} {a ξ j p : O} (AH : a≤nativeChainIndex 1) (E : IsEps a) (Q : ξ≤muVal R a)
    (J : (nuVal R a ξ+a*(lowExp a n+1))≤j) {m : ℕ} (F : InnerFan R (nuVal R a ξ) j m p) :
    ∃ k,p=nuVal R a ξ+kappaVal R a*k ∧ lowGridExp n a (m:O)≤k := by
  have AA := AH.trans_lt (nativeChainIndex_lt_A 1)
  have K := HeightStopsTernaryVeblen.kappa_fixed_of_eps_le_nativeChainIndex_one hR AH E
  obtain ⟨a1,ai⟩ := admissible_epsilon E
  have Grid {t} (T : R 2 (nuVal R a ξ) t) :=
    let B := (rowTwo_nuVal_iff_mem_bar_dvd hR a1 AA ai Q).1 T
    DotAnswerCoreWall.on_grid (native_kappa_gt_one hR AA E).pos
      (nuVal_mem_nuSet hR a1 AA ai Q).2.1 B.2 (in_bar_lower B.1)
  induction m generalizing p with
  | zero =>
    obtain ⟨rfl,F⟩ := F
    obtain ⟨k,Kp⟩ := Grid F
    refine ⟨k,Kp,?_⟩
    rw [low_finite_grid,Nat.cast_zero,add_zero]
    exact (mul_le_mul_iff_right₀ a1.pos).1
      ((add_le_add_iff_left _).1 (J.trans_eq (Kp.trans (by rw [K]))))
  | succ m IH =>
    obtain ⟨s,S,F,P⟩ := F
    obtain ⟨k,Ks,Km⟩ := IH F
    obtain ⟨i,Ip⟩ := Grid P
    have KI := (mul_lt_mul_iff_right₀ (native_kappa_gt_one hR AA E).pos).1
      ((add_lt_add_iff_left _).1 (Ks.symm.trans_lt (S.trans_eq Ip)))
    refine ⟨i,Ip,?_⟩
    rw [low_finite_grid,Nat.cast_succ,←add_assoc]
    exact add_one_le_of_lt (by rw [low_finite_grid] at Km; exact Km.trans_lt KI)

theorem low_fan_realize {R : Rows} (hR : presents (·≤2) false R)
    {n : ℕ} {a ξ : O} (AH : a≤nativeChainIndex 1) (E : IsEps a) (Q : ξ≤muVal R a)
    (m : ℕ) (B : nuVal R a ξ+lowGrid n a (m:O)∈blockJBar R a ξ) :
    InnerFan R (nuVal R a ξ) ((nuVal R a ξ+a*(lowExp a n+1))) m (nuVal R a ξ+lowGrid n a (m:O)) := by
  have AA := AH.trans_lt (nativeChainIndex_lt_A 1)
  have K := HeightStopsTernaryVeblen.kappa_fixed_of_eps_le_nativeChainIndex_one hR AH E
  obtain ⟨a1,ai⟩ := admissible_epsilon E
  have Va : a∣nuVal R a ξ := (congrArg (fun k=>k∣nuVal R a ξ) K).mp
    (nuVal_mem_nuSet hR a1 AA ai Q).2.1
  have Row (m : ℕ) (B : nuVal R a ξ+lowGrid n a (m:O)∈blockJBar R a ξ) :
      R 2 (nuVal R a ξ) (nuVal R a ξ+lowGrid n a (m:O)) :=
    (rowTwo_nuVal_iff_mem_bar_dvd hR a1 AA ai Q).2
      ⟨B,by rw [K]; exact dvd_add Va (dvd_mul_right a _)⟩
  induction m with
  | zero =>
    refine ⟨?_,Row 0 B⟩
    rw [lowGrid,low_finite_grid,Nat.cast_zero,add_zero]
  | succ m IH =>
    have SP : nuVal R a ξ+lowGrid n a (m:O)<nuVal R a ξ+lowGrid n a ((m+1:ℕ):O) := by
      rw [lowGrid,lowGrid,low_finite_grid,low_finite_grid,Nat.cast_succ,←add_assoc]
      exact (add_lt_add_iff_left _).2 ((isNormal_mul_right a1.pos).strictMono (lt_add_one _))
    exact ⟨_,SP,IH (bar_bounds B le_self_add SP.le),Row _ B⟩

structure LowMarker (n : ℕ) (R : Rows) (δ : O) where
  test : O → O → O → Prop
  bounds : ∀ {x p t},test x p t →
    x<p ∧ p≤t ∧ R 2 x p ∧ R 1 x t
  support : ∀ {x p t},test x p t →
    ∃ U : Finset O,x∈U ∧ p∈U ∧ t∈U ∧ (∀ y∈U,x≤y ∧ y≤t) ∧
      ∀ f : O→O,IsCovering R U f→test (f x) (f p) (f t)
  realize : ∀ {a r},LowHost n R δ a → lhVal (logend δ)≤r → LowRoom n R a δ r →
    test (nuVal R a (lowMode n a δ)) (lowCrest n R a δ) (lowCrest n R a δ+r)
  read : ∀ {b ξ p t},δ<b → b≤nativeChainIndex 1 → IsEps b →
    ξ≤muVal R b → t≤lhVal b → test (nuVal R b ξ) p t →
    lowMode n b δ≤muVal R b ∧ (muVal R b=lowMode n b δ → nuVal R b ξ+lowGrid n b δ≤p)
  baseline : ∀ {a},LowHost n R δ a → LowRoom n R a δ (lhVal (logend δ))

structure LowSuffix (n : ℕ) (R : Rows) (δ : O) where
  readPat : O→O→O→O→Prop
  bounds : ∀ {x j p t},readPat x j p t → j≤p ∧ p≤t ∧ R 2 x p
  support : ∀ {x j p t},x≤j→ readPat x j p t →
    ∃ U : Finset O,x∈U ∧ j∈U ∧ p∈U ∧ t∈U ∧ (∀ y∈U,x≤y ∧ y≤t) ∧
      ∀ f : O→O,IsCovering R U f→ readPat (f x) (f j) (f p) (f t)
  realize : ∀ {a r},LowHost n R δ a → lhVal (logend δ)≤r → LowRoom n R a δ r →
    readPat (nuVal R a (lowMode n a δ)) ((nuVal R a (lowMode n a δ)+a*(lowExp a n+1)))
      (lowCrest n R a δ) (lowCrest n R a δ+r)
  read : ∀ {a ξ j p t}, δ<a → a≤nativeChainIndex 1 → IsEps a →
    lowMode n a 0≤muVal R a → muVal R a≤lowMode n a δ → ξ≤muVal R a →
    t≤lhVal a → (nuVal R a ξ+a*(lowExp a n+1))≤j → readPat (nuVal R a ξ) j p t →
    nuVal R a ξ+lowGrid n a δ≤p

def low_finite_suffix {R : Rows} (hR : presents (·≤2) false R) (n m : ℕ) :
    LowSuffix n R (m:O) where
  readPat x j p t := InnerFan R x j m p ∧ p≤t
  bounds F := ⟨(inner_fan_rows F.1).1,F.2,(inner_fan_rows F.1).2⟩
  support := by
    rintro x j p t XJ ⟨F,U⟩
    obtain ⟨D,X,J,P,B,M⟩ := inner_fan_support XJ F
    have I {x} (H : x∈D) : x∈insert t D := Finset.mem_insert_of_mem H
    have T : t∈insert t D := Finset.mem_insert_self _ _
    refine ⟨insert t D,I X,I J,I P,T,?_,?_⟩
    · intro y Y
      rcases Finset.mem_insert.1 Y with rfl|Y
      · exact ⟨(B p P).1.trans U,le_rfl⟩
      · exact ⟨(B y Y).1,(B y Y).2.trans U⟩
    · intro f C
      exact ⟨M f (cover_restrict C (fun _ Y=>I Y)),cover_mono_le C (I P) T U⟩
  realize := by
    rintro a r ⟨DA,AH,E,Q⟩ _ W
    have K := HeightStopsTernaryVeblen.kappa_fixed_of_eps_le_nativeChainIndex_one hR AH E
    have AA := AH.trans_lt (nativeChainIndex_lt_A 1)
    exact ⟨low_fan_realize hR AH E Q m (low_grid_room_bar hR AH E DA Q W le_self_add le_self_add),le_self_add⟩
  read := by
    rintro a ξ j p t D AH E L U Q EW J ⟨F,_⟩
    obtain ⟨k,Kp,K⟩ := low_fan_read hR AH E Q J F
    rw [Kp,HeightStopsTernaryVeblen.kappa_fixed_of_eps_le_nativeChainIndex_one hR AH E,lowGrid]
    exact (add_le_add_iff_left _).2 (mul_le_mul_right K _)

theorem low_infinite_suffix {R : Rows} (hR : presents (·≤2) false R)
    {n : ℕ} {δ : O} (W : ω≤δ) (D : δ<A) :
    Nonempty (LowSuffix n R δ) := by
  obtain ⟨u,w,UP,rfl,Desc,Rank,Seeds⟩ := canonical_marked_word hR W D
  have N := List.cons_ne_nil u w
  have D0 := omega0_pos.trans_le W
  refine ⟨⟨(fun x j p t=>MarkRead R x p (u::w) j t),?_,?_,?_,?_⟩⟩
  · intro x j p t F
    obtain ⟨J,P,Rp⟩ := mark_read_gives_grid N F
    exact ⟨J.le,P,Rp⟩
  · intro x j p t X F
    obtain ⟨U,X,J,T,P,B,M⟩ := mark_read_support X F
    exact ⟨U,X,J,P N,T,B,M⟩
  · intro a r H L Room
    have E := H.2.2.1
    have I : (nuVal R a (lowMode n a (wordValue (u::w)))+a*(lowExp a n+1)) <
        nuVal R a (lowMode n a (wordValue (u::w))) + a*(lowExp a n+(0+(ω:O)^u.1)) := by
      have M : (1:O)<(ω:O)^u.1 := one_lt_omega0.trans_le (by
        simpa only [opow_one] using (isNormal_opow one_lt_omega0).monotone (one_le_iff_pos.2 UP))
      rw [zero_add]
      exact (add_lt_add_iff_left _).2 ((isNormal_mul_right (one_lt_of_eps E).pos).strictMono
        ((add_lt_add_iff_left _).2 M))
    have P := low_actual_mark_read hR H L Room W (zero_add _) I Seeds
    rw [lowCrest,lowGrid,lowGridExp,modeExp,if_neg W.not_gt]
    refine mark_read_end_mono P ?_
    rw [lowInnerPoint,←logend_wordValue_eq_lastRank Desc]
    exact (add_le_add_iff_left _).2 L
  · intro a ξ j p t B AH E L U Q EW J F
    have Start : nuVal R a ξ+a*(lowExp a n+0)≤j := by
        exact ((add_le_add_iff_left _).2 (mul_le_mul_right
        ((add_le_add_iff_left _).2 zero_le) _)).trans J
    have P := low_marked_grid hR AH E W B L U Q EW N Desc Rank
      (fun u U=>((Ordinal.right_le_opow u.1 one_lt_omega0).trans
        (tag_pow_le_word_value U)).trans_lt B)
      (fun u _=>dvd_zero _) Start F
    simpa only [lowGrid,lowGridExp,modeExp,if_neg W.not_gt,zero_add] using P


theorem all_low_markers {R : Rows} (hR : presents (·≤2) false R)
    (n : ℕ) {δ : O} (D : δ<A) : Nonempty (LowMarker n R δ) := by
  have Suffix : Nonempty (LowSuffix n R δ) := by
    rcases lt_or_ge δ ω with F|G
    · obtain ⟨m,rfl⟩ := lt_omega0.1 F; exact ⟨low_finite_suffix hR n m⟩
    · exact low_infinite_suffix hR G D
  obtain ⟨S⟩ := Suffix
  refine ⟨⟨(fun x p t=>∃ j,LowPrefix R n x j t ∧ S.readPat x j p t),?_,?_,?_,?_,low_room_baseline hR⟩⟩
  · rintro x p t ⟨j,O,I⟩
    obtain ⟨X,JT,RJ,RT⟩ := low_prefix_bounds O
    obtain ⟨JP,PT,RP⟩ := S.bounds I
    exact ⟨X.trans_le JP,PT,RP,RT⟩
  · rintro x p t ⟨j,O,I⟩
    obtain ⟨U,X,J,T,B,M⟩ := low_prefix_support O
    obtain ⟨V,X',J',P,T',B',M'⟩ := S.support (low_prefix_bounds O).1.le I
    have i {y} (H : y∈U) : y∈U∪V := Finset.mem_union_left _ H
    have k {y} (H : y∈V) : y∈U∪V := Finset.mem_union_right _ H
    refine ⟨U∪V,i X,k P,i T,?_,?_⟩
    · intro y Y; rcases Finset.mem_union.1 Y with Y|Y
      · exact B y Y
      · exact B' y Y
    · intro f C
      exact ⟨f j,M f (cover_restrict C (fun _ Y=>i Y)), M' f (cover_restrict C (fun _ Y=>k Y))⟩
  · intro a r H B Room
    exact ⟨_,low_prefix_actual hR H Room,S.realize H B Room⟩
  · rintro a ξ p t DB AH E Q U ⟨j,O,I⟩
    obtain ⟨Low,Start⟩ := low_prefix_read hR AH E Q O
    have Read (Sml : muVal R a≤lowMode n a δ) := S.read DB AH E Low Sml Q U Start I
    refine ⟨le_of_not_gt fun B=>?_,fun Eq=>Read Eq.le⟩
    have AA := AH.trans_lt (nativeChainIndex_lt_A 1)
    have K := HeightStopsTernaryVeblen.kappa_fixed_of_eps_le_nativeChainIndex_one hR AH E
    obtain ⟨a1,ai⟩ := admissible_epsilon E
    have P := (S.bounds I).2.2
    have PB := (rowTwo_nuVal_iff_mem_bar_dvd hR a1 AA ai Q).1 P
    obtain ⟨k,Kp⟩ := DotAnswerCoreWall.on_grid (native_kappa_gt_one hR AA E).pos
      (nuVal_mem_nuSet hR a1 AA ai Q).2.1 PB.2 (in_bar_lower PB.1)
    obtain ⟨Bound,Eq⟩ := low_grid_read hR AH E DB Low B.le Q P Kp
    have Lp := Read B.le
    rw [lowGrid,Kp,K] at Lp
    exact B.ne (Eq (Bound.antisymm ((mul_le_mul_iff_right₀ a1.pos).1 ((add_le_add_iff_left _).1 Lp)))).2

#print axioms all_low_markers
end
end LogicUnity.CrossRepo.DotWilkenNonweakPhaseBadge
