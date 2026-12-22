import LogicUnity.CrossRepo.DotWilkenSuccessorOuterCell
import LogicUnity.CrossRepo.DotWilkenLimitInnerSupport
import LogicUnity.CrossRepo.DotWilkenCompositeCoefficientRealize
import LogicUnity.CrossRepo.DotWilkenCompositeCoefficientCofinal
import LogicUnity.CrossRepo.DotWilkenBridgeNoAlignedTerminalLimit

/-!
# Terminal and nonterminal room for every post-diagonal mode

The mixed room inequalities are used with the new exponent on both sides
of the transition at ω.
-/

namespace LogicUnity.CrossRepo.DotWilkenSuccessorOuterWide
open DotWilkenSuccessorOuterCell DotWilkenCompositeCoefficientSupport
open DotWilkenLimitInnerCell DotWilkenCompositeCoefficientRealize
open DotWilkenArbitraryBandCaps DotWilkenArbitraryBandRoom DotWilkenArbitraryBandClimb DotWilkenArbitraryBandClosed DotWilkenCompositeCoefficientCell
open DotWilkenCompositeCoefficientWord
open DotWilkenBridgeMixedCapCNF DotWilkenBridgeMixedCapWord
open DotWilkenMovingCoefficientDetector
open DotWilkenMovingCoefficientRead DotWilkenLimitDiagonalDetector
open DotWilkenMovingCoefficientCaps
open DotWilkenMovingCoefficientTail
open DotWilkenMovingCoefficientRaw
open DotWilkenBridgeRankedCapWidth
open DotWilkenLimitDiagonalRaw
open DotWilkenLimitDiagonal
open WilkenLocation DotWilkenThirdDiagonalRoom DotWilkenThirdDiagonalCopy
open DotAnswerCoreWall (on_grid native_kappa_gt_one)

open Ordinal Order OriginalProblems.Patterns Wilken2021
open scoped Classical Ordinal
open DotAnswerCoreWall (O A rel1 admissible_epsilon)
open RnKappaIndex (laws)
open RnCarlsonRecurrence RnKappaRecursion RnCarlsonRow2Recurrence RnCarlsonIncompressible DotWilkenHeight
open RnSerialCalibration (rows_refl rows2_rows1)
open DotWilkenBridgeEpsilonHull hiding O
open DotWilkenBridgeEpsilonHullArithmetic DotWilkenBridgeEpsilonHullCoverage DotWilkenBridgeEpsilonHullCharts
open DotWilkenBridgeEpsilonHullMarkers DotWilkenBridgeNativeCycleLimitRoom
open DotWilkenBridgeNativeMarkedGate DotWilkenBridgeAllNonterminalWidths DotWilkenBridgeTerminalGuardRebase
open DotWilkenBridgeEpsilonTowerEnvelope DotWilkenBridgeBarAssembly
open HeightStopsTerminalCaps (nextEps nextEps_isEps lt_nextEps)
open DotWilkenBridgeFiniteStrictNative DotWilkenBridgeLimitStrictNative
open DotWilkenBridgeEpsilonHullOrdinalOps DotWilkenBridgeNativeRestartGrid
open DotWilkenBridgeNativeCellFold (in_bar_lower)
open AnswerCoreFirstChainThreshold
open DotWilkenBridgeUniformRestartCore
open DotWilkenBridgeMixedCapGeometry DotWilkenBridgeRankedCapRaw
open DotWilkenBridgeDiagonalCapRaw DotWilkenBridgePostDiagonalGeometry
open DotWilkenBridgePostDiagonalTransfinite
noncomputable section
set_option maxHeartbeats 12000000


open WilkenBridgePostDiagonalTransfiniteWalls
open DotWilkenBridgeRelativeWallAdd DotWilkenBridgePowerCapBaseChange
open RnCarlson2016Part1Sec2
open RelativeBelowEpsilon RelativeBelowEpsilonCaps RelativeKappaWallRecurrence NativeMuFirstLevel
open DotWilkenBridgeMixedBranchLocal (logend_add_tail)
open private logend_eq_of_last_power from LogicUnity.CrossRepo.DotWilkenHeightLowRhoBridge
open DotWilkenBridgeOrdinaryGapSeeds (limit_index_aligned_last_power)
open DotWilkenBridgeFiniteBranchWallsArithmetic (finite_logend_add_one)
open DotWilkenBridgeSeededTailNormalize (SeedMap)
open DotWilkenBridgeRankedCapPressure (SeedRank seeded_rank_read_inside_any_grid_cell)
open DotWilkenBridgeMixedRoomRead DotWilkenBridgeMixedRoomDemand
open RnCarlsonIncompressible DotWilkenBridgeGridCoordinates
open DotWilkenBridgeNativeCellFold (bar_bounds in_bar_lower)
open DotWilkenBridgeStrictRoomDemands (shift_positive_seed_at_grid)
open RnKappaIndex (laws)

/-- A composite path recording the last wide step and its next grid. -/
def WideRead (R : Rows) (x : O) : List Tag→O→O→O→Prop
  | [],s,t,q => s≤q ∧ t≤s
  | u::w,s,t,q => ∃ p j e,s<p ∧ p<j ∧ j≤e ∧ e≤q ∧
      R 2 x p ∧ R 2 x j ∧ R 1 p e ∧
      (∃ f : O→O,SeedMap R u.2 f ∧ ∀ y∈u.2,j<f y ∧ f y≤e) ∧
      ((w=[] ∧ t=j) ∨ (w≠[] ∧ WideRead R x w e t q))

theorem wide_read_realize {R : Rows} (hR : presents (·≤2) false R)
    {a c δ r : O} (H : ArbHost c R δ a)
    (Base : lhVal (arbResid c δ)≤r) (Room : ArbRoom c R a δ r)
    {u : Tag} {w : List Tag} {p s : O}
    (T : p+wordValue (u::w)=c)
    (S : s<limitCellHead R a (arbMode c a δ) (p+(ω:O)^u.1))
    (Seeds : ∀ t∈u::w,∀ y∈t.2,0<y ∧ y≤lhVal t.1) :
    WideRead R (nuVal R a (arbMode c a δ)) (u::w) s
      (limitCellNext R a (arbMode c a δ) c) (limitCellEnd R a (arbMode c a δ) c (logend c)) := by
  obtain ⟨CP,CA,DA,AH,E,Q⟩ := H
  have HH : ArbHost c R δ a := ⟨CP,CA,DA,AH,E,Q⟩
  have AA := AH.trans_lt (nativeChainIndex_lt_A 1)
  have K := HeightStopsTernaryVeblen.kappa_fixed_of_eps_le_nativeChainIndex_one hR AH E
  obtain ⟨a1,ai⟩ := admissible_epsilon E
  let ξ := arbMode c a δ
  let v := nuVal R a ξ
  have DV : a∣v := (congrArg (fun k=>k∣v) K).mp (nuVal_mem_nuSet hR a1 AA ai Q).2.1
  induction w generalizing u p s with
  | nil =>
    have B : p+(ω:O)^u.1=c := by simpa only [wordValue,add_zero] using T
    have L : logend c=u.1 := by rw [←B,logend_add_tail (opow_pos _ omega0_pos),mu_log_pow]
    have Ra : u.1<a := L ▸ (Wilken2021.logend_le_self c).trans_lt CA
    obtain ⟨PT,TE,RP,RT,RE,_,_⟩ :=
      wide_outer_cell hR HH Base Room CP le_rfl L
    let t := limitCellNext R a ξ c
    have Rl := (lhVal_lt_kappaVal_of_lt hR Ra AA).trans_eq K
    have Dt : a∣t := dvd_add DV (dvd_mul_right _ _)
    rw [B] at S
    rw [L]
    refine ⟨_,t,_,S,PT,TE,le_rfl,RP,RT,RE,⟨(t+·),?_,?_⟩,Or.inl ⟨rfl,rfl⟩⟩
    · exact shift_positive_seed_at_grid hR AA E K Dt
        (fun y J=>⟨(Seeds u List.mem_cons_self y J).1,(Seeds u List.mem_cons_self y J).2.trans_lt Rl⟩)
    · intro y J
      exact ⟨lt_add_of_pos_right _ (Seeds u List.mem_cons_self y J).1,
        (add_le_add_iff_left _).2 (Seeds u List.mem_cons_self y J).2⟩
  | cons u' w IH =>
    let β := p+(ω:O)^u.1
    have F : β+wordValue (u'::w)=c := by simpa only [β,wordValue,add_assoc] using T
    have BC : β<c := (lt_add_of_pos_right _ (word_value_nonzero (List.cons_ne_nil _ _))).trans_eq F
    have BP : 0<β := (opow_pos _ omega0_pos).trans_le le_add_self
    have L : logend β=u.1 := by change logend (p+(ω:O)^u.1)=u.1; rw [logend_add_tail (opow_pos _ omega0_pos),mu_log_pow]
    have Ra : u.1<a := L ▸ (Wilken2021.logend_le_self β).trans_lt (BC.trans CA)
    obtain ⟨PT,TE,RP,RT,RE,_,_⟩ :=
      wide_outer_cell hR HH Base Room BP BC.le L
    let t := limitCellNext R a ξ β
    let e := limitCellEnd R a ξ β u.1
    have Rl := (lhVal_lt_kappaVal_of_lt hR Ra AA).trans_eq K
    have Dt : a∣t := dvd_add DV (dvd_mul_right _ _)
    have EQ : e≤limitCellEnd R a ξ c (logend c) :=
      (limit_cell_below_later hR AH E Ra BC).le.trans
        (show limitCellHead R a ξ c≤limitCellEnd R a ξ c (logend c) from
          (((add_le_add_iff_left _).2 (mul_le_mul_right (lt_add_one _).le _))).trans le_self_add)
    have Up : e<limitCellHead R a ξ (β+(ω:O)^u'.1) :=
      limit_cell_below_later hR AH E Ra (lt_add_of_pos_right _ (opow_pos _ omega0_pos))
    refine ⟨_,t,e,S,PT,TE,EQ,RP,RT,RE,⟨(t+·),?_,?_⟩,
      Or.inr ⟨List.cons_ne_nil _ _,IH F Up
        (fun t J=>Seeds t (List.mem_cons_of_mem _ J))⟩⟩
    · exact shift_positive_seed_at_grid hR AA E K Dt
        (fun y J=>⟨(Seeds u List.mem_cons_self y J).1,(Seeds u List.mem_cons_self y J).2.trans_lt Rl⟩)
    · intro y J
      exact ⟨lt_add_of_pos_right _ (Seeds u List.mem_cons_self y J).1,
        (add_le_add_iff_left _).2 (Seeds u List.mem_cons_self y J).2⟩

theorem wide_read_support {R : Rows} {x s t q : O} {w : List Tag}
    (XS : x≤s) (XT : x≤t) (P : WideRead R x w s t q) :
    ∃ D : Finset O,x∈D ∧ s∈D ∧ t∈D ∧ q∈D ∧ (∀ u∈D,x≤u ∧ u≤q) ∧
      ∀ f : O→O,IsCovering R D f→WideRead R (f x) w (f s) (f t) (f q) := by
  classical
  induction w generalizing s with
  | nil =>
    obtain ⟨L,T⟩ := P
    let D : Finset O := {x,s,t,q}
    have X : x∈D := by simp [D]
    have S : s∈D := by simp [D]
    have M : t∈D := by simp [D]
    have Q : q∈D := by simp [D]
    refine ⟨D,X,S,M,Q,?_,fun f C=>⟨cover_mono_le C S Q L,cover_mono_le C M S T⟩⟩
    intro u U
    simp only [D,Finset.mem_insert,Finset.mem_singleton] at U
    rcases U with rfl|rfl|rfl|rfl
    exacts [⟨le_rfl,XS.trans L⟩,⟨XS,L⟩,⟨XT,T.trans L⟩,⟨XS.trans L,le_rfl⟩]
  | cons u w IH =>
    obtain ⟨p,j,e,SP,PT,TE,EQ,RP,RT,RE,⟨g,G,B⟩,Rest⟩ := P
    have XP := XS.trans SP.le
    have XJ := XP.trans PT.le
    have Tail : WideRead R x w e t q := by
      rcases Rest with ⟨rfl,rfl⟩ | ⟨_,H⟩
      · exact ⟨EQ,TE⟩
      · exact H
    obtain ⟨D,DX,DE,DT,DQ,DB,Map⟩ := IH (XJ.trans TE) Tail
    let U := insert s (insert p (insert j D)) ∪ u.2.image g
    have In {v : O} (V : v∈insert s (insert p (insert j D))) : v∈U :=
      Finset.mem_union_left _ V
    have I {v : O} (V : v∈D) : v∈U :=
      In (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem V)))
    have SS : s∈U := In (Finset.mem_insert_self _ _)
    have PP : p∈U := In (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
    have TT : j∈U := In (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)))
    have GP (v) (J : v∈u.2) : g v∈U := Finset.mem_union_right _ (Finset.mem_image_of_mem _ J)
    refine ⟨U,I DX,SS,I DT,I DQ,?_,?_⟩
    · intro v J
      rcases Finset.mem_union.1 J with J|J
      · rcases Finset.mem_insert.1 J with rfl|J
        · exact ⟨XS,(SP.le.trans (PT.le.trans TE)).trans EQ⟩
        rcases Finset.mem_insert.1 J with rfl|J
        · exact ⟨XP,(PT.le.trans TE).trans EQ⟩
        rcases Finset.mem_insert.1 J with rfl|J
        · exact ⟨XJ,TE.trans EQ⟩
        · exact DB v J
      · obtain ⟨j,JJ,Eq⟩ := Finset.mem_image.1 J
        rw [←Eq]
        exact ⟨XJ.trans (B _ JJ).1.le,(B _ JJ).2.trans EQ⟩
    · intro f F
      refine ⟨f p,f j,f e,F.1 _ SS _ PP SP,F.1 _ PP _ TT PT,
        cover_mono_le F TT (I DE) TE,cover_mono_le F (I DE) (I DQ) EQ,
        F.2.2 _ (I DX) _ PP RP,F.2.2 _ (I DX) _ TT RT,F.2.1 _ PP _ (I DE) RE,
        ⟨f∘g,cover_compose_seed F G GP,
          fun y J=>⟨F.1 _ TT _ (GP _ J) (B _ J).1,cover_mono_le F (GP _ J) (I DE) (B _ J).2⟩⟩,
        ?_⟩
      rcases Rest with ⟨WN,J⟩ | ⟨WN,_⟩
      · exact Or.inl ⟨WN,congrArg f J⟩
      · exact Or.inr ⟨WN,Map f (cover_restrict F (fun _ J=>I J))⟩



#print axioms wide_read_realize
#print axioms wide_read_support
end
end LogicUnity.CrossRepo.DotWilkenSuccessorOuterWide
