import LogicUnity.CrossRepo.DotEClosureTerminalSweepAnchored

namespace LogicUnity.CrossRepo.DotEClosureTerminalSweep

open LogicUnity.CrossRepo.JointPins
open LogicUnity.CrossRepo.JointPinsCoreLocation
open LogicUnity.CrossRepo.JointPinsStageOne
open LogicUnity.CrossRepo.JointPinsStageOneBarriers
open LogicUnity.CrossRepo.JointPinsStageOneParamThreshold
open LogicUnity.CrossRepo.JointPinsOpusRestart
open LogicUnity.CrossRepo.JointPinsSlidingDichotomy
open LogicUnity.CrossRepo.JointPinsRoom
open LogicUnity.CrossRepo.JointPinsParamClosureEquiv
open LogicUnity.CrossRepo.JointPinsLaneTwoSidedPin
open LogicUnity.CrossRepo.JointPinsCutPrefixLowering (replacePrefix)
open LogicUnity.CrossRepo.JointPinsSlideDemandAndPrefixBridge (exists_covBy_of_noMaxOrder)
open LogicUnity.CrossRepo.SubtleOmega
open LogicUnity.CrossRepo.JointPinsFiniteGapRigidity
open LogicUnity.CrossRepo.JointPinsCoreHardWalls (reach_trans reach_le reach_refl reach_right_limit)
open LogicUnity.CrossRepo.JointPinsClosureClusterSite
open LogicUnity.CrossRepo.JointPinsClosureStuckLimit (QuietObstruction)
open LogicUnity.CrossRepo.JointPinsClosureFiniteRankAdvance
open LogicUnity.CrossRepo.JointPinsClosureStuckLimit
open LogicUnity.CrossRepo.JointPinsClosure
open LogicUnity.CrossRepo.JointPinsClosureLimitHorizon
open LogicUnity.CrossRepo.GeminiEClosureHorizon
open LogicUnity.CrossRepo.JointPinsClosureNoJumpBranch
open LogicUnity.CrossRepo.DotJointPinsReachLimitEarlyGeometry
  LogicUnity.CrossRepo.DotJointPinsReachLimitGeometryWindow
  LogicUnity.CrossRepo.DotJointPinsReachLimitPlan
  LogicUnity.CrossRepo.DotJointPinsReachLimitPlanLower
  LogicUnity.CrossRepo.DotJointPinsReachLimitPlanPinnedFix
  LogicUnity.CrossRepo.DotJointPinsReachLimitRowsOnlyRepair
  LogicUnity.CrossRepo.DotJointPinsReachLimitRowsOnlyLeastCase
  LogicUnity.CrossRepo.DotJointPinsReachLimitAncestralRestore
  LogicUnity.CrossRepo.DotJointPinsReachLimitMovingWindow
  LogicUnity.CrossRepo.DotJointPinsReachLimitPlainRows
  LogicUnity.CrossRepo.DotJointPinsReachLimitOriginOrder
  LogicUnity.CrossRepo.DotJointPinsReachLimitAncestorCatalog
  LogicUnity.CrossRepo.DotJointPinsReachLimitRestoreOrigin
  LogicUnity.CrossRepo.DotJointPinsReachLimitPlanBuild
  LogicUnity.CrossRepo.DotJointPinsReachLimitHighLanding
  LogicUnity.CrossRepo.DotJointPinsReachLimitInputGraphCover
  LogicUnity.CrossRepo.DotJointPinsReachLimitLandingPrefixRepair
  LogicUnity.CrossRepo.DotJointPinsReachLimitOutputHorizon
  LogicUnity.CrossRepo.DotJointPinsReachLimitCapParameter
  LogicUnity.CrossRepo.DotJointPinsReachLimitExactLandingAlternative
  LogicUnity.CrossRepo.DotJointPinsReachLimitHighParentCopy
  LogicUnity.CrossRepo.DotJointPinsReachLimitGeometryOriginCap
  LogicUnity.CrossRepo.DotJointPinsReachLimitAncestralCase
  LogicUnity.CrossRepo.DotJointPinsReachLimitPivot
  LogicUnity.CrossRepo.DotJointPinsReachLimitAncestorTail
  LogicUnity.CrossRepo.DotJointPinsReachLimitStopFrontier
  LogicUnity.CrossRepo.DotJointPinsReachLimitPlanFixed
  LogicUnity.CrossRepo.DotJointPinsReachLimitLocalOriginCap
  LogicUnity.CrossRepo.DotJointPinsReachLimitAnchorTools
  LogicUnity.CrossRepo.DotJointPinsReachLimitRowsOnlyWeakRepair
  LogicUnity.CrossRepo.DotJointPinsReachLimitNormalizeStop
  LogicUnity.CrossRepo.DotJointPinsReachLimitIntegratedEFrontier
  LogicUnity.CrossRepo.DotJointPinsReachLimitGeometryInterior
  LogicUnity.CrossRepo.DotJointPinsReachLimitCoreReduction
  LogicUnity.CrossRepo.DotJointPinsReachLimitPathTrap
  LogicUnity.CrossRepo.DotJointPinsReachLimitCofinalRankFrontier
  LogicUnity.CrossRepo.DotJointPinsReachLimitRowsOnlyInteriorTop
  LogicUnity.CrossRepo.DotJointPinsReachLimitSingleOrigin
  LogicUnity.CrossRepo.DotJointPinsReachLimitNonstepRepair
  LogicUnity.CrossRepo.DotJointPinsReachLimitMark
  LogicUnity.CrossRepo.DotJointPinsReachLimitOriginReset
  LogicUnity.CrossRepo.DotJointPinsReachLimitRowInduction
  LogicUnity.CrossRepo.DotJointPinsReachLimitPlain
  LogicUnity.CrossRepo.DotJointPinsReachLimitPlainTail
  LogicUnity.CrossRepo.DotJointPinsReachLimitLeastCase
  LogicUnity.CrossRepo.DotJointPinsReachLimitPacketKeep
  LogicUnity.CrossRepo.DotJointPinsReachLimitRowsOnlyPacketKeep
  LogicUnity.CrossRepo.DotJointPinsReachLimitRowsOnlyEscape
  LogicUnity.CrossRepo.DotJointPinsReachLimitRowsOnlyPlanLower
  LogicUnity.CrossRepo.DotJointPinsReachLimitRowsOnlyPlanBuild
  LogicUnity.CrossRepo.DotJointPinsReachLimitAllOriginFloor
  LogicUnity.CrossRepo.DotJointPinsReachLimitWeakBasePlan
  LogicUnity.CrossRepo.DotJointPinsReachLimitWeakBandLower
  LogicUnity.CrossRepo.DotJointPinsReachLimitWeakBandRepair
  LogicUnity.CrossRepo.DotJointPinsReachLimitCofinalDirect
  LogicUnity.CrossRepo.DotJointPinsReachLimitOutgoingHorizon
  LogicUnity.CrossRepo.DotJointPinsReachLimitGeneralRepair
  LogicUnity.CrossRepo.DotJointPinsReachLimitRows
  LogicUnity.CrossRepo.DotJointPinsReachLimitOriginStopGeometry
  LogicUnity.CrossRepo.DotJointPinsReachLimitCapObstruction
  LogicUnity.CrossRepo.DotJointPinsReachLimitGeometryStopFrontier
  LogicUnity.CrossRepo.DotJointPinsReachLimitHeight
  LogicUnity.CrossRepo.DotJointPinsReachLimitParentHorizonTest
  LogicUnity.CrossRepo.DotJointPinsReachLimitLocalFixedStamp
  LogicUnity.CrossRepo.DotJointPinsReachLimitHighTopRespond
  LogicUnity.CrossRepo.DotJointPinsReachLimitRemoteHorizonCore

set_option linter.unusedSectionVars false

open LogicUnity.CrossRepo.JointPins
open LogicUnity.CrossRepo.JointPinsCoreLocation
open LogicUnity.CrossRepo.JointPinsStageOne
open LogicUnity.CrossRepo.JointPinsStageOneBarriers
open LogicUnity.CrossRepo.JointPinsStageOneParamThreshold
open LogicUnity.CrossRepo.JointPinsOpusRestart
open LogicUnity.CrossRepo.JointPinsSlidingDichotomy
open LogicUnity.CrossRepo.JointPinsRoom
open LogicUnity.CrossRepo.JointPinsParamClosureEquiv
open LogicUnity.CrossRepo.JointPinsLaneTwoSidedPin
open LogicUnity.CrossRepo.JointPinsFiniteGapRigidity
open LogicUnity.CrossRepo.JointPinsCoreHardWalls (reach_trans reach_le reach_refl)
open LogicUnity.CrossRepo.JointPinsClosure
open LogicUnity.CrossRepo.JointPinsClosureStuckLimit (QuietObstruction)
open LogicUnity.CrossRepo.JointPinsClosureTerminalPin
open LogicUnity.CrossRepo.DotEClosureTerminalGuard
open LogicUnity.CrossRepo.JointPinsClosureNoJumpBranch
open LogicUnity.CrossRepo.GeminiEClosureHorizon
open LogicUnity.CrossRepo.JointPinsSlideDemandAndPrefixBridge (exists_covBy_of_noMaxOrder)
open LogicUnity.CrossRepo.SubtleOmega
open LogicUnity.CrossRepo.DotJointPinsReachLimitEarlyGeometry
open LogicUnity.CrossRepo.DotJointPinsReachLimitGeometryWindow
open LogicUnity.CrossRepo.DotJointPinsReachLimitRowsOnlyRepair
open LogicUnity.CrossRepo.DotJointPinsReachLimitRowsOnlyLeastCase
open LogicUnity.CrossRepo.DotJointPinsReachLimitCofinalDirect

universe u
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω]
variable {a b c d p q r t w k l v j δ wv lv u : Ω}

variable (hreg : OmegaRegular Ω)
variable (B : FarRoof (botElem hreg) d r a w k c l t δ)
variable (U : QuietObstruction q d t δ) (L : LayerEnd c j)
variable (Xmax : MaxCofinalCover (botElem hreg) d r t δ)
include hreg B U L Xmax
open DotJointPinsReachLimitPlanPinnedFix DotJointPinsReachLimitAllOriginFloor
open DotJointPinsReachLimitGeometryOriginCap DotJointPinsReachLimitHighTopRespond
/-- At the next uncovered child, every possible first-age landing
inside an old piece would violate either its reach cap or the
parent gap. Thus the usual age exclusion works across the sweep. -/
theorem anchored_no_age_to_child (ju : j<u) (ul : u≤l)
    (Fj : FixedBelow d j δ) (H₀ : AnchoredPrefix d t δ j u)
    {b' : Ω} (ploc : p=r ∨ (j≤p ∧ p<v))
    (jv : j≤v) (vu : v≤u) (N : Uncovered d t δ j u v)
    (Ppv : ReachParent p v) (bv : b'<v) (H : Age p b' v) : False := by
  have dp : d ≤ p := by
    rcases ploc with rfl | ⟨jp, _⟩
    · exact B.below.low.le
    · exact (B.below.low.trans (B.roof.above.trans (B.roof.roof_lt.trans (L.lt.trans_le jp)))).le
  obtain ⟨a', pa', a'b, R, Lev⟩ := first_age hreg H
  have a'v : a' < v := a'b.trans_lt bv
  have Na' : ¬Step a' := by
    rintro ⟨z, K⟩
    have P : PrefixLevel p z := by
      rcases (K.le_of_lt pa').eq_or_lt with e | h
      · exact e ▸ PrefixLevel.base _
      obtain ⟨s', zs, sa, Ps⟩ := Lev _ h K.lt
      exact (le_antisymm (K.le_of_lt sa) zs) ▸ Ps
    exact a'v.not_ge ((P.next K).blocks R le_rfl)
  have Pa' : ReachParent p a' := by
    refine ⟨pa', Ppv.reach.lower pa'.le a'v.le, ?_⟩
    intro c' pc' ca' T
    obtain ⟨s', cs, sa, Ps⟩ := Lev _ pc' ca'
    have Rd : Age p c' v := E.comp (E.param T pc') R
    exact (sa.trans a'v).not_ge (Ps.blocks Rd cs)
  rcases lt_or_ge a' j with a'j | ja'
  · rcases ploc with hp_eq | ⟨jp, _⟩
    · subst hp_eq
      obtain ⟨b₀, a'b₀, b₀j, Pb₀⟩ :=
        B.levels hreg L (B.roof.relative_roof hreg U B.below.low) pa' a'j
      exact (b₀j.trans_le jv).not_ge (Pb₀.blocks R a'b₀)
    · exact (a'j.not_ge (jp.trans pa'.le)).elim
  · have a'u : a'≤u := a'v.le.trans vu
    have NU : Uncovered d t δ j u a' := uncovered_child Pa' a'v Ppv.reach N
    obtain ⟨m,SG⟩:=anchored_sourceGeometry hreg B U L Xmax ja' ju a'u ul Fj H₀ NU Pa' dp Na'
    have mv : m<v := lt_of_not_ge fun vm=>Ppv.gap _ pa' a'v
      ((show Reach a' m from SG.top.1).lower a'v.le vm)
    have SB : SourceRowsBefore (botElem hreg) d a' t δ :=
      anchored_sourceRowsBefore hreg B U L Xmax ja' a'u ul Fj H₀ NU
    exact skip_parent_child_no_age_le hreg U dp SG (SG.bound.trans_lt U.base.bound) SB Lev mv R

theorem anchored_child_block (ju : j<u) (ul : u≤l)
    (Fj : FixedBelow d j δ) (H₀ : AnchoredPrefix d t δ j u)
    {l_v : Ω} (jv : j≤v) (vu : v≤u) (Nv : ¬Step v)
    (N : Uncovered d t δ j u v) (ploc : p=r ∨ (j≤p ∧ p<v))
    (Rp : RowGuard d p t δ) (SG : SourceGeometry (botElem hreg) d p v t δ l_v) :
    BlockThrough d p v l_v := by
  classical
  haveI : NoMaxOrder Ω := hreg.noMaxOrder
  have dp : d ≤ p := by
    rcases ploc with rfl | ⟨jp, _⟩
    · exact B.below.low.le
    · exact (B.below.low.trans (B.roof.above.trans (B.roof.roof_lt.trans (L.lt.trans_le jp)))).le
  have hk_choice : ∃ k_p, (p = k_p ∨ p ⋖ k_p) ∧ k_p < v ∧ ¬AnyMotion (botElem hreg) d k_p := by
    by_cases Mp : AnyMotion (botElem hreg) d p
    · obtain ⟨k_p, Kp⟩ := exists_covBy_of_noMaxOrder p
      have kp_lt_v : k_p < v :=
        (le_of_not_gt (Kp.2 SG.parent.lt)).lt_of_ne fun e => Nv ⟨p, e ▸ Kp⟩
      have kp_le_t : k_p ≤ t := (kp_lt_v.trans SG.longer).le.trans SG.bound
      exact ⟨k_p, .inr Kp, kp_lt_v, QuietObstruction.safe_succ hreg U Mp Kp kp_le_t⟩
    · exact ⟨p, .inl rfl, SG.parent.lt, Mp⟩
  obtain ⟨k_p, Lkp, kp_lt_v, Nkp⟩ := hk_choice
  have pk : p ≤ k_p := Lkp.elim le_of_eq CovBy.le
  have dkp : d ≤ k_p := dp.trans pk
  have Lev : ∀ s', p < s' → s' < v → ∃ z, s' ≤ z ∧ z < v ∧ PrefixLevel p z :=
    fun s' ps sv => missing_age hreg ps sv.le
      (anchored_no_age_to_child hreg B U L Xmax ju ul Fj H₀ ploc jv vu N SG.parent sv)
  have SBv : SourceRowsBefore (botElem hreg) d v t δ :=
    anchored_sourceRowsBefore hreg B U L Xmax jv vu ul Fj H₀ N
  have NoAge : ∀ z, l_v < z → ¬Age p v z := fun z lv_z Hage =>
    skip_parent_child_no_age_le hreg U dp SG (SG.bound.trans_lt U.base.bound) SBv Lev lv_z Hage
  have R_p_lv : Reach p l_v := reach_trans SG.parent.reach SG.top.1
  have D_p : RootGuard (botElem hreg) d p k_p l_v :=
    Rp.restrict dp R_p_lv (SG.bound.trans_lt U.base.bound) SG.bound Lkp Nkp
  obtain ⟨b_v, Kbv⟩ := exists_covBy_of_noMaxOrder l_v
  have hNo : ¬Age p v b_v := NoAge b_v Kbv.lt
  have hShape : Shape 1 (cons p (fun _ => v)) (cons p (fun _ => b_v)) := by
    refine ⟨?_, ?_, ?_⟩
    · intro i₁ j₁ hij hj
      obtain ⟨rfl, rfl⟩ : i₁ = 0 ∧ j₁ = 1 := by omega
      exact SG.parent.lt
    · intro i₁ j₁ hij hj
      obtain ⟨rfl, rfl⟩ : i₁ = 0 ∧ j₁ = 1 := by omega
      exact SG.parent.lt.trans (SG.longer.trans Kbv.lt)
    · intro i₁ hi
      interval_cases i₁
      exacts [le_rfl, SG.longer.le.trans Kbv.le]
  have hTest : ∃ B_v : Finset Ω, (∀ w' ∈ B_v, w' < b_v) ∧
      ¬∃ g, Response 1 (cons p (fun _ => v)) (cons p (fun _ => b_v)) E E B_v g := by
    by_contra h
    push Not at h
    exact hNo (unfold_E.mpr ⟨hShape, h⟩)
  obtain ⟨B_v, hBlow, hNoResp⟩ := hTest
  have hBle : ∀ w' ∈ B_v, w' ≤ l_v := fun w' hw => Kbv.le_of_lt (hBlow w' hw)
  let G_test : Finset Ω := {botElem hreg, d, p, k_p, v, l_v} ∪ B_v
  have YG : ∀ z ∈ G_test, z ≤ l_v := by
    intro z hz
    simp only [G_test, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hz
    have kp_le_lv : k_p ≤ l_v := (kp_lt_v.trans SG.longer).le
    rcases hz with (rfl | rfl | rfl | rfl | rfl | rfl) | hz
    exacts [botElem_le hreg _, dkp.trans kp_le_lv, pk.trans kp_le_lv, kp_le_lv,
      SG.longer.le, le_rfl, hBle z hz]
  refine ⟨G_test, YG, ?_⟩
  intro F Sub s' f P fd fp
  by_contra! fv
  have Q : PosCopy s' d G_test f := P.restrict Sub
  have O : botElem hreg ∈ G_test := by simp [G_test]
  have dG : d ∈ G_test := by simp [G_test]
  have pG : p ∈ G_test := by simp [G_test]
  have kG : k_p ∈ G_test := by simp [G_test]
  have vG : v ∈ G_test := by simp [G_test]
  have lG : l_v ∈ G_test := by simp [G_test]
  have IB : B_v ⊆ G_test := Finset.subset_union_right
  have M_raise : k_p ≤ f k_p := D_p.raise Q.mono pG kG fp
  have fkp_lt_fv : f k_p < f v := Q.mono k_p kG v vG kp_lt_v
  have p_lt_fv : p < f v := pk.trans_lt (M_raise.trans_lt fkp_lt_fv)
  have R_fv_flv : Reach (f v) (f l_v) := Q.keep 0 _ _ SG.top.1 (fun _ _ => ⟨vG, lG⟩)
  have flv : f l_v < v := by
    by_contra! v_le_flv
    exact SG.parent.gap (f v) p_lt_fv fv (R_fv_flv.lower fv.le v_le_flv)
  have N_lt_v : ∀ z ∈ G_test, f z < v := fun z hz =>
    (YG z hz).eq_or_lt.elim (fun e => (congrArg f e).trans_lt flv)
      (fun g => (Q.mono z hz l_v lG g).trans flv)
  have fd_le_kp : f d ≤ k_p := fd.le.trans dkp
  have W : PosCopy s' k_p G_test (restoreThrough k_p f) := by
    refine ⟨restore_order Q.mono kG M_raise, fun _ _ g => if_pos g.le, ?_, ?_⟩
    · intro z hz
      rcases le_or_gt z k_p with g | g
      · exact (show restoreThrough k_p f z = z from if_pos g).trans_lt
          (g.trans_lt (M_raise.trans_lt (Q.bound _ kG)))
      · exact (show restoreThrough k_p f z = f z from if_neg g.not_ge).trans_lt (Q.bound _ hz)
    · intro m' x' y' e' m_on
      have b_mem := (m_on _ le_rfl).2
      exact D_p.keep hreg U SG.bound e' m_on Q O dG pG kG fp fd_le_kp
        (YG _ b_mem) ((N_lt_v _ b_mem).trans SG.longer).le ((YG _ b_mem).trans_lt Kbv.lt)
        (D_p.fix_below hreg U SG.bound b_v (fun _ u' => Kbv.le_of_lt u'))
  refine hNoResp ⟨restoreThrough k_p f,
    fun x₁ hx₁ y₁ hy₁ hxy => W.mono x₁ (IB hx₁) y₁ (IB hy₁) hxy,
    fun x₁ hx₁ hxp => W.fix x₁ (IB hx₁) (hxp.trans_le pk), ?_, ?_,
    fun m' u' v' hE inB => W.keep m' u' v' hE fun j₁ hj₁ => ⟨IB (inB j₁ hj₁).1, IB (inB j₁ hj₁).2⟩⟩
  · intro i₁ hi hyB
    interval_cases i₁
    · exact show restoreThrough k_p f p = p from if_pos pk
    · exact (lt_irrefl b_v (hBlow b_v hyB)).elim
  · intro x₁ hx₁
    change restoreThrough k_p f x₁ < v
    rcases le_or_gt x₁ k_p with g | g
    · exact (show restoreThrough k_p f x₁ = x₁ from if_pos g).trans_lt (g.trans_lt kp_lt_v)
    · exact (show restoreThrough k_p f x₁ = f x₁ from if_neg g.not_ge).trans_lt (N_lt_v x₁ (IB hx₁))


#print axioms anchored_no_age_to_child
#print axioms anchored_child_block
end LogicUnity.CrossRepo.DotEClosureTerminalSweep
