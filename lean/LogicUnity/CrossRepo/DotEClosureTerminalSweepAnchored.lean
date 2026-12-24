import LogicUnity.CrossRepo.DotEClosureTerminalSweepReady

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

/-- Retain the cofinal root and a finite block anchor, independent of
the number of pieces. This is enough to bypass an old piece even
when the finite-layer base of the next input lies inside it. -/
structure AnchoredPiece (d t δ j p c : Ω) : Prop extends ClosedSealed d t δ p c where
  cofinal : ReachCofinal p p
  anchor : ∃ b,j≤b ∧ b<p ∧ Reach b c ∧ BlockThrough d b c c

def AnchoredPrefix (d t δ j u : Ω) :=
  ∀ z,j≤z→z<u→
    (∃ p c,p≤z ∧ z≤c ∧ c<u ∧ AnchoredPiece d t δ j p c) ∨ GlobalGap d t δ z

def Uncovered (d t δ j u z : Ω) :=
  ¬∃ p c,p≤z ∧ z≤c ∧ c<u ∧ AnchoredPiece d t δ j p c

theorem AnchoredPrefix.swept (H : AnchoredPrefix d t δ j u) : SweptPrefix d t δ j u := by
  intro z jz zu
  rcases H z jz zu with ⟨p,c,pz,zc,cu,S⟩|G
  · exact .inl ⟨p,c,pz,zc,cu,S.toClosedSealed⟩
  exact .inr G

theorem anchored_union
    (H : ∀ z,z<u→∃ u',z<u' ∧ u'<u ∧ AnchoredPrefix d t δ j u') :
    AnchoredPrefix d t δ j u := by
  intro z jz zu
  obtain ⟨u',z',lt,H'⟩:=H z zu
  rcases H' z jz z' with ⟨p',c',pz,zc,cu,S⟩|G
  · exact .inl ⟨p',c',pz,zc,cu.trans lt,S⟩
  exact .inr G

theorem anchored_extend_gap {u' : Ω} (H : AnchoredPrefix d t δ j u)
    (K : u⋖u') (G : GlobalGap d t δ u) : AnchoredPrefix d t δ j u' := by
  intro z jz zu'
  rcases (K.le_of_lt zu').eq_or_lt with rfl|zu
  · exact .inr G
  rcases H z jz zu with ⟨p',c',pz,zc,cu,S⟩|G'
  · exact .inl ⟨p',c',pz,zc,cu.trans K.lt,S⟩
  exact .inr G'

theorem anchored_extend_piece {u' m : Ω} (H : AnchoredPrefix d t δ j u)
    (K : m⋖u') (S : AnchoredPiece d t δ j u m) : AnchoredPrefix d t δ j u' := by
  intro z jz zu'
  rcases lt_or_ge z u with zu|uz
  · rcases H z jz zu with ⟨p',c',pz,zc,cu,S'⟩|G
    · exact .inl ⟨p',c',pz,zc,cu.trans_le ((reach_le S.top.1).trans K.le),S'⟩
    exact .inr G
  exact .inl ⟨u,m,uz,K.le_of_lt zu',K.lt,S⟩

/-- An ancestor reaching an uncovered point cannot lie in a swept piece. -/
theorem uncovered_ancestor {s z : Ω} (sz : s≤z) (R : Reach s z)
    (N : Uncovered d t δ j u z) : Uncovered d t δ j u s := by
  rintro ⟨p,c,ps,sc,cu,S⟩
  have Rps : Reach p s := (show Reach p c from S.top.1).lower ps sc
  exact N ⟨p,c,ps.trans sz,S.top.2 (reach_trans Rps R),cu,S⟩

/-- More subtly, a candidate first reach-child of a parent reaching
an uncovered later point cannot lie in an old piece either. This
handles the earlier first-age alternatives used in child geometry. -/
theorem uncovered_child {p s z : Ω} (A : ReachParent p s) (sz : s<z)
    (R : Reach p z) (N : Uncovered d t δ j u z) : Uncovered d t δ j u s := by
  rintro ⟨a,c,as,sc,cu,S⟩
  have cz : c<z := lt_of_not_ge fun zc=>N ⟨a,c,as.trans sz.le,zc,cu,S⟩
  have pa : p<a := lt_of_not_ge fun ap=>
    cz.not_ge (S.top.2 (reach_trans ((show Reach a c from S.top.1).lower ap
      (A.lt.le.trans sc)) R))
  rcases as.eq_or_lt with rfl|as
  · exact A.no_cofinal S.cofinal
  exact A.gap a pa as ((show Reach a c from S.top.1).lower as.le sc)

theorem anchored_fixed_at_uncovered {s : Ω} (js : j≤s) (su : s≤u)
    (Fj : FixedBelow d j δ) (H : AnchoredPrefix d t δ j u)
    (N : Uncovered d t δ j u s) : FixedBelow d s δ := by
  intro n i x y e V sn M iN dx xs
  rcases lt_or_ge (x i) j with xj|jx
  · exact Fj e V (js.trans sn) M iN dx xj
  rcases H _ jx (xs.trans_le su) with ⟨p',c',px,xc,cu,C⟩|⟨_,_,G⟩
  · have cs : c'<s := lt_of_not_ge fun sc=>N ⟨p',c',px.trans xs.le,sc,cu,C⟩
    exact C.fixedAbove e V (cs.trans_le sn) M iN px xc
  exact G e V M iN rfl

variable (hreg : OmegaRegular Ω)
variable (B : FarRoof (botElem hreg) d r a w k c l t δ)
variable (U : QuietObstruction q d t δ) (L : LayerEnd c j)
variable (Xmax : MaxCofinalCover (botElem hreg) d r t δ)
include hreg B U L Xmax

/-- The first component supplies the stronger anchor certificate. -/
theorem first_anchored_piece (T : TerminalCofinalPin d j l t δ v wv lv) :
    AnchoredPiece d t δ j v lv := by
  haveI : NoMaxOrder Ω := hreg.noMaxOrder
  obtain ⟨lv',K⟩:=exists_covBy_of_noMaxOrder lv
  have Closed : ClosedSealed d t δ v lv := by
    refine ⟨first_component_closed_immediate hreg B U L T Xmax,?_⟩
    intro n i x y e V far M s vx xl
    exact (terminal_component_fixed_above hreg B U Xmax L T K) e V
      (le_of_not_gt (K.2 far)) M s (T.guard_tail.low.le.trans vx) (xl.trans_lt K.lt)
  obtain ⟨b,jb,bv,Rb,Top,Blk⟩:=terminal_prior_block hreg B U L T
  exact ⟨Closed,T.cofinal,⟨b,jb.le,bv,Top.1,Blk⟩⟩

theorem first_anchored_prefix (T : TerminalCofinalPin d j l t δ v wv lv)
    {u' : Ω} (K : lv⋖u') : AnchoredPrefix d t δ j u' := by
  intro z jz zu
  rcases lt_or_ge z v with zv|vz
  · have H := first_swept_prefix hreg B U L Xmax T K
    rcases H z jz zu with ⟨p',c',pz,zc,cu,C⟩|G
    · right
      refine ⟨fun w h g Q=>before_terminal_no_pin hreg B U L T jz zv g Q, ?_,?_⟩
      · intro Nz
        have zl := zv.le.trans ((T.lt_w.trans T.step.lt).le.trans T.le_l)
        have NT : ¬∃ a w' l',a≤z ∧ TerminalCofinalPin d j l t δ a w' l' := by
          rintro ⟨a,w',l',az,T'⟩
          exact before_terminal_no_pin hreg B U L T T'.above_j.le (az.trans_lt zv) T'.lt_w T'.pin
        exact rowGuard_of_fixedBelow_bounded_terminal hreg B U Xmax L zl NT
          (fun a ja az=>T.fixed_below a ja (az.trans zv.le)) z jz le_rfl Nz
      intro n i x y e V M s eq
      have dx : d≤x i := (B.below.low.trans (B.roof.above.trans (B.roof.roof_lt.trans
        (L.lt.trans_le jz)))).le.trans_eq eq.symm
      have xn : x i<y n := (e.shape.le _ s.le).trans_lt (e.shape.right _ _ s le_rfl)
      rcases le_or_gt v (y n) with vn|nv
      · exact (T.fixed_below v T.above_j.le le_rfl) e V vn M s dx (eq.trans_lt zv)
      exact (T.fixed_below (y n) (jz.trans (eq.symm.trans_le xn.le)) nv.le) e V le_rfl M s dx xn
    · exact .inr G
  exact .inl ⟨v,lv,vz,K.le_of_lt zu,K.lt,first_anchored_piece hreg B U L Xmax T⟩

/-- Every relevant earlier active row of an uncovered node is already
available, even if arbitrarily many swept pieces precede it. -/
theorem anchored_sourceRowsBefore {s : Ω} (js : j≤s) (su : s≤u) (ul : u≤l)
    (Fj : FixedBelow d j δ) (H : AnchoredPrefix d t δ j u)
    (N : Uncovered d t δ j u s) : SourceRowsBefore (botElem hreg) d s t δ := by
  intro a' as Ma R
  have rs : r≤s := (B.roof.above.trans (B.roof.roof_lt.trans (L.lt.trans_le js))).le
  have ra' : r≤a' := B.below.source_above rs Ma.choose_spec.1 R
  rcases ra'.eq_or_lt with rfl|ra'
  · exact B.top.row
  rcases le_or_gt a' c with ac|ca
  · have S := B.roof.local_seal hreg U B.below.low
    exact ((L.lt.trans_le js).not_ge (S.test.isolates S.low S.reach ra' ac R)).elim
  rcases lt_or_ge a' j with aj|ja
  · have Fa := (L.all _ aj).resolve_left ca.not_gt
    exact (no_step_of_reach R as (step_of_finiteLayer_lt Fa ca)).elim
  have Na := no_step_of_reach R as
  have NU := uncovered_ancestor as.le R N
  rcases H a' ja (as.trans_le su) with P|⟨_,G,_⟩
  · exact (NU P).elim
  have F := anchored_fixed_at_uncovered ja (as.le.trans su) Fj H NU
  exact sourceRow_of_rowGuard hreg (G Na)
    (no_incomingPin_of_fixedBelow_at hreg B U L ja (as.le.trans (su.trans ul)) F)

/-- Local geometry of an uncovered nonstep child. Its previous
components do not appear in the restoration tests. -/
theorem anchored_sourceGeometry {s p : Ω} (js : j≤s) (ju : j<u) (su : s≤u) (ul : u≤l)
    (Fj : FixedBelow d j δ) (H : AnchoredPrefix d t δ j u)
    (N : Uncovered d t δ j u s) (P : ReachParent p s) (dp : d≤p) (Ns : ¬Step s) :
    ∃ m, SourceGeometry (botElem hreg) d p s t δ m := by
  haveI : NoMaxOrder Ω := hreg.noMaxOrder
  have sl := su.trans ul
  have st := sl.trans B.top.bound
  have F := anchored_fixed_at_uncovered js su Fj H N
  have Rg : RowGuard d s t δ := by
    rcases su.eq_or_lt with rfl|su
    · exact swept_guard_if_no_pin hreg B U L Xmax ju ul Fj H.swept Ns
        (fun z h sz Q=>P.no_cofinal (Q.cofinal sz))
    rcases H s js su with C|⟨_,G,_⟩
    · exact (N C).elim
    exact G Ns
  have SR := sourceRow_of_rowGuard hreg Rg (no_incomingPin_of_fixedBelow_at hreg B U L js sl F)
  have Flat := F.flat hreg U st Ns
  have rs : r≤s := (B.roof.above.trans (B.roof.roof_lt.trans (L.lt.trans_le js))).le
  have Rrs : Reach r s := (show Reach r l from B.top.top.1).lower rs sl
  obtain ⟨m,Hm⟩:=bounded_reach_top (j:=s) (l:=l) (fun _ R=>B.top.top.2 (reach_trans Rrs R))
  obtain ⟨s',K⟩:=exists_covBy_of_noMaxOrder s
  have Rss' := F.further hreg U (dp.trans_lt P.lt) st Ns K
  exact ⟨m,⟨P,Ns,SR,flatRoof_of_le Flat dp,K.lt.trans_le (Hm.2 Rss'),Hm,
    (B.top.top.2 (reach_trans Rrs Hm.1)).trans B.top.bound⟩⟩

#print axioms AnchoredPrefix.swept
#print axioms anchored_union
#print axioms anchored_extend_gap
#print axioms anchored_extend_piece
#print axioms uncovered_ancestor
#print axioms uncovered_child
#print axioms anchored_fixed_at_uncovered
#print axioms first_anchored_piece
#print axioms first_anchored_prefix
#print axioms anchored_sourceRowsBefore
#print axioms anchored_sourceGeometry
end LogicUnity.CrossRepo.DotEClosureTerminalSweep
