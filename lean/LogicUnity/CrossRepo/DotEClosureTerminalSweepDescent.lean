import LogicUnity.CrossRepo.DotEClosureTerminalSweepBlocks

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
/-- Descend through any previous ancestor, including one inside an
arbitrarily old sealed piece. The finite-layer base is generalized:
it need not be nonstep, and may change when an old piece is bypassed.
The piece's finite block anchor lies strictly earlier. -/
theorem anchored_descent (ju : j<u) (ul : u≤l)
    (Fj : FixedBelow d j δ) (H : AnchoredPrefix d t δ j u)
    {y_hi : Ω} (uy : u<y_hi) (yl : y_hi≤l) :
    ∀ s,j≤s→s≤u→¬Step s→¬Reach s y_hi→
      ∀ w₀,FiniteLayer w₀ u→Reach s w₀→
        ∀ z_blk l_tail,u≤z_blk→z_blk<y_hi→l_tail<y_hi→BlockThrough d s z_blk l_tail→
      ∃ p_anc z_fin l_cut,(p_anc=r ∨ (j≤p_anc ∧ p_anc≤u)) ∧
        RowGuard d p_anc t δ ∧ Reach p_anc y_hi ∧
        u≤z_fin ∧ z_fin<y_hi ∧ l_cut<y_hi ∧ BlockThrough d p_anc z_fin l_cut := by
  classical
  haveI : NoMaxOrder Ω := hreg.noMaxOrder
  intro s
  induction s using WellFoundedLT.induction with
  | ind s ih =>
    intro js su Ns nRy w₀ Fw₀u Rsw₀ z_blk l_tail uz_blk zblk_y ltail_y T_tail
    by_cases HS : Uncovered d t δ j u s
    · by_cases Cs : ReachCofinal s s
      · have js' : j<s := js.lt_of_ne fun eq=>layerEnd_not_cofinal L (eq.symm ▸ Cs)
        have ds : d<s := B.below.low.trans (B.roof.above.trans (B.roof.roof_lt.trans (L.lt.trans js')))
        have st : s≤t := su.trans (ul.trans B.top.bound)
        obtain ⟨a_s,m,H_s,mt⟩:=Cs.shared U ds st
        have Rsm := H_s.closed hreg Cs
        have Top : IsGreatest {z | Reach s z} m :=
          ⟨Rsm,fun _ R=>H_s.top.2 (reach_trans H_s.to_limit R)⟩
        have my : m<y_hi := lt_of_not_ge fun ym=>nRy (Rsm.lower (su.trans_lt uy).le ym)
        have wm : w₀≤m := Top.2 Rsw₀
        obtain ⟨b,g,bs,Rbs⟩:=Cs (max a_s j) (max_lt H_s.below js')
        have jb := (le_max_right a_s j).trans_lt g
        have ab := ((le_max_left a_s j).trans_lt g).le
        have Nb := no_step_of_reach Rbs bs
        have R'_b : IsGreatest {z | Reach b z} m :=
          ⟨H_s.common b (H_s.above.trans_le ab) bs Rbs,fun _ R=>H_s.sub ab bs.le R⟩
        have nRby : ¬Reach b y_hi := fun R=>my.not_ge (R'_b.2 R)
        have Ub := uncovered_ancestor bs.le Rbs HS
        have Rb : RowGuard d b t δ := by
          rcases H b jb.le (bs.trans_le su) with C|⟨_,G,_⟩
          · exact (Ub C).elim
          exact G Nb
        have db : d<b := B.below.low.trans (B.roof.above.trans (B.roof.roof_lt.trans (L.lt.trans jb)))
        have hk : ∃ k_b,(b=k_b ∨ b⋖k_b) ∧ k_b≤m ∧ ¬AnyMotion (botElem hreg) d k_b := by
          by_cases Mb : AnyMotion (botElem hreg) d b
          · obtain ⟨k_b,Kb⟩:=exists_covBy_of_noMaxOrder b
            have kbs := le_of_not_gt (Kb.2 bs)
            exact ⟨k_b,.inr Kb,kbs.trans (reach_le Rsm),QuietObstruction.safe_succ hreg U Mb Kb
              (kbs.trans st)⟩
          exact ⟨b,.inl rfl,bs.le.trans (reach_le Rsm),Mb⟩
        obtain ⟨k_b,Lkb,kbm,Nkb⟩:=hk
        have bk : b≤k_b := Lkb.elim le_of_eq CovBy.le
        have D_b : RootGuard (botElem hreg) d b k_b m :=
          Rb.restrict db.le R'_b.1 (mt.trans_lt U.base.bound) mt Lkb Nkb
        have Tb := (D_b.last_test hreg U mt kbm R'_b).block (db.le.trans bk)
        rcases le_or_gt u m with um|mu
        · exact ih b bs jb.le (bs.le.trans su) Nb nRby w₀ Fw₀u (reach_trans Rbs Rsw₀)
            m m um my my Tb
        · have Fmu := finiteLayer_from_mid Fw₀u wm mu.le
          have Tb' : BlockThrough d b u u := (Tb.enlarge Fmu.le).finite Fmu le_rfl
          exact ih b bs jb.le (bs.le.trans su) Nb nRby w₀ Fw₀u (reach_trans Rbs Rsw₀)
            u u le_rfl uy uy Tb'
      · obtain ⟨p,loc,Np,P⟩:=reachParent_in_band hreg B U Xmax L js (su.trans ul) Cs
        have dp : d≤p := by
          rcases loc with rfl|⟨jp,ps⟩
          · exact B.below.low.le
          exact (B.below.low.trans (B.roof.above.trans (B.roof.roof_lt.trans (L.lt.trans_le jp)))).le
        obtain ⟨m,SG⟩:=anchored_sourceGeometry hreg B U L Xmax js ju su ul Fj H HS P dp Ns
        have my : m<y_hi := lt_of_not_ge fun ym=>nRy
          ((show Reach s m from SG.top.1).lower (su.trans_lt uy).le ym)
        have Rp : RowGuard d p t δ := by
          rcases loc with rfl|⟨jp,ps⟩
          · exact B.guard hreg
          have Up := uncovered_ancestor ps.le P.reach HS
          rcases H p jp (ps.trans_le su) with C|⟨_,G,_⟩
          · exact (Up C).elim
          exact G Np
        have T_p := anchored_child_block hreg B U L Xmax ju ul Fj H js su Ns HS loc Rp SG
        have T_new : BlockThrough d p z_blk (max l_tail m) :=
          (T_tail.enlarge (le_max_left l_tail m)).compose (T_p.enlarge (le_max_right l_tail m))
        by_cases Rpy : Reach p y_hi
        · exact ⟨p,z_blk,max l_tail m,loc.imp_right fun ⟨jp,ps⟩=>⟨jp,ps.le.trans su⟩,
            Rp,Rpy,uz_blk,zblk_y,max_lt ltail_y my,T_new⟩
        · rcases loc with rfl|⟨jp,ps⟩
          · have ry : p<y_hi := (B.roof.above.trans (B.roof.roof_lt.trans (L.lt.trans_le js))).trans
              (su.trans_lt uy)
            exact (Rpy ((show Reach p l from B.top.top.1).lower ry.le yl)).elim
          exact ih p ps jp (ps.le.trans su) Np Rpy w₀ Fw₀u (reach_trans P.reach Rsw₀)
            z_blk (max l_tail m) uz_blk zblk_y (max_lt ltail_y my) T_new
    · unfold Uncovered at HS
      push Not at HS
      obtain ⟨p,c',ps,sc,cu,S⟩:=HS
      have Rps := (show Reach p c' from S.top.1).lower ps sc
      have wc : w₀≤c' := S.top.2 (reach_trans Rps Rsw₀)
      have Fcu := finiteLayer_from_mid Fw₀u wc cu.le
      obtain ⟨b,jb,bp,Rbc,Tb⟩:=S.anchor
      have Nb := no_step_of_reach Rbc (bp.trans_le (ps.trans sc))
      have Tb' : BlockThrough d b u u := (Tb.enlarge Fcu.le).finite Fcu le_rfl
      by_cases Rby : Reach b y_hi
      · have Bu : b<u := bp.trans_le (ps.trans su)
        have Ub : Uncovered d t δ j u b := by
          rintro ⟨a,m,ab,bm,mu,S'⟩
          exact (mu.trans uy).not_ge (S'.top.2 (reach_trans
            ((show Reach a m from S'.top.1).lower ab bm) Rby))
        have Rb : RowGuard d b t δ := by
          rcases H b jb Bu with C|⟨_,G,_⟩
          · exact (Ub C).elim
          exact G Nb
        exact ⟨b,u,u,.inr ⟨jb,Bu.le⟩,Rb,Rby,le_rfl,uy,uy,Tb'⟩
      exact ih b (bp.trans_le ps) jb (bp.le.trans (ps.trans su)) Nb Rby
        c' Fcu Rbc u u le_rfl uy uy Tb'

/-- A new point carrying no strict pin is itself a global gap:
arbitrary preceding closed pieces, including accumulations of
such pieces, cannot obstruct progress. -/
theorem anchored_gap (ju : j<u) (ul : u≤l) (Fj : FixedBelow d j δ)
    (H : AnchoredPrefix d t δ j u) (NP : NoStrictPin u) :
    GlobalGap d t δ u := by
  classical
  refine ⟨NP,fun Nu=>swept_guard_if_no_pin hreg B U L Xmax ju ul Fj H.swept Nu NP,?_⟩
  intro n i x y e V Md s xi
  by_contra neq
  have m := (e.shape.le _ s.le).lt_of_ne neq
  have uy : u<y i := xi ▸ m
  obtain ⟨yl,Fix⟩:=swept_fixThrough hreg B U L Xmax ju ul H.swept e V s Md xi m
  obtain ⟨w₀,w₀u,Nw₀,Fw₀u⟩:=exists_nonstep_base_of_finiteLayer u
  have jw₀ : j≤w₀ := by
    by_contra! w₀j
    exact layerEnd_not_step hreg L
      (step_of_finiteLayer_lt (finiteLayer_of_le Fw₀u w₀j.le ju.le) w₀j)
  by_cases Rw₀ : Reach w₀ (y i)
  · have G : RowGuard d w₀ t δ := by
      rcases w₀u.eq_or_lt with rfl|w₀u
      · exact swept_guard_if_no_pin hreg B U L Xmax ju ul Fj H.swept Nw₀ NP
      rcases H w₀ jw₀ w₀u with ⟨p,c',pw,wc,cu,S⟩|⟨_,G,_⟩
      · exact ((cu.trans uy).not_ge (S.top.2 (reach_trans
          ((show Reach p c' from S.top.1).lower pw wc) Rw₀))).elim
      exact G Nw₀
    have Z := (G e V s (w₀u.trans uy.le) (yl.trans B.top.bound) Rw₀ Md).1
    exact neq (marked_finite e Z s.le (xi.symm ▸ Fw₀u))
  have T_init : BlockThrough d w₀ u u :=
    ((blockThrough_refl d w₀).enlarge Fw₀u.le).finite Fw₀u le_rfl
  obtain ⟨p,z_fin,l_cut,ploc,Rp,Rpy,uz_fin,zfin_y,lcut_y,T_blk⟩ :=
    anchored_descent hreg B U L Xmax ju ul Fj H uy yl w₀ jw₀ w₀u Nw₀ Rw₀
      w₀ Fw₀u (reach_refl w₀) u u le_rfl uy uy T_init
  have pu : p≤u := by
    rcases ploc with rfl|⟨_,pu⟩
    · exact (B.roof.above.trans (B.roof.roof_lt.trans (L.lt.trans ju))).le
    exact pu
  have Mp : Marked (Response n x y E E) (y n) p p :=
    (Rp e V s (pu.trans uy.le) (yl.trans B.top.bound) Rpy Md).1
  obtain ⟨A,LA,WA⟩:=T_blk
  obtain ⟨P,LP,WP⟩:=Mp
  have du := B.below.low.trans (B.roof.above.trans (B.roof.roof_lt.trans (L.lt.trans ju)))
  have yyn := e.shape.right _ _ s le_rfl
  let G : Finset Ω := {d,p,z_fin,y i} ∪ (A∪P)
  obtain ⟨f,Resp,X⟩:=Fix G (by
    intro z hz
    simp only [G,Finset.mem_union,Finset.mem_insert,Finset.mem_singleton] at hz
    rcases hz with (rfl|rfl|rfl|rfl)|hz|hz
    exacts [du.trans (uy.trans yyn),pu.trans_lt (uy.trans yyn),zfin_y.trans yyn,yyn,
      (LA z hz).trans_lt (lcut_y.trans yyn),LP z hz])
  have fd : f d=d := X d (by simp [G]) le_rfl
  have PC : PosCopy (x n) d G f := ⟨Resp.mono,fun _ hz g=>X _ hz g.le,Resp.bound,Resp.keep⟩
  have fp := WP _ _ Resp (fun _ hz=>by simp [G,hz])
  have fz := WA G (fun _ hz=>by simp [G,hz]) _ _ PC fd fp
  have yG : y i∈G := by simp [G]
  exact (uz_fin.trans fz).not_gt ((Resp.mono _ (by simp [G]) _ yG zfin_y).trans_eq
    ((Resp.pin _ s.le yG).trans xi))

#print axioms anchored_descent
#print axioms anchored_gap
end LogicUnity.CrossRepo.DotEClosureTerminalSweep
