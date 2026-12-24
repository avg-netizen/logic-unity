import LogicUnity.CrossRepo.DotEClosureTerminalSeal

namespace LogicUnity.CrossRepo.JointPinsClosureTerminalPin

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

universe u
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω]
variable {a b c d p q r t w k l v j δ u u_hi y_hi : Ω}
variable {n i : ℕ} {x y : ℕ → Ω}
variable (hreg : OmegaRegular Ω)
local notation "o" => botElem hreg
variable (B : FarRoof (botElem hreg) d r a w k c l t δ)
  (U : QuietObstruction q d t δ) (J : LeastObstructionBound δ)
  (Xmax : MaxCofinalCover (botElem hreg) d r t δ)

include hreg B U Xmax in
/-- Assuming no `TerminalCofinalPin` occurs at or below `u_hi`, given `FixedBelow` on `[j, u_hi]`
(`u_hi ≤ l`), **every** nonstep `v ∈ [j, u_hi]` (both cofinal and non-cofinal) carries
`RowGuard d v t δ`. -/
theorem rowGuard_of_fixedBelow_bounded_terminal (L : LayerEnd c j) (ul : u_hi ≤ l)
    (NoTerm : ¬∃ v w_v l_v, v ≤ u_hi ∧ TerminalCofinalPin d j l t δ v w_v l_v)
    (Hbelow : ∀ z, j ≤ z → z ≤ u_hi → FixedBelow d z δ) :
    ∀ v, j ≤ v → v ≤ u_hi → ¬Step v → RowGuard d v t δ := by
  classical
  haveI : NoMaxOrder Ω := hreg.noMaxOrder
  intro v
  induction v using WellFoundedLT.induction with
  | ind v ih =>
    intro jv vu Nv
    by_cases Cv : ReachCofinal v v
    · have jv_lt : j < v := jv.lt_of_ne fun e => layerEnd_not_cofinal L (e ▸ Cv)
      have vl : v ≤ l := vu.trans ul
      have rv : r < v := B.roof.above.trans (B.roof.roof_lt.trans (L.lt.trans jv_lt))
      have dv : d < v := B.below.low.trans rv
      have vt : v ≤ t := vl.trans B.top.bound
      have Hbelow_v : ∀ z, j ≤ z → z ≤ v → FixedBelow d z δ :=
        fun z jz zv => Hbelow z jz (zv.trans vu)
      have GT_v : GuardTail d v t δ := by
        refine ⟨dv, vt, fun z zv => ?_⟩
        obtain ⟨b, mzb, bv, Rbv⟩ := Cv (max j z) (max_lt jv_lt zv)
        have jb : j ≤ b := ((le_max_left j z).trans_lt mzb).le
        have zb : z < b := (le_max_right j z).trans_lt mzb
        have Nb : ¬Step b := no_step_of_reach Rbv bv
        exact ⟨b, zb, bv, Rbv, ih b bv jb (bv.le.trans vu) Nb⟩
      have Spine_v : SpineStop d v :=
        spineStop_of_fixedBelow hreg B U L jv_lt vl Hbelow_v
      have NoPin_v : ¬IncomingPin d v :=
        no_incomingPin_of_fixedBelow_at hreg B U L jv vl (Hbelow v jv vu)
      obtain ⟨a_s, l_v, H_s, _⟩ := Cv.shared U dv vt
      have R_v_lv : Reach v l_v := H_s.closed hreg Cv
      have lv_top : IsGreatest {z | Reach v z} l_v :=
        ⟨R_v_lv, fun _ Rvz => H_s.top.2 (reach_trans H_s.to_limit Rvz)⟩
      have R_r_v : Reach r v := (show Reach r l from B.top.top.1).lower rv.le vl
      have lv_le_l : l_v ≤ l := B.top.top.2 (reach_trans R_r_v R_v_lv)
      have hrow_ne : ∀ ⦃n' i' : ℕ⦄ ⦃x' y' : ℕ → Ω⦄,
          E n' x' y' → y' n' < δ → y' n' ≠ l_v → i' < n' → v ≤ y' i' → y' i' ≤ t →
          Reach v (y' i') → Marked (Response n' x' y' E E) (y' n') d d →
            Marked (Response n' x' y' E E) (y' n') v v ∧
            ∀ m' ≤ n', x' m' ≤ v → x' m' = y' m' := by
        intro n' i' x' y' e' V' yn_ne s' v_yi' yi'_t Rvy' Md'
        rcases GT_v.dichotomy hreg U Spine_v e' V' s' v_yi' yi'_t Rvy' Md' with Mv | ⟨Kyn', Mot'⟩
        · refine ⟨Mv, fun m' hm' x_le => ?_⟩
          rcases x_le.lt_or_eq with xlt | xeq
          · exact GT_v.before e' V' s' v_yi' yi'_t Rvy' Md' hm' xlt
          · exact marked_finite e' Mv hm' (xeq.symm ▸ FiniteLayer.base v)
        · exfalso
          have Pin' : DirectPin v (y' i') (y' n') :=
            guardTail_pin_unconditional hreg U GT_v Mot' Kyn' yi'_t Rvy'
          have yi'_lt_lv : y' i' < l_v :=
            guardTail_taller_unconditional hreg U GT_v Pin' Mot'.1 lv_top
          have yn'_lt_lv : y' n' < l_v :=
            (le_of_not_gt (Kyn'.2 yi'_lt_lv)).lt_of_ne yn_ne
          exact no_subhorizon_pin_of_fixedBelow hreg B U L jv_lt vl Hbelow_v
            Mot'.1 yn'_lt_lv R_v_lv Pin'
      intro n x y i e V s v_yi yi_t Rvy Md
      by_cases h_ne : y n ≠ l_v
      · exact hrow_ne e V h_ne s v_yi yi_t Rvy Md
      · push Not at h_ne
        rcases GT_v.dichotomy hreg U Spine_v e V s v_yi yi_t Rvy Md with Mv | ⟨Kyn, Mot⟩
        · refine ⟨Mv, fun m hm x_le => ?_⟩
          rcases x_le.lt_or_eq with xlt | xeq
          · exact GT_v.before e V s v_yi yi_t Rvy Md hm xlt
          · exact marked_finite e Mv hm (xeq.symm ▸ FiniteLayer.base v)
        · exfalso
          have Kwl : y i ⋖ l_v := h_ne ▸ Kyn
          have Mot_l : Motion d l_v v (y i) := h_ne ▸ Mot
          have Pin_l : DirectPin v (y i) l_v :=
            guardTail_pin_unconditional hreg U GT_v Mot_l Kwl yi_t Rvy
          have P_v_yi : ReachParent v (y i) := by
            refine ⟨Mot.1, Rvy, fun z vz zyi Rz => ?_⟩
            obtain ⟨z_next, Kz⟩ := exists_covBy_of_noMaxOrder z
            have zn_lt_lv : z_next < l_v := (le_of_not_gt (Kz.2 zyi)).trans_lt Kwl.lt
            have Pin_z : DirectPin v z z_next := Pin_l.pull Rz vz Kz
            exact no_subhorizon_pin_of_fixedBelow hreg B U L jv_lt vl Hbelow_v
              vz zn_lt_lv R_v_lv Pin_z
          have closed_mid : ∀ ⦃z y'⦄, v < z → z < y i → Reach z y' → y' < y i := by
            intro z y' vz zyi Rzy'
            by_contra! yi_le
            exact P_v_yi.gap z vz zyi (Rzy'.lower zyi.le yi_le)
          exact NoTerm ⟨v, y i, l_v, vu, jv_lt, Mot.1, Kwl, lv_le_l, Cv, lv_top, Hbelow_v,
            Spine_v, NoPin_v, GT_v, Mot_l, Pin_l, P_v_yi, closed_mid, hrow_ne⟩
    · obtain ⟨p, ploc, Np, Ppv⟩ := reachParent_in_band hreg B U Xmax L jv (vu.trans ul) Cv
      have Rp : RowGuard d p t δ := by
        rcases ploc with rfl | ⟨jp, pv⟩
        · exact B.guard hreg
        · exact ih p pv jp (pv.le.trans vu) Np
      have dp : d ≤ p := by
        rcases ploc with rfl | ⟨jp, _⟩
        · exact B.below.low.le
        · exact (B.below.low.trans (B.roof.above.trans (B.roof.roof_lt.trans (L.lt.trans_le jp)))).le
      exact (Hbelow v jv vu).row Ppv Rp dp

include hreg B U Xmax in
/-- Assuming no `TerminalCofinalPin` occurs at or below `u_hi`, under `FixedBelow` on `[j, u_hi]`
(`u_hi ≤ l`), every `v ∈ [j, u_hi]` satisfies `SourceRowsBefore (o) d v t δ`. -/
theorem sourceRowsBefore_of_fixedBelow_bounded_terminal (L : LayerEnd c j) (ul : u_hi ≤ l)
    (NoTerm : ¬∃ v w_v l_v, v ≤ u_hi ∧ TerminalCofinalPin d j l t δ v w_v l_v)
    (Hbelow : ∀ z, j ≤ z → z ≤ u_hi → FixedBelow d z δ)
    (jv : j ≤ v) (vu : v ≤ u_hi) :
    SourceRowsBefore (o) d v t δ := by
  intro z zv Mz Rzv
  have rv : r ≤ v := (B.roof.above.trans (B.roof.roof_lt.trans (L.lt.trans_le jv))).le
  have rz : r ≤ z := B.below.source_above rv Mz.choose_spec.1 Rzv
  rcases rz.eq_or_lt with rfl | rz'
  · exact B.top.row
  rcases le_or_gt z c with zc | cz
  · have S := B.roof.local_seal hreg U B.below.low
    exact ((L.lt.trans_le jv).not_ge (S.test.isolates S.low S.reach rz' zc Rzv)).elim
  rcases lt_or_ge z j with zj | jz
  · have Fz : FiniteLayer c z := (L.all _ zj).resolve_left cz.not_gt
    exact (no_step_of_reach Rzv zv (step_of_finiteLayer_lt Fz cz)).elim
  have Nz : ¬Step z := no_step_of_reach Rzv zv
  have zu : z ≤ u_hi := zv.le.trans vu
  have Rwz : RowGuard d z t δ :=
    rowGuard_of_fixedBelow_bounded_terminal hreg B U Xmax L ul NoTerm Hbelow z jz zu Nz
  exact sourceRow_of_rowGuard hreg Rwz
    (no_incomingPin_of_fixedBelow_at hreg B U L jz (zu.trans ul) (Hbelow z jz zu))

include hreg B U Xmax in
/-- Assuming no `TerminalCofinalPin` occurs at or below `u_hi`, every nonstep, non-cofinal
`w_lim ∈ [j, u_hi]` failing to reach `y_hi ∈ (w_lim, l]` admits a nested
`SourceGeometry (o) d p w_lim t δ l_w` with `p = r ∨ (j ≤ p ∧ p < w_lim)`, `¬Step p`,
and `w_lim < l_w < y_hi`. -/
theorem sourceGeometry_of_unreached_bounded_terminal (L : LayerEnd c j) (ul : u_hi ≤ l)
    (NoTerm : ¬∃ v w_v l_v, v ≤ u_hi ∧ TerminalCofinalPin d j l t δ v w_v l_v)
    (Hbelow : ∀ z, j ≤ z → z ≤ u_hi → FixedBelow d z δ)
    {w_lim : Ω} (jw : j ≤ w_lim) (wu : w_lim ≤ u_hi) (Nw : ¬Step w_lim)
    (noCw : ¬ReachCofinal w_lim w_lim)
    (wy : w_lim < y_hi) (yl : y_hi ≤ l) (nR : ¬Reach w_lim y_hi) :
    ∃ p l_w, (p = r ∨ (j ≤ p ∧ p < w_lim)) ∧ ¬Step p ∧
      w_lim < l_w ∧ l_w < y_hi ∧ SourceGeometry (o) d p w_lim t δ l_w := by
  haveI : NoMaxOrder Ω := hreg.noMaxOrder
  have wl : w_lim ≤ l := wu.trans ul
  have Hw : FixedBelow d w_lim δ := Hbelow w_lim jw wu
  have Rw : RowGuard d w_lim t δ :=
    rowGuard_of_fixedBelow_bounded_terminal hreg B U Xmax L ul NoTerm Hbelow w_lim jw wu Nw
  obtain ⟨p, ploc, Np, Ppw⟩ := reachParent_in_band hreg B U Xmax L jw wl noCw
  have dp : d ≤ p := by
    rcases ploc with rfl | ⟨jp, _⟩
    · exact B.below.low.le
    · exact (B.below.low.trans (B.roof.above.trans (B.roof.roof_lt.trans (L.lt.trans_le jp)))).le
  have dw : d < w_lim :=
    B.below.low.trans (B.roof.above.trans (B.roof.roof_lt.trans (L.lt.trans_le jw)))
  have wt : w_lim ≤ t := wl.trans B.top.bound
  have Flat_w : FlatRoof p w_lim := flatRoof_of_le (Hw.flat hreg U wt Nw) dp
  have SR_w : SourceRow (o) d w_lim t δ :=
    sourceRow_of_rowGuard hreg Rw (no_incomingPin_of_fixedBelow_at hreg B U L jw wl Hw)
  obtain ⟨w', Kw⟩ := exists_covBy_of_noMaxOrder w_lim
  have Rww' : Reach w_lim w' := Hw.further hreg U dw wt Nw Kw
  let Bad : Set Ω := {v' | w_lim < v' ∧ ¬Reach w_lim v'}
  obtain ⟨m_bad, ⟨wmb, nRmb⟩, mb_min⟩ := (@wellFounded_lt Ω _ _).has_min Bad ⟨y_hi, wy, nR⟩
  have mb_le : m_bad ≤ y_hi := le_of_not_gt fun h => mb_min y_hi ⟨wy, nR⟩ h
  have reach_below : ∀ z, w_lim ≤ z → z < m_bad → Reach w_lim z := by
    intro z wz zmb
    rcases wz.eq_or_lt with rfl | wz'
    · exact reach_refl w_lim
    by_contra nRz
    exact mb_min z ⟨wz', nRz⟩ zmb
  have step_mb : Step m_bad := by
    by_contra nS
    apply nRmb
    refine reach_right_limit wmb ?_ reach_below
    intro z zmb
    obtain ⟨z', Kz⟩ := exists_covBy_of_noMaxOrder z
    have z'le : z' ≤ m_bad := le_of_not_gt (Kz.2 zmb)
    exact ⟨z', Kz.lt, z'le.lt_of_ne fun e => nS ⟨z, e ▸ Kz⟩⟩
  obtain ⟨l_w, Klw⟩ := step_mb
  have w'_lt_mb : w' < m_bad := by
    by_contra! h
    exact nRmb (Rww'.lower wmb.le h)
  have w_lt_lw : w_lim < l_w := Kw.lt.trans_le (Klw.le_of_lt w'_lt_mb)
  have lw_lt_y : l_w < y_hi := Klw.lt.trans_le mb_le
  have Rwlw : Reach w_lim l_w := reach_below l_w w_lt_lw.le Klw.lt
  have greatest : IsGreatest {v' | Reach w_lim v'} l_w := by
    refine ⟨Rwlw, fun v' Rv' => ?_⟩
    by_contra! lwv
    exact nRmb ((show Reach w_lim v' from Rv').lower wmb.le (le_of_not_gt (Klw.2 lwv)))
  have lw_t : l_w ≤ t := (lw_lt_y.le.trans yl).trans B.top.bound
  exact ⟨p, l_w, ploc, Np, w_lt_lw, lw_lt_y,
    ⟨Ppw, Nw, SR_w, Flat_w, w_lt_lw, greatest, lw_t⟩⟩

include hreg B U Xmax in
theorem no_age_to_child_bounded_terminal (L : LayerEnd c j) (ul : u_hi ≤ l)
    (NoTerm : ¬∃ v w_v l_v, v ≤ u_hi ∧ TerminalCofinalPin d j l t δ v w_v l_v)
    (Hbelow : ∀ z, j ≤ z → z ≤ u_hi → FixedBelow d z δ)
    {b' : Ω} (ploc : p = r ∨ (j ≤ p ∧ p < v))
    (jv : j ≤ v) (vu : v ≤ u_hi) (Ppv : ReachParent p v)
    (bv : b' < v) (H : Age p b' v) : False := by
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
  · have a'u : a' ≤ u_hi := a'v.le.trans vu
    have Ha' : FixedBelow d a' δ := Hbelow a' ja' a'u
    have nRa'v : ¬Reach a' v := Ppv.gap a' pa' a'v
    have vl : v ≤ l := vu.trans ul
    obtain ⟨_, l_a, _, _, a'_lt_la, la_lt_v, SGa⟩ :=
      sourceGeometry_of_unreached_bounded_terminal hreg B U Xmax L ul NoTerm Hbelow ja' a'u Na'
        Pa'.no_cofinal a'v vl nRa'v
    have Flat_a' : FlatRoof p a' :=
      flatRoof_of_le (Ha'.flat hreg U ((a'v.le.trans vl).trans B.top.bound) Na') dp
    have SGa' : SourceGeometry (o) d p a' t δ l_a :=
      ⟨Pa', Na', SGa.row, Flat_a', a'_lt_la, SGa.top, SGa.bound⟩
    have SBa' : SourceRowsBefore (o) d a' t δ :=
      sourceRowsBefore_of_fixedBelow_bounded_terminal hreg B U Xmax L ul NoTerm Hbelow ja' a'u
    exact skip_parent_child_no_age_le hreg U dp SGa' (SGa.bound.trans_lt U.base.bound) SBa'
      Lev la_lt_v R

include hreg B U Xmax in
theorem blockThrough_of_unreached_parent_child_bounded_terminal (L : LayerEnd c j) (ul : u_hi ≤ l)
    (NoTerm : ¬∃ v w_v l_v, v ≤ u_hi ∧ TerminalCofinalPin d j l t δ v w_v l_v)
    (Hbelow : ∀ z, j ≤ z → z ≤ u_hi → FixedBelow d z δ)
    {l_v : Ω} (jv : j ≤ v) (vu : v ≤ u_hi) (Nv : ¬Step v)
    (ploc : p = r ∨ (j ≤ p ∧ p < v)) (Rp : RowGuard d p t δ)
    (SG : SourceGeometry (o) d p v t δ l_v) :
    BlockThrough d p v l_v := by
  classical
  haveI : NoMaxOrder Ω := hreg.noMaxOrder
  have dp : d ≤ p := by
    rcases ploc with rfl | ⟨jp, _⟩
    · exact B.below.low.le
    · exact (B.below.low.trans (B.roof.above.trans (B.roof.roof_lt.trans (L.lt.trans_le jp)))).le
  have hk_choice : ∃ k_p, (p = k_p ∨ p ⋖ k_p) ∧ k_p < v ∧ ¬AnyMotion (o) d k_p := by
    by_cases Mp : AnyMotion (o) d p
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
      (no_age_to_child_bounded_terminal hreg B U Xmax L ul NoTerm Hbelow ploc jv vu SG.parent sv)
  have SBv : SourceRowsBefore (o) d v t δ :=
    sourceRowsBefore_of_fixedBelow_bounded_terminal hreg B U Xmax L ul NoTerm Hbelow jv vu
  have NoAge : ∀ z, l_v < z → ¬Age p v z := fun z lv_z Hage =>
    skip_parent_child_no_age_le hreg U dp SG (SG.bound.trans_lt U.base.bound) SBv Lev lv_z Hage
  have R_p_lv : Reach p l_v := reach_trans SG.parent.reach SG.top.1
  have D_p : RootGuard (o) d p k_p l_v :=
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
  let G_test : Finset Ω := {o, d, p, k_p, v, l_v} ∪ B_v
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
  have O : o ∈ G_test := by simp [G_test]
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


include hreg B U Xmax in
/-- A block at u can be propagated down the earlier ancestry whenever the start w₀
actually reaches u. No finite layer from w₀ to u is required. -/
theorem descent_blockThrough_across_reaching_ancestors (L : LayerEnd c j)
    (ul : u ≤ l)
    {w₀ : Ω} (jw₀ : j ≤ w₀) (w₀u : w₀ ≤ u) (Nw₀ : ¬Step w₀)
    (Rw₀u : Reach w₀ u)
    (NoTerm : ¬∃ v w_v l_v, v ≤ w₀ ∧ TerminalCofinalPin d j l t δ v w_v l_v)
    (Hbelow : ∀ z, j ≤ z → z ≤ w₀ → FixedBelow d z δ)
    (uy : u < y_hi) (yl : y_hi ≤ l) :
    ∀ v', j ≤ v' → v' ≤ w₀ → ¬Step v' → Reach v' w₀ → ¬Reach v' y_hi →
      ∀ z_blk l_tail, u ≤ z_blk → z_blk < y_hi → l_tail < y_hi →
        BlockThrough d v' z_blk l_tail →
        ∃ p_anc z_fin l_cut,
          (p_anc = r ∨ (j ≤ p_anc ∧ p_anc ≤ w₀)) ∧
          RowGuard d p_anc t δ ∧ Reach p_anc y_hi ∧
          u ≤ z_fin ∧ z_fin < y_hi ∧ l_cut < y_hi ∧
          BlockThrough d p_anc z_fin l_cut := by
  classical
  haveI : NoMaxOrder Ω := hreg.noMaxOrder
  intro v'
  induction v' using WellFoundedLT.induction with
  | ind v' ih =>
    intro jv' v'w₀ Nv' Rv'w₀ nRv' z_blk l_tail uz_blk zblk_y ltail_y T_tail
    have v'u : v' ≤ u := v'w₀.trans w₀u
    by_cases Cv' : ReachCofinal v' v'
    · have jv'_lt : j < v' := jv'.lt_of_ne fun e => layerEnd_not_cofinal L (e ▸ Cv')
      have dv' : d < v' :=
        B.below.low.trans (B.roof.above.trans (B.roof.roof_lt.trans (L.lt.trans jv'_lt)))
      have v't : v' ≤ t := (v'u.trans ul).trans B.top.bound
      obtain ⟨a_s, l_v', H_s, lv'_le_t⟩ := Cv'.shared U dv' v't
      have R_v'_lv' : Reach v' l_v' := H_s.closed hreg Cv'
      have lv'_top : IsGreatest {z | Reach v' z} l_v' :=
        ⟨R_v'_lv', fun _ R => H_s.top.2 (reach_trans H_s.to_limit R)⟩
      have lv'_lt_y : l_v' < y_hi := by
        by_contra! y_le_lv'
        exact nRv' (R_v'_lv'.lower (v'u.trans_lt uy).le y_le_lv')
      have u_le_lv' : u ≤ l_v' := lv'_top.2 (reach_trans Rv'w₀ Rw₀u)
      obtain ⟨b, m_lt_b, bv', Rbv'⟩ := Cv' (max a_s j) (max_lt H_s.below jv'_lt)
      have a_le_b : a_s ≤ b := ((le_max_left a_s j).trans_lt m_lt_b).le
      have jb : j < b := (le_max_right a_s j).trans_lt m_lt_b
      have Nb : ¬Step b := no_step_of_reach Rbv' bv'
      have Rb : RowGuard d b t δ :=
        rowGuard_of_fixedBelow_bounded_terminal hreg B U Xmax L (w₀u.trans ul) NoTerm Hbelow b jb.le
          (bv'.le.trans v'w₀) Nb
      have R'_b : IsGreatest {z | Reach b z} l_v' :=
        ⟨H_s.common b (H_s.above.trans_le a_le_b) bv' Rbv', fun _ Q => H_s.sub a_le_b bv'.le Q⟩
      have nRby : ¬Reach b y_hi := fun Rby => lv'_lt_y.not_ge (R'_b.2 Rby)
      have db : d < b :=
        B.below.low.trans (B.roof.above.trans (B.roof.roof_lt.trans (L.lt.trans jb)))
      have hk_b : ∃ k_b, (b = k_b ∨ b ⋖ k_b) ∧ k_b ≤ l_v' ∧ ¬AnyMotion (o) d k_b := by
        by_cases Mb : AnyMotion (o) d b
        · obtain ⟨k_b, Kb⟩ := exists_covBy_of_noMaxOrder b
          have kbv' : k_b ≤ v' := le_of_not_gt (Kb.2 bv')
          exact ⟨k_b, .inr Kb, kbv'.trans (v'u.trans u_le_lv'),
            QuietObstruction.safe_succ hreg U Mb Kb (kbv'.trans v't)⟩
        · exact ⟨b, .inl rfl, (bv'.le.trans (v'u.trans u_le_lv')), Mb⟩
      obtain ⟨k_b, Lkb, kb_le_lv', Nkb⟩ := hk_b
      have bk : b ≤ k_b := Lkb.elim le_of_eq CovBy.le
      have D_b : RootGuard (o) d b k_b l_v' :=
        Rb.restrict db.le R'_b.1 (lv'_le_t.trans_lt U.base.bound) lv'_le_t Lkb Nkb
      have T_b_lv' : BlockThrough d b l_v' l_v' :=
        (D_b.last_test hreg U lv'_le_t kb_le_lv' R'_b).block (db.le.trans bk)
      exact ih b bv' jb.le (bv'.le.trans v'w₀) Nb (reach_trans Rbv' Rv'w₀) nRby
        l_v' l_v' u_le_lv' lv'_lt_y lv'_lt_y T_b_lv'
    · obtain ⟨p, l_1, ploc, Np, _, l1_lt_y, SG⟩ :=
        sourceGeometry_of_unreached_bounded_terminal hreg B U Xmax L (w₀u.trans ul) NoTerm Hbelow jv' v'w₀ Nv' Cv'
          (v'u.trans_lt uy) yl nRv'
      have Rp : RowGuard d p t δ := by
        rcases ploc with rfl | ⟨jp, pv'⟩
        · exact B.guard hreg
        · exact rowGuard_of_fixedBelow_bounded_terminal hreg B U Xmax L (w₀u.trans ul) NoTerm Hbelow p jp
            (pv'.le.trans v'w₀) Np
      have T_pv' : BlockThrough d p v' l_1 :=
        blockThrough_of_unreached_parent_child_bounded_terminal hreg B U Xmax L (w₀u.trans ul) NoTerm Hbelow
          jv' v'w₀ Nv' ploc Rp SG
      have T_new : BlockThrough d p z_blk (max l_tail l_1) :=
        (T_tail.enlarge (le_max_left l_tail l_1)).compose (T_pv'.enlarge (le_max_right l_tail l_1))
      by_cases Rpy : Reach p y_hi
      · have ploc_w₀ : p = r ∨ (j ≤ p ∧ p ≤ w₀) :=
          ploc.imp_right fun ⟨jp, pv'⟩ => ⟨jp, pv'.le.trans v'w₀⟩
        exact ⟨p, z_blk, max l_tail l_1, ploc_w₀, Rp, Rpy, uz_blk, zblk_y,
          max_lt ltail_y l1_lt_y, T_new⟩
      · rcases ploc with hp_eq | ⟨jp, pv'⟩
        · rw [hp_eq] at Rpy
          have ry : r < y_hi :=
            (B.roof.above.trans (B.roof.roof_lt.trans (L.lt.trans_le jv'))).trans (v'u.trans_lt uy)
          exact (Rpy ((show Reach r l from B.top.top.1).lower ry.le yl)).elim
        · exact ih p pv' jp (pv'.le.trans v'w₀) Np (reach_trans SG.parent.reach Rv'w₀) Rpy
            z_blk (max l_tail l_1) uz_blk zblk_y (max_lt ltail_y l1_lt_y) T_new

#print axioms rowGuard_of_fixedBelow_bounded_terminal
#print axioms sourceRowsBefore_of_fixedBelow_bounded_terminal
#print axioms sourceGeometry_of_unreached_bounded_terminal
#print axioms no_age_to_child_bounded_terminal
#print axioms blockThrough_of_unreached_parent_child_bounded_terminal
#print axioms descent_blockThrough_across_reaching_ancestors
end LogicUnity.CrossRepo.JointPinsClosureTerminalPin




namespace LogicUnity.CrossRepo.DotEClosureTerminalGuard
open LogicUnity.CrossRepo.GeminiEClosureHorizon
open LogicUnity.CrossRepo.JointPinsClosureLimitHorizon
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
open LogicUnity.CrossRepo.JointPinsClosureNoJumpBranch
open LogicUnity.CrossRepo.JointPinsSlideDemandAndPrefixBridge (exists_covBy_of_noMaxOrder)
open LogicUnity.CrossRepo.SubtleOmega
universe u
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω]
variable {a b c d p q r t w k l v j δ wv lv : Ω}
variable (hreg : OmegaRegular Ω)
variable (B : FarRoof (botElem hreg) d r a w k c l t δ)
  (U : QuietObstruction q d t δ) (L : LayerEnd c j)
  (T : TerminalCofinalPin d j l t δ v wv lv)
include hreg B U L T
variable {n i : ℕ} {x y : ℕ→Ω}

/-- A rising base would transport an old strict pin below l_v, which
the cofinal seal already excludes. The argument applies to all moving
inputs in [v,l_v], not just the boundary labels. -/
theorem terminal_fixThrough_inside (e : E n x y) (V : y n<δ)
    (s : i<n) (Md : Marked (Response n x y E E) (y n) d d)
    (vx : v≤x i) (xl : x i≤lv) (m : x i<y i) :
    y i≤l ∧ FixThrough d n x y := by
  classical
  have rc : r<c := B.roof.above.trans B.roof.roof_lt
  have cx : c<x i := L.lt.trans (T.above_j.trans_le vx)
  have rx : r<x i := rc.trans cx
  have dx : d<x i := B.below.low.trans rx
  have xn : x i<y n := m.trans (e.shape.right _ _ s le_rfl)
  have xl' : x i≤l := xl.trans T.le_l
  have Yt : y i≤t := U.base.proper _ _ _ e V _ s (U.limit.1.le.trans dx.le)
    (xl'.trans B.top.bound)
  have Z : FixThrough d n x y := by
    by_contra N
    obtain ⟨p_base, pc, Q_base⟩ := B.roof.base_pin hreg U
    obtain ⟨b_pin, br, a₁, p₁, w₁, k₁, da₁, _, _, a₁w₁, w₁k₁, k₁b, H_pin, _⟩ := B.pin
    have da : d < a := B.below.low.trans B.roof.above
    have w₁b : w₁ < b_pin := w₁k₁.trans k₁b
    have a₁b : a₁ < b_pin := a₁w₁.trans w₁b
    let F : Finset Ω := {d, a, p_base, a₁, w₁, b_pin, y i}
    obtain ⟨f, _, PC, df, _, R_fd_x, fyi⟩ :=
      rising_replies hreg U e V s (dx.trans m) Yt Md N F (by
        intro z hz
        simp only [F, Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl | rfl | rfl | rfl | rfl | rfl
        exacts [dx.trans xn, (B.roof.roof_lt.trans cx).trans xn, (pc.trans_lt cx).trans xn,
          ((a₁b.trans br).trans rx).trans xn, ((w₁b.trans br).trans rx).trans xn,
          (br.trans rx).trans xn, e.shape.right _ _ s le_rfl])
    have dF : d ∈ F := by simp [F]
    have aF : a ∈ F := by simp [F]
    have pF : p_base ∈ F := by simp [F]
    have a₁F : a₁ ∈ F := by simp [F]
    have w₁F : w₁ ∈ F := by simp [F]
    have bF : b_pin ∈ F := by simp [F]
    have yiF : y i ∈ F := by simp [F]
    have C_fd : ReachCofinal (f d) (f d) :=
      (Q_base.map PC dF aF pF).cofinal (PC.mono _ dF _ aF da)
    have r_lt_fd : r < f d :=
      (B.below.source_above rx.le df R_fd_x).lt_of_ne fun e' => B.below.no_cofinal (e'.symm ▸ C_fd)
    have c_lt_fd : c < f d := by
      by_contra! fdc
      have S := B.roof.local_seal hreg U B.below.low
      exact cx.not_ge (S.test.isolates S.low S.reach r_lt_fd fdc R_fd_x)
    have j_le_fd : j ≤ f d := by
      by_contra! fdj
      have Ffd : FiniteLayer c (f d) := (L.all _ fdj).resolve_left c_lt_fd.not_gt
      exact not_step_of_reachCofinal C_fd (step_of_finiteLayer_lt Ffd c_lt_fd)
    have fb_lt_x : f b_pin < x i :=
      (PC.mono _ bF _ yiF ((br.trans rx).trans m)).trans_eq fyi
    have fa₁ : f d < f a₁ := PC.mono _ dF _ a₁F da₁
    have fa₁_fw₁ : f a₁ < f w₁ := PC.mono _ a₁F _ w₁F a₁w₁
    have H' : DirectPin (f a₁) (f w₁) (f b_pin) := H_pin.map PC a₁F w₁F bF
    exact terminal_no_subterminal_pin hreg B U L T (j_le_fd.trans_lt fa₁) fa₁_fw₁
      (fb_lt_x.trans_le xl) H'
  exact ⟨(B.level hreg U).blocks (age_motion (Z.relative_motion e s dx m)) xl',Z⟩

/-- Earlier cofinal guard roots can protect the terminal roof itself. -/
theorem terminal_prior_block :
    ∃ b,j<b ∧ b<v ∧ RowGuard d b t δ ∧
      IsGreatest {z | Reach b z} lv ∧ BlockThrough d b lv lv := by
  classical
  haveI : NoMaxOrder Ω := hreg.noMaxOrder
  have D := T.guard_tail
  obtain ⟨a_s,l',H_s,B_le⟩ := D.cofinal.shared U D.low D.bound
  have eq : l'=lv :=
    (H_s.top.2 (reach_trans H_s.to_limit T.greatest.1)).antisymm
      (T.greatest.2 (H_s.closed hreg D.cofinal)) |>.symm
  subst l'
  obtain ⟨b,G_lt,bv,R_bv,Y⟩ := D.tail _ (max_lt H_s.below T.above_j)
  have ab : a_s≤b := (le_max_left _ _).trans G_lt.le
  have jb : j<b := (le_max_right _ _).trans_lt G_lt
  have db : d<b := B.below.low.trans
    (B.roof.above.trans (B.roof.roof_lt.trans (L.lt.trans jb)))
  have R'_b : IsGreatest {z | Reach b z} lv :=
    ⟨H_s.common _ (H_s.above.trans_le ab) bv R_bv, fun _ Q => H_s.sub ab bv.le Q⟩
  have hk : ∃ k_cut,(b=k_cut ∨ b⋖k_cut) ∧ k_cut≤v ∧ ¬AnyMotion (botElem hreg) d k_cut := by
    by_cases Mb : AnyMotion (botElem hreg) d b
    · obtain ⟨k_cut,K⟩:=exists_covBy_of_noMaxOrder b
      have W : k_cut≤v := le_of_not_gt (K.2 bv)
      exact ⟨k_cut,.inr K,W,QuietObstruction.safe_succ hreg U Mb K (W.trans D.bound)⟩
    exact ⟨b,.inl rfl,bv.le,Mb⟩
  obtain ⟨k_cut,Lcut,W_le,Ncut⟩:=hk
  have bk : b≤k_cut := Lcut.elim le_of_eq CovBy.le
  have D_b : RootGuard (botElem hreg) d b k_cut lv :=
    Y.restrict db.le R'_b.1 (B_le.trans_lt U.base.bound) B_le Lcut Ncut
  exact ⟨b,jb,bv,Y,R'_b,(D_b.last_test hreg U B_le
    (W_le.trans ((T.lt_w.trans T.step.lt).le)) R'_b).block (db.le.trans bk)⟩

/-- A high marked row cannot escape the terminal horizon through any
input in [v,l_v]. The ancestry walk stays entirely in the already
pin-free, fixed band, and needs no global NoTerm assumption. -/
theorem terminal_no_crossing (Xmax : MaxCofinalCover (botElem hreg) d r t δ)
    (e : E n x y) (V : y n<δ) (s : i<n)
    (Md : Marked (Response n x y E E) (y n) d d)
    (vx : v≤x i) (xl : x i≤lv) (ly : lv<y i) : False := by
  classical
  obtain ⟨yl,Z⟩ := terminal_fixThrough_inside hreg B U L T e V s Md vx xl (xl.trans_lt ly)
  obtain ⟨b,jb,bv,Rb,Top,Blk⟩ := terminal_prior_block hreg B U L T
  have blv : b≤lv := bv.le.trans (T.lt_w.trans T.step.lt).le
  have Nb : ¬Step b := no_step_of_reach Top.1 (bv.trans (T.lt_w.trans T.step.lt))
  have nR : ¬Reach b (y i) := fun R=>ly.not_ge (Top.2 R)
  have NoTerm : ¬∃ z w' l',z≤b ∧ TerminalCofinalPin d j l t δ z w' l' := by
    rintro ⟨z,w',l',zb,T'⟩
    exact before_terminal_no_pin hreg B U L T T'.above_j.le
      (zb.trans_lt bv) T'.lt_w T'.pin
  have Hbelow : ∀ z,j≤z→z≤b→FixedBelow d z δ :=
    fun z jz zb=>T.fixed_below z jz (zb.trans bv.le)
  obtain ⟨p_anc,z_fin,l_cut,ploc,Rp,Rpy,uz_fin,zfin_y,lcut_y,T_blk⟩ :=
    descent_blockThrough_across_reaching_ancestors hreg B U Xmax L T.le_l
      jb.le blv Nb Top.1 NoTerm Hbelow ly yl
      b jb.le le_rfl Nb (reach_refl b) nR lv lv le_rfl ly ly Blk
  have p_le_b : p_anc≤b := by
    rcases ploc with rfl|⟨_,pb⟩
    · exact (B.roof.above.trans (B.roof.roof_lt.trans (L.lt.trans jb)) ).le
    · exact pb
  have Mp : Marked (Response n x y E E) (y n) p_anc p_anc :=
    (Rp e V s (p_le_b.trans (blv.trans ly.le)) (yl.trans B.top.bound) Rpy Md).1
  obtain ⟨A,LA,WA⟩ := T_blk
  obtain ⟨P,LP,WP⟩ := Mp
  have dlv : d<lv := T.guard_tail.low.trans (T.lt_w.trans T.step.lt)
  have yyn := e.shape.right _ _ s le_rfl
  let G : Finset Ω := {d,p_anc,z_fin,y i} ∪ (A∪P)
  obtain ⟨f,Resp,X⟩ := Z G (by
    intro z hz
    simp only [G,Finset.mem_union,Finset.mem_insert,Finset.mem_singleton] at hz
    rcases hz with (rfl|rfl|rfl|rfl)|hz|hz
    exacts [dlv.trans (ly.trans yyn), (p_le_b.trans blv).trans_lt (ly.trans yyn), zfin_y.trans yyn,yyn,
      (LA z hz).trans_lt (lcut_y.trans yyn),LP z hz])
  have fd : f d=d := X d (by simp [G]) le_rfl
  have PC : PosCopy (x n) d G f := ⟨Resp.mono,fun _ hz g=>X _ hz g.le,Resp.bound,Resp.keep⟩
  have fp : p_anc≤f p_anc := WP _ _ Resp (fun _ hz=>by simp [G,hz])
  have fz : z_fin≤f z_fin := WA G (fun _ hz=>by simp [G,hz]) _ _ PC fd fp
  have yG : y i∈G := by simp [G]
  exact (xl.trans (uz_fin.trans fz)).not_gt ((Resp.mono _ (by simp [G]) _ yG zfin_y).trans_eq
    (Resp.pin _ s.le yG))

#print axioms terminal_fixThrough_inside
#print axioms terminal_prior_block
#print axioms terminal_no_crossing
end LogicUnity.CrossRepo.DotEClosureTerminalGuard

