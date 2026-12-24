import LogicUnity.CrossRepo.DotEClosureTerminalLocalGeometry
import LogicUnity.CrossRepo.DotEClosureTerminalCrossing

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

variable {wv lv : Ω}
variable (L : LayerEnd c j) (T : TerminalCofinalPin d j l t δ v wv lv)
open LogicUnity.CrossRepo.DotEClosureTerminalGuard

include hreg B U Xmax L T in
theorem terminal_parent_inside {z : Ω} (vz : v<z) (zw : z<wv)
    (Cz : ¬ReachCofinal z z) :
    ∃ p, v≤p ∧ ¬Step p ∧ ReachParent p z := by
  have zl : z≤l := zw.le.trans (T.step.le.trans T.le_l)
  obtain ⟨p,_,Np,P⟩ := reachParent_in_band hreg B U Xmax L
    (T.above_j.trans vz).le zl Cz
  have Rvz : Reach v z := (show Reach v lv from T.greatest.1).lower vz.le (zw.le.trans T.step.le)
  exact ⟨p,le_of_not_gt fun pv=>P.gap v pv vz Rvz,Np,P⟩

include hreg B U Xmax L T in
theorem terminal_sourceRowsBefore {u z : Ω} (uw : u<wv) (vz : v<z) (zu : z≤u)
    (Hbelow : ∀ a,v<a→a≤u→InteriorFixedBelow d a wv δ) :
    SourceRowsBefore (o) d z t lv := by
  intro s sz Ms Rsz
  have zl : z≤l := (zu.trans_lt uw).le.trans (T.step.le.trans T.le_l)
  have rz : r≤z := (B.roof.above.trans (B.roof.roof_lt.trans (L.lt.trans
    (T.above_j.trans vz)))).le
  have rs : r≤s := B.below.source_above rz Ms.choose_spec.1 Rsz
  have lvδ : lv<δ := (T.le_l.trans B.top.bound).trans_lt U.base.bound
  rcases rs.eq_or_lt with rfl|rs
  · intro n x y i e V
    exact B.top.row e (V.trans lvδ)
  rcases le_or_gt s c with sc|cs
  · have S := B.roof.local_seal hreg U B.below.low
    exact ((L.lt.trans (T.above_j.trans vz)).not_ge
      (S.test.isolates S.low S.reach rs sc Rsz)).elim
  rcases lt_or_ge s j with sj|js
  · have Fs : FiniteLayer c s := (L.all _ sj).resolve_left cs.not_gt
    exact (no_step_of_reach Rsz sz (step_of_finiteLayer_lt Fs cs)).elim
  have Ns : ¬Step s := no_step_of_reach Rsz sz
  have sl := sz.le.trans zl
  rcases lt_trichotomy s v with sv|sv|vs
  · have NT : ¬∃ a w' l',a≤s ∧ TerminalCofinalPin d j l t δ a w' l' := by
      rintro ⟨a,w',l',as,T'⟩
      exact before_terminal_no_pin hreg B U L T T'.above_j.le (as.trans_lt sv) T'.lt_w T'.pin
    have G := rowGuard_of_fixedBelow_bounded_terminal hreg B U Xmax L sl NT
      (fun a ja as=>T.fixed_below _ ja (as.trans sv.le)) s js le_rfl Ns
    have G' : RowGuard d s t lv := fun _ _ _ _ e V=>G e (V.trans lvδ)
    exact sourceRow_of_rowGuard hreg G'
      (no_incomingPin_of_fixedBelow_at hreg B U L js sl (T.fixed_below _ js sv.le))
  · subst s
    have G' : RowGuard d v t lv := fun _ _ _ _ e V=>T.row_ne e (V.trans lvδ) V.ne
    exact sourceRow_of_rowGuard hreg G' T.no_incoming
  · have G := terminal_interior_guards hreg B U L T Xmax uw Hbelow s vs (sz.le.trans zu) Ns
    have G' : RowGuard d s t lv := fun _ _ _ _ e V=>G e (V.trans lvδ)
    exact sourceRow_of_rowGuard hreg G'
      (terminal_no_incoming_interior hreg B U L T vs ((sz.trans_le zu).trans uw))

include hreg B U Xmax L T in
theorem terminal_sourceGeometry {u z p : Ω} (uw : u<wv) (vz : v<z) (zu : z≤u)
    (Hbelow : ∀ a,v<a→a≤u→InteriorFixedBelow d a wv δ)
    (P : ReachParent p z) (vp : v≤p) (Nz : ¬Step z) :
    ∃ m,m<wv ∧ SourceGeometry (o) d p z t lv m := by
  haveI : NoMaxOrder Ω := hreg.noMaxOrder
  have zw := zu.trans_lt uw
  have dp : d≤p := T.guard_tail.low.le.trans vp
  have dz : d<z := T.guard_tail.low.trans vz
  have zt : z≤t := zw.le.trans (T.step.le.trans (T.le_l.trans B.top.bound))
  have F : FlatRoof d z := terminal_interior_flat hreg B U L T vz zw (Hbelow z vz zu) Nz
  have Rg := terminal_interior_guards hreg B U L T Xmax uw Hbelow z vz zu Nz
  have lvδ : lv<δ := (T.le_l.trans B.top.bound).trans_lt U.base.bound
  have Rg' : RowGuard d z t lv := fun _ _ _ _ e V=>Rg e (V.trans lvδ)
  have SR := sourceRow_of_rowGuard hreg Rg' (terminal_no_incoming_interior hreg B U L T vz zw)
  obtain ⟨m,Hm⟩ := bounded_reach_top (j:=z) (l:=wv)
    (fun _ R=>(T.closed_mid vz zw R).le)
  have mw : m<wv := T.closed_mid vz zw Hm.1
  obtain ⟨z',K⟩:=exists_covBy_of_noMaxOrder z
  have Rzz' : Reach z z' := (next_iff K).mpr
    (F.recurrent_of_limit dz ((U.limit.reach hreg U.lt.le).2.lower dz.le zt) Nz)
  exact ⟨m,mw,⟨P,Nz,SR,flatRoof_of_le F dp,K.lt.trans_le (Hm.2 Rzz'),
    Hm,mw.le.trans (T.step.le.trans (T.le_l.trans B.top.bound))⟩⟩

include hreg B U Xmax L T in
theorem terminal_no_age_to_child {u z p b' : Ω} (uw : u<wv) (vz : v<z) (zu : z≤u)
    (Hbelow : ∀ a,v<a→a≤u→InteriorFixedBelow d a wv δ)
    (vp : v≤p) (P : ReachParent p z) (bz : b'<z) (H : Age p b' z) : False := by
  have dp : d≤p := T.guard_tail.low.le.trans vp
  obtain ⟨a',pa',a'b,R,Lev⟩:=first_age hreg H
  have a'z := a'b.trans_lt bz
  have va' := vp.trans_lt pa'
  have Na' : ¬Step a' := by
    rintro ⟨z',K⟩
    have P' : PrefixLevel p z' := by
      rcases (K.le_of_lt pa').eq_or_lt with e|h
      · exact e ▸ PrefixLevel.base _
      obtain ⟨s',zs,sa,Ps⟩:=Lev _ h K.lt
      exact (le_antisymm (K.le_of_lt sa) zs) ▸ Ps
    exact a'z.not_ge ((P'.next K).blocks R le_rfl)
  have Pa' : ReachParent p a' := by
    refine ⟨pa',P.reach.lower pa'.le a'z.le,?_⟩
    intro c' pc' ca' T'
    obtain ⟨s',cs,sa,Ps⟩:=Lev _ pc' ca'
    have Rd : Age p c' z := E.comp (E.param T' pc') R
    exact (sa.trans a'z).not_ge (Ps.blocks Rd cs)
  obtain ⟨m,mw,SG⟩:=terminal_sourceGeometry hreg B U Xmax L T uw va' (a'z.le.trans zu) Hbelow Pa' vp Na'
  have mz : m<z := lt_of_not_ge fun zm=>P.gap a' pa' a'z ((show Reach a' m from SG.top.1).lower a'z.le zm)
  have SB : SourceRowsBefore (o) d a' t lv :=
    terminal_sourceRowsBefore hreg B U Xmax L T uw va' (a'z.le.trans zu) Hbelow
  exact skip_parent_child_no_age_le hreg U dp SG (mw.trans T.step.lt) SB Lev mz R


include hreg B U Xmax L T in
theorem terminal_interior_child_block {u z_child p l_v : Ω}
    (uw : u<wv) (vz : v<z_child) (zu : z_child≤u)
    (Hbelow : ∀ a,v<a→a≤u→InteriorFixedBelow d a wv δ)
    (vp : v≤p) (Nv : ¬Step z_child) (mw : l_v<wv)
    (Rp : RowGuard d p l_v lv)
    (SG : SourceGeometry (o) d p z_child t lv l_v) :
    BlockThrough d p z_child l_v := by
  classical
  haveI : NoMaxOrder Ω := hreg.noMaxOrder
  have dp : d≤p := T.guard_tail.low.le.trans vp
  have hk_choice : ∃ k_p, (p = k_p ∨ p ⋖ k_p) ∧ k_p < z_child ∧ ¬AnyMotion (o) d k_p := by
    by_cases Mp : AnyMotion (o) d p
    · obtain ⟨k_p, Kp⟩ := exists_covBy_of_noMaxOrder p
      have kp_lt_v : k_p < z_child :=
        (le_of_not_gt (Kp.2 SG.parent.lt)).lt_of_ne fun e => Nv ⟨p, e ▸ Kp⟩
      have kp_le_t : k_p ≤ t := (kp_lt_v.trans SG.longer).le.trans SG.bound
      exact ⟨k_p, .inr Kp, kp_lt_v, QuietObstruction.safe_succ hreg U Mp Kp kp_le_t⟩
    · exact ⟨p, .inl rfl, SG.parent.lt, Mp⟩
  obtain ⟨k_p, Lkp, kp_lt_v, Nkp⟩ := hk_choice
  have pk : p ≤ k_p := Lkp.elim le_of_eq CovBy.le
  have dkp : d ≤ k_p := dp.trans pk
  have Lev : ∀ s', p < s' → s' < z_child → ∃ z, s' ≤ z ∧ z < z_child ∧ PrefixLevel p z :=
    fun s' ps sv => missing_age hreg ps sv.le
      (terminal_no_age_to_child hreg B U Xmax L T uw vz zu Hbelow vp SG.parent sv)
  have SBv : SourceRowsBefore (o) d z_child t lv :=
    terminal_sourceRowsBefore hreg B U Xmax L T uw vz zu Hbelow
  have NoAge : ∀ z, l_v < z → ¬Age p z_child z := fun z lv_z Hage =>
    skip_parent_child_no_age_le hreg U dp SG (mw.trans T.step.lt) SBv Lev lv_z Hage
  have R_p_lv : Reach p l_v := reach_trans SG.parent.reach SG.top.1
  have D_p : RootGuard (o) d p k_p l_v :=
    Rp.restrict dp R_p_lv (mw.trans T.step.lt) le_rfl Lkp Nkp
  obtain ⟨b_v, Kbv⟩ := exists_covBy_of_noMaxOrder l_v
  have hNo : ¬Age p z_child b_v := NoAge b_v Kbv.lt
  have hShape : Shape 1 (cons p (fun _ => z_child)) (cons p (fun _ => b_v)) := by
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
      ¬∃ g, Response 1 (cons p (fun _ => z_child)) (cons p (fun _ => b_v)) E E B_v g := by
    by_contra h
    push Not at h
    exact hNo (unfold_E.mpr ⟨hShape, h⟩)
  obtain ⟨B_v, hBlow, hNoResp⟩ := hTest
  have hBle : ∀ w' ∈ B_v, w' ≤ l_v := fun w' hw => Kbv.le_of_lt (hBlow w' hw)
  let G_test : Finset Ω := {o, d, p, k_p, z_child, l_v} ∪ B_v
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
  have vG : z_child ∈ G_test := by simp [G_test]
  have lG : l_v ∈ G_test := by simp [G_test]
  have IB : B_v ⊆ G_test := Finset.subset_union_right
  have M_raise : k_p ≤ f k_p := D_p.raise Q.mono pG kG fp
  have fkp_lt_fv : f k_p < f z_child := Q.mono k_p kG z_child vG kp_lt_v
  have p_lt_fv : p < f z_child := pk.trans_lt (M_raise.trans_lt fkp_lt_fv)
  have R_fv_flv : Reach (f z_child) (f l_v) := Q.keep 0 _ _ SG.top.1 (fun _ _ => ⟨vG, lG⟩)
  have flv : f l_v < z_child := by
    by_contra! v_le_flv
    exact SG.parent.gap (f z_child) p_lt_fv fv (R_fv_flv.lower fv.le v_le_flv)
  have N_lt_v : ∀ z ∈ G_test, f z < z_child := fun z hz =>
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
    fun m' u' z_child' hE inB => W.keep m' u' z_child' hE fun j₁ hj₁ => ⟨IB (inB j₁ hj₁).1, IB (inB j₁ hj₁).2⟩⟩
  · intro i₁ hi hyB
    interval_cases i₁
    · exact show restoreThrough k_p f p = p from if_pos pk
    · exact (lt_irrefl b_v (hBlow b_v hyB)).elim
  · intro x₁ hx₁
    change restoreThrough k_p f x₁ < z_child
    rcases le_or_gt x₁ k_p with g | g
    · exact (show restoreThrough k_p f x₁ = x₁ from if_pos g).trans_lt (g.trans_lt kp_lt_v)
    · exact (show restoreThrough k_p f x₁ = f x₁ from if_neg g.not_ge).trans_lt (N_lt_v x₁ (IB hx₁))


include hreg B U Xmax L T in
theorem terminal_interior_descent {u w₀ y_hi : Ω}
    (uw : u<wv) (Hbelow : ∀ a,v<a→a≤u→InteriorFixedBelow d a wv δ)
    (vw₀ : v<w₀) (w₀u : w₀≤u) (Nw₀ : ¬Step w₀) (Fw₀u : FiniteLayer w₀ u)
    (uy : u<y_hi) (yw : y_hi<wv) :
    ∀ z',v<z'→z'≤w₀→¬Step z'→Reach z' w₀→¬Reach z' y_hi→
      ∀ z_blk l_tail,u≤z_blk→z_blk<y_hi→l_tail<y_hi→BlockThrough d z' z_blk l_tail→
      ∃ p_anc z_fin l_cut,v≤p_anc ∧ p_anc≤w₀ ∧ ¬Step p_anc ∧ Reach p_anc y_hi ∧
        u≤z_fin ∧ z_fin<y_hi ∧ l_cut<y_hi ∧ BlockThrough d p_anc z_fin l_cut := by
  classical
  haveI : NoMaxOrder Ω := hreg.noMaxOrder
  have lvδ : lv<δ := (T.le_l.trans B.top.bound).trans_lt U.base.bound
  have uwt : u≤t := uw.le.trans (T.step.le.trans (T.le_l.trans B.top.bound))
  intro z'
  induction z' using WellFoundedLT.induction with
  | ind z' ih =>
    intro vz' z'w₀ Nz' Rz'w₀ nRz' z_blk l_tail uz_blk zblk_y ltail_y T_tail
    have z'u : z'≤u := z'w₀.trans w₀u
    by_cases Cz' : ReachCofinal z' z'
    · have dz' : d<z' := T.guard_tail.low.trans vz'
      have z't : z'≤t := z'u.trans uwt
      obtain ⟨a_s,m_z,H_s,mt⟩:=Cz'.shared U dz' z't
      have R_z_m := H_s.closed hreg Cz'
      have top_z : IsGreatest {b | Reach z' b} m_z :=
        ⟨R_z_m, fun _ R=>H_s.top.2 (reach_trans H_s.to_limit R)⟩
      have my : m_z<y_hi := by
        by_contra! ym
        exact nRz' (R_z_m.lower (z'u.trans_lt uy).le ym)
      obtain ⟨w₀',Kw₀'⟩:=exists_covBy_of_noMaxOrder w₀
      have Fw₀ : FlatRoof d w₀ := terminal_interior_flat hreg B U L T vw₀
        (w₀u.trans_lt uw) (Hbelow w₀ vw₀ w₀u) Nw₀
      have dw₀ := T.guard_tail.low.trans vw₀
      have Rw₀w₀' : Reach w₀ w₀' := (next_iff Kw₀').mpr
        (Fw₀.recurrent_of_limit dw₀ ((U.limit.reach hreg U.lt.le).2.lower dw₀.le
          (w₀u.trans uwt)) Nw₀)
      have w₀m : w₀<m_z := Kw₀'.lt.trans_le (top_z.2 (reach_trans Rz'w₀ Rw₀w₀'))
      obtain ⟨b,g,bz',Rbz'⟩:=Cz' (max a_s v) (max_lt H_s.below vz')
      have ab := ((le_max_left a_s v).trans_lt g).le
      have vb := (le_max_right a_s v).trans_lt g
      have Nb := no_step_of_reach Rbz' bz'
      have Rb := terminal_interior_guards hreg B U L T Xmax uw Hbelow b vb (bz'.le.trans z'u) Nb
      have top_b : IsGreatest {c | Reach b c} m_z :=
        ⟨H_s.common b (H_s.above.trans_le ab) bz' Rbz',fun _ R=>H_s.sub ab bz'.le R⟩
      have nRby : ¬Reach b y_hi := fun R=>my.not_ge (top_b.2 R)
      have db := T.guard_tail.low.trans vb
      have hk : ∃ k_b,(b=k_b ∨ b⋖k_b) ∧ k_b≤m_z ∧ ¬AnyMotion (o) d k_b := by
        by_cases Mb : AnyMotion (o) d b
        · obtain ⟨k_b,Kb⟩:=exists_covBy_of_noMaxOrder b
          have kbz' := le_of_not_gt (Kb.2 bz')
          exact ⟨k_b,.inr Kb,kbz'.trans (z'w₀.trans w₀m.le),
            QuietObstruction.safe_succ hreg U Mb Kb (kbz'.trans z't)⟩
        exact ⟨b,.inl rfl,bz'.le.trans (z'w₀.trans w₀m.le),Mb⟩
      obtain ⟨k_b,Lkb,kbm,Nkb⟩:=hk
      have bk : b≤k_b := Lkb.elim le_of_eq CovBy.le
      have D_b : RootGuard (o) d b k_b m_z :=
        Rb.restrict db.le top_b.1 (mt.trans_lt U.base.bound) mt Lkb Nkb
      have Tb := (D_b.last_test hreg U mt kbm top_b).block (db.le.trans bk)
      rcases le_or_gt u m_z with um|mu
      · exact ih b bz' vb (bz'.le.trans z'w₀) Nb (reach_trans Rbz' Rz'w₀) nRby
          m_z m_z um my my Tb
      · have Fmu := finiteLayer_from_mid Fw₀u w₀m.le mu.le
        have Tb' : BlockThrough d b u u := (Tb.enlarge Fmu.le).finite Fmu le_rfl
        exact ih b bz' vb (bz'.le.trans z'w₀) Nb (reach_trans Rbz' Rz'w₀) nRby
          u u le_rfl uy uy Tb'
    · obtain ⟨p,vp,Np,P⟩ := terminal_parent_inside hreg B U Xmax L T vz'
        (z'u.trans_lt uw) Cz'
      obtain ⟨m,mw,SG⟩:=terminal_sourceGeometry hreg B U Xmax L T uw vz' z'u Hbelow P vp Nz'
      have my : m<y_hi := lt_of_not_ge fun ym=>nRz' ((show Reach z' m from SG.top.1).lower (z'u.trans_lt uy).le ym)
      have Rp : RowGuard d p m lv := by
        intro n x y i e V s g q R M
        rcases vp.eq_or_lt with rfl|vp
        · exact terminal_row_interior hreg B U L T e (V.trans lvδ) s g (q.trans_lt mw) M
        exact (terminal_interior_guards hreg B U L T Xmax uw Hbelow p vp (P.lt.le.trans z'u) Np)
          e (V.trans lvδ) s g (q.trans SG.bound) R M
      have T_p := terminal_interior_child_block hreg B U Xmax L T uw vz' z'u Hbelow vp Nz' mw Rp SG
      have T_new : BlockThrough d p z_blk (max l_tail m) :=
        (T_tail.enlarge (le_max_left l_tail m)).compose (T_p.enlarge (le_max_right l_tail m))
      by_cases Rpy : Reach p y_hi
      · exact ⟨p,z_blk,max l_tail m,vp,P.lt.le.trans z'w₀,Np,Rpy,
          uz_blk,zblk_y,max_lt ltail_y my,T_new⟩
      · rcases vp.eq_or_lt with rfl|vp
        · exact (Rpy ((show Reach v lv from T.greatest.1).lower
            (vz'.trans (z'u.trans_lt uy)).le (yw.le.trans T.step.le))).elim
        exact ih p P.lt vp (P.lt.le.trans z'w₀) Np (reach_trans P.reach Rz'w₀) Rpy
          z_blk (max l_tail m) uz_blk zblk_y (max_lt ltail_y my) T_new


include hreg B U Xmax L T in
/-- Interior movement is impossible: at its least source all earlier
interior roots have their full guards, and the block descent reaches
the nearest reaching ancestor without crossing the exceptional roof. -/
theorem terminal_no_interior_move {n i : ℕ} {x y : ℕ→Ω}
    (e : E n x y) (V : y n<δ) (s : i<n)
    (Md : Marked (Response n x y E E) (y n) d d)
    (vx : v≤x i) (yw : y i<wv) : x i=y i := by
  classical
  haveI : NoMaxOrder Ω := hreg.noMaxOrder
  by_contra ne
  have m := (e.shape.le i s.le).lt_of_ne ne
  have vx' : v<x i := vx.lt_of_ne fun eq=>ne
    ((terminal_row_interior hreg B U L T e V s (vx.trans m.le) yw Md).2 i s.le eq.ge)
  let Bad : Set Ω := {u | v<u ∧ ∃ (n i : ℕ) (x y : ℕ→Ω), E n x y ∧ y n<δ ∧ i<n ∧
    Marked (Response n x y E E) (y n) d d ∧ x i=u ∧ u<y i ∧ y i<wv}
  obtain ⟨u,⟨vu,n',i',x',y',e',V',s',Md',xi',uy,yw'⟩,min⟩ :=
    (@wellFounded_lt Ω _ _).has_min Bad ⟨x i,vx',n,i,x,y,e,V,s,Md,rfl,m,yw⟩
  have uw := uy.trans yw'
  have Hbelow : ∀ z,v<z→z≤u→InteriorFixedBelow d z wv δ := by
    intro z vz zu a b x'' y'' ee VV zn MM ss dx xz wy
    rcases lt_trichotomy (x'' b) v with xv|xv|vx
    · exact (T.fixed_below v T.above_j.le le_rfl) ee VV (vz.le.trans zn) MM ss dx xv
    · exact (terminal_row_interior hreg B U L T ee VV ss
        (xv.ge.trans (ee.shape.le _ ss.le)) wy MM).2 _ ss.le xv.le
    exact (ee.shape.le _ ss.le).eq_or_lt.resolve_right fun move=>
      min _ ⟨vx,a,b,x'',y'',ee,VV,ss,MM,rfl,move,wy⟩ (xz.trans_le zu)
  have vx' : v≤x' i' := xi'.symm ▸ vu.le
  have xl : x' i'≤lv := xi'.symm ▸ (uw.le.trans T.step.le)
  obtain ⟨_,Fix⟩:=terminal_fixThrough_inside hreg B U L T e' V' s' Md' vx' xl (xi'.trans_lt uy)
  obtain ⟨w₀,w₀u,Nw₀,Fw₀u⟩:=exists_nonstep_base_of_finiteLayer u
  have vw₀ : v≤w₀ := by
    by_contra! w₀v
    exact not_step_of_reachCofinal T.cofinal (step_of_finiteLayer_lt
      (finiteLayer_of_le Fw₀u w₀v.le vu.le) w₀v)
  rcases vw₀.eq_or_lt with rfl|vw₀
  · have Z := (terminal_row_interior hreg B U L T e' V' s' (vu.le.trans uy.le) yw' Md').1
    exact (xi'.trans_lt uy).ne (marked_finite e' Z s'.le (xi'.symm ▸ Fw₀u))
  have Rw₀ := terminal_interior_guards hreg B U L T Xmax uw Hbelow w₀ vw₀ w₀u Nw₀
  have y't : y' i'≤t := yw'.le.trans (T.step.le.trans (T.le_l.trans B.top.bound))
  have nRw₀ : ¬Reach w₀ (y' i') := by
    intro R
    have Z := (Rw₀ e' V' s' (w₀u.trans uy.le) y't R Md').1
    exact (xi'.trans_lt uy).ne (marked_finite e' Z s'.le (xi'.symm ▸ Fw₀u))
  have T_init : BlockThrough d w₀ u u :=
    ((blockThrough_refl d w₀).enlarge Fw₀u.le).finite Fw₀u le_rfl
  obtain ⟨p_anc,z_fin,l_cut,vp,pw₀,Np,Rpy,uz_fin,zfin_y,lcut_y,T_blk⟩ :=
    terminal_interior_descent hreg B U Xmax L T uw Hbelow vw₀ w₀u Nw₀ Fw₀u uy yw'
      w₀ vw₀ le_rfl Nw₀ (reach_refl w₀) nRw₀ u u le_rfl uy uy T_init
  have Mp : Marked (Response n' x' y' E E) (y' n') p_anc p_anc := by
    rcases vp.eq_or_lt with rfl|vp
    · exact (terminal_row_interior hreg B U L T e' V' s' (vu.le.trans uy.le) yw' Md').1
    exact ((terminal_interior_guards hreg B U L T Xmax uw Hbelow p_anc vp (pw₀.trans w₀u) Np)
      e' V' s' (pw₀.trans (w₀u.trans uy.le)) y't Rpy Md').1
  obtain ⟨A,LA,WA⟩:=T_blk
  obtain ⟨P,LP,WP⟩:=Mp
  have du := T.guard_tail.low.trans vu
  have yyn := e'.shape.right _ _ s' le_rfl
  let G : Finset Ω := {d,p_anc,z_fin,y' i'} ∪ (A∪P)
  obtain ⟨f,Resp,X⟩:=Fix G (by
    intro z hz
    simp only [G,Finset.mem_union,Finset.mem_insert,Finset.mem_singleton] at hz
    rcases hz with (rfl|rfl|rfl|rfl)|hz|hz
    exacts [du.trans (uy.trans yyn),(pw₀.trans w₀u).trans_lt (uy.trans yyn),
      zfin_y.trans yyn,yyn,(LA z hz).trans_lt (lcut_y.trans yyn),LP z hz])
  have fd : f d=d := X d (by simp [G]) le_rfl
  have PC : PosCopy (x' n') d G f := ⟨Resp.mono,fun _ hz g=>X _ hz g.le,Resp.bound,Resp.keep⟩
  have fp := WP _ _ Resp (fun _ hz=>by simp [G,hz])
  have fz := WA G (fun _ hz=>by simp [G,hz]) _ _ PC fd fp
  have yG : y' i'∈G := by simp [G]
  exact (uz_fin.trans fz).not_gt ((Resp.mono _ (by simp [G]) _ yG zfin_y).trans_eq
    ((Resp.pin _ s'.le yG).trans xi'))


include hreg B U Xmax L T in
theorem terminal_component_immediate :
    ImmediateBetween (o) d j lv := by
  intro p' w' h' jp' Mp' _ Mot_o hlt
  have dp' : d<p' := Mp'.choose_spec.1
  have jh : j≤h' := jp'.trans (Mot_o.1.trans Mot_o.hi).le
  have ht : h'≤t := hlt.le.trans (T.le_l.trans B.top.bound)
  have V : h'<δ := ht.trans_lt U.base.bound
  have wt : w'≤t := Mot_o.hi.le.trans ht
  by_cases Md : Marked (Response 2 (triple (o) p' h') (triple (o) w' h') E E) h' d d
  · exfalso
    rcases lt_or_ge p' v with pv|vp
    · rcases le_or_gt v h' with vh|hv
      · exact Mot_o.1.ne ((T.fixed_below v T.above_j.le le_rfl) Mot_o.2 V vh Md
          (i:=1) (by decide) dp'.le pv)
      exact Mot_o.1.ne ((T.fixed_below h' jh hv.le) Mot_o.2 V le_rfl Md
        (i:=1) (by decide) dp'.le (Mot_o.1.trans Mot_o.hi))
    have ww : w'<wv := Mot_o.hi.trans_le (T.step.le_of_lt hlt)
    exact Mot_o.1.ne (terminal_no_interior_move hreg B U Xmax L T Mot_o.2 V
      (i:=1) (by decide) Md vp ww)
  exact U.immediate hreg (QuietObstruction.exceptional hreg U Mot_o.2 V
    (by decide : 1<2) (dp'.trans Mot_o.1).le wt Md).motion

include hreg B U Xmax L T in
theorem terminal_component_fixed_above {l_next : Ω} (K : lv⋖l_next) :
    FixedBelow d l_next δ := by
  intro n i x y e V yn Md s dx xl
  have xl' : x i≤lv := K.le_of_lt xl
  have far : lv<y n := K.lt.trans_le yn
  rcases lt_or_ge (x i) v with xv|vx
  · exact (T.fixed_below v T.above_j.le le_rfl) e V
      ((T.lt_w.trans T.step.lt).le.trans far.le) Md s dx xv
  rcases lt_trichotomy (y i) wv with yw|yw|wy
  · exact terminal_no_interior_move hreg B U Xmax L T e V s Md vx yw
  · exact terminal_boundary_fixed_unconditional hreg B U L T e V far s Md dx (.inl yw)
  rcases le_or_gt (y i) lv with yl|ly
  · have eq : y i=lv := yl.eq_of_not_lt fun h=>T.step.2 wy h
    exact terminal_boundary_fixed_unconditional hreg B U L T e V far s Md dx (.inr eq)
  exact (terminal_no_crossing hreg B U L T Xmax e V s Md vx xl' ly).elim


#print axioms terminal_parent_inside
#print axioms terminal_sourceRowsBefore
#print axioms terminal_sourceGeometry
#print axioms terminal_no_age_to_child
#print axioms terminal_interior_child_block
#print axioms terminal_interior_descent
#print axioms terminal_no_interior_move
#print axioms terminal_component_immediate
#print axioms terminal_component_fixed_above
include hreg B U J Xmax L T in
/-- Absorbing the terminal component at the original outer maximum
would contradict maximality of the cofinal cover. Thus the first
terminal component, if it survives, is a genuine strict internal one. -/
theorem terminal_top_strictly_inside_outer : lv<l := by
  refine T.le_l.lt_of_ne ?_
  intro eq
  subst lv
  haveI : NoMaxOrder Ω := hreg.noMaxOrder
  have jl : j≤l := T.above_j.le.trans (T.lt_w.trans T.step.lt).le
  obtain ⟨l_next,Kl⟩ := exists_covBy_of_noMaxOrder l
  have Imm_l := terminal_component_immediate hreg B U Xmax L T
  have Hl_next := terminal_component_fixed_above hreg B U Xmax L T Kl
  have Cov_j : CofinalCover (o) d j :=
    cofinalCover_of_noCofinal_below hreg B U L (fun _ jz zj => (jz.not_gt zj).elim)
  have Cov : CofinalCover (o) d l_next := by
    intro u' du' u'_lt Cu'
    rcases lt_or_ge u' j with u'j | ju'
    · exact Cov_j u' du' u'j Cu'
    · have u'l : u' ≤ l := Kl.le_of_lt u'_lt
      have ru' : r < u' := B.roof.above.trans (B.roof.roof_lt.trans (L.lt.trans_le ju'))
      have R_r_u' : Reach r u' := (show Reach r l from B.top.top.1).lower ru'.le u'l
      exact ⟨j, l, ju', Imm_l, fun _ Ru'y => B.top.top.2 (reach_trans R_r_u' Ru'y)⟩
  have dl : d < l := B.below.low.trans B.top.longer
  obtain ⟨b_pin, br, Pin⟩ := B.pin
  have Rdl : Reach d l := (U.limit.reach hreg U.lt.le).2.lower dl.le B.top.bound
  have Act : ActiveLevel (o) d l :=
    Cov.active hreg Pin (br.trans B.top.longer) Rdl Kl.le
      (B.below.test_last hreg U B.top B.noAge B.active)
  have lt_t : l < t := by
    refine B.top.bound.lt_of_ne fun EqTop => ?_
    obtain ⟨n, x, y, i, e, Ht, V, s, G, m, Y⟩ := QuietObstruction.high_witness U
    have W : t < y n := Ht.trans_le (e.shape.le _ le_rfl)
    have Z := (U.minimal.local_lower hreg U.base e Ht V s (U.limit.1.trans G) m Y).1
    have Md : Marked (Response n x y E E) (y n) d d := by
      by_contra N
      exact (U.immediate hreg (QuietObstruction.exceptional hreg U e V s
        (G.trans m).le Y N).motion).2 Z W
    have l'yn : l_next ≤ y n := le_of_not_gt (Kl.2 (EqTop.symm ▸ W))
    have xl' : x i < l_next := ((m.le.trans Y).trans_eq EqTop.symm).trans_lt Kl.lt
    exact m.ne (Hl_next e V l'yn Md s G.le xl')
  have Closed : ∀ ⦃u' w'⦄, d < u' → u' ≤ l → Reach u' w' → w' ≤ l := by
    intro u' w' du' u'l R
    rcases lt_or_ge u' r with u'r | ru'
    · exact (B.below.closed du' u'r R).le.trans B.top.longer.le
    · exact B.top.top.2 (reach_trans ((show Reach r l from B.top.top.1).lower ru' u'l) R)
  have Stop : ∀ ⦃v' z' m'⦄, d ≤ v' → v' ≤ l → l < z' → z' < m' → ChainStop d d v' m' := by
    intro v' z' m' dv' v'l lz' z'm'
    have lm' : l < m' := lz'.trans z'm'
    rcases lt_or_ge v' j with v'j | jv'
    · exact B.stop_before hreg U J L jl dv' v'j (jl.trans_lt lm').le
    · obtain ⟨p_base, pc, Q_base⟩ := B.roof.base_pin hreg U
      obtain ⟨a₁, _, w₁, k₁, da₁, _, _, a₁w₁, w₁k₁, k₁b, H_pin, L_pin⟩ := Pin
      have da : d < a := B.below.low.trans B.roof.above
      have rc : r < c := B.roof.above.trans B.roof.roof_lt
      have cl : c < l := L.lt.trans_le jl
      have rl : r < l := rc.trans cl
      have w₁b : w₁ < b_pin := w₁k₁.trans k₁b
      have a₁b : a₁ < b_pin := a₁w₁.trans w₁b
      obtain ⟨A,Al,HA⟩:=terminal_base_excluded hreg B U L T
      let A_st : Finset Ω := {d, a, p_base, a₁, w₁, b_pin} ∪ A
      refine ⟨A_st, ?_, ?_⟩
      · intro z hz
        simp only [A_st, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with (rfl | rfl | rfl | rfl | rfl | rfl) | hz
        exacts [dl.trans lm', (B.roof.roof_lt.trans cl).trans lm', (pc.trans_lt cl).trans lm',
          ((a₁b.trans br).trans rl).trans lm', ((w₁b.trans br).trans rl).trans lm',
          (br.trans rl).trans lm',
          (Al _ hz).trans ((T.lt_w.trans T.step.lt).trans lm')]
      intro F s' f Sub PC R
      by_contra! df
      have dF : d ∈ F := Sub (by simp [A_st])
      have aF : a ∈ F := Sub (by simp [A_st])
      have pF : p_base ∈ F := Sub (by simp [A_st])
      have a₁F : a₁ ∈ F := Sub (by simp [A_st])
      have w₁F : w₁ ∈ F := Sub (by simp [A_st])
      have bF : b_pin ∈ F := Sub (by simp [A_st])
      have C_fd : ReachCofinal (f d) (f d) :=
        (Q_base.map PC dF aF pF).cofinal (PC.mono _ dF _ aF da)
      have r_le_v' : r ≤ v' := (rc.trans (L.lt.trans_le jv')).le
      have r_lt_fd : r < f d :=
        (B.below.source_above r_le_v' df R).lt_of_ne fun e => B.below.no_cofinal (e.symm ▸ C_fd)
      have c_lt_fd : c < f d := by
        by_contra! fdc
        have S := B.roof.local_seal hreg U B.below.low
        exact (L.lt.trans_le jv').not_ge (S.test.isolates S.low S.reach r_lt_fd fdc R)
      have j_le_fd : j ≤ f d := by
        by_contra! fdj
        have Ffd : FiniteLayer c (f d) := (L.all _ fdj).resolve_left c_lt_fd.not_gt
        exact not_step_of_reachCofinal C_fd (step_of_finiteLayer_lt Ffd c_lt_fd)
      have fd_le_l : f d ≤ l := (reach_le R).trans v'l
      exact HA (Finset.subset_union_right.trans Sub) PC j_le_fd fd_le_l
  have Fixed : ∀ ⦃n i : ℕ⦄ ⦃x y : ℕ → Ω⦄, E n x y → y n < δ → l < y n →
      Marked (Response n x y E E) (y n) d d → i < n → d ≤ x i → x i ≤ l → x i = y i :=
    fun _ _ _ _ e V lyn Md s dx xl =>
      Hl_next e V (le_of_not_gt (Kl.2 lyn)) Md s dx (xl.trans_lt Kl.lt)
  have PT : ProtectedThroughAct (o) d l t δ :=
    ⟨⟨dl.le, lt_t, Act.to_prefixLevel dl.le, Closed, Stop, Fixed⟩, Act⟩
  exact (B.top.longer.trans Kl.lt).not_ge (Xmax.bounds l_next (PT.to_below Kl) Cov)

#print axioms terminal_top_strictly_inside_outer
end LogicUnity.CrossRepo.JointPinsClosureTerminalPin
