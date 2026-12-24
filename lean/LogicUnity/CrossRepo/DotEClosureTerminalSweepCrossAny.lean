import LogicUnity.CrossRepo.DotEClosureTerminalSweepHorizon
import LogicUnity.CrossRepo.DotEClosureTerminalSweepDescent

namespace LogicUnity.CrossRepo.DotEClosureTerminalSweep
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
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
/-- The prefix bound and the protected threshold need not coincide.
A finite block at an actual reaching horizon can be passed down the
old ancestry even when that entire horizon is still unprocessed. -/
theorem anchored_descent_to_horizon (ju : j<u) (ul : u≤l)
    (Fj : FixedBelow d j δ) (H : AnchoredPrefix d t δ j u)
    {endpt y_hi : Ω} (ue : u≤endpt) (ey : endpt<y_hi) (yl : y_hi≤l) :
    ∀ s,j≤s→s≤u→¬Step s→¬Reach s y_hi→
      ∀ w₀,FiniteLayer w₀ endpt→Reach s w₀→
        ∀ z_blk l_tail,endpt≤z_blk→z_blk<y_hi→l_tail<y_hi→BlockThrough d s z_blk l_tail→
      ∃ p_anc z_fin l_cut,(p_anc=r ∨ (j≤p_anc ∧ p_anc≤u)) ∧
        RowGuard d p_anc t δ ∧ Reach p_anc y_hi ∧
        endpt≤z_fin ∧ z_fin<y_hi ∧ l_cut<y_hi ∧ BlockThrough d p_anc z_fin l_cut := by
  classical
  haveI : NoMaxOrder Ω := hreg.noMaxOrder
  have uy : u<y_hi := ue.trans_lt ey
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
        rcases le_or_gt endpt m with um|mu
        · exact ih b bs jb.le (bs.le.trans su) Nb nRby w₀ Fw₀u (reach_trans Rbs Rsw₀)
            m m um my my Tb
        · have Fmu := finiteLayer_from_mid Fw₀u wm mu.le
          have Tb' : BlockThrough d b endpt endpt := (Tb.enlarge Fmu.le).finite Fmu le_rfl
          exact ih b bs jb.le (bs.le.trans su) Nb nRby w₀ Fw₀u (reach_trans Rbs Rsw₀)
            endpt endpt le_rfl ey ey Tb'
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
      have Fcu := finiteLayer_from_mid Fw₀u wc (cu.le.trans ue)
      obtain ⟨b,jb,bp,Rbc,Tb⟩:=S.anchor
      have Nb := no_step_of_reach Rbc (bp.trans_le (ps.trans sc))
      have Tb' : BlockThrough d b endpt endpt := (Tb.enlarge Fcu.le).finite Fcu le_rfl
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
        exact ⟨b,endpt,endpt,.inr ⟨jb,Bu.le⟩,Rb,Rby,le_rfl,ey,ey,Tb'⟩
      exact ih b (bp.trans_le ps) jb (bp.le.trans (ps.trans su)) Nb Rby
        c' Fcu Rbc endpt endpt le_rfl ey ey Tb'


variable {m : Ω}
/-- Every cofinal next root supplies a prior finite block at its
greatest reach, irrespective of the position of its pin roof. -/
theorem swept_horizon_anchor (ju : j<u) (mt : m≤t)
    (H : AnchoredPrefix d t δ j u) (C : ReachCofinal u u)
    (Top : IsGreatest {z | Reach u z} m) :
    ∃ b,j<b ∧ b<u ∧ IsGreatest {z | Reach b z} m ∧ BlockThrough d b m m := by
  classical
  haveI : NoMaxOrder Ω := hreg.noMaxOrder
  have D := swept_guard_tail hreg B U L ju ((reach_le Top.1).trans mt) H.swept.ready C
  obtain ⟨a_s,l',H_s,B_le⟩ := D.cofinal.shared U D.low D.bound
  have eq : l'=m :=
    ((H_s.top.2 (reach_trans H_s.to_limit Top.1)).antisymm
      (Top.2 (H_s.closed hreg D.cofinal))).symm
  subst l'
  obtain ⟨b,G_lt,bu,R_bu,Y⟩ := D.tail _ (max_lt H_s.below ju)
  have ab : a_s≤b := (le_max_left _ _).trans G_lt.le
  have jb : j<b := (le_max_right _ _).trans_lt G_lt
  have db : d<b := B.below.low.trans (B.roof.above.trans (B.roof.roof_lt.trans (L.lt.trans jb)))
  have R'_b : IsGreatest {z | Reach b z} m :=
    ⟨H_s.common _ (H_s.above.trans_le ab) bu R_bu, fun _ Q => H_s.sub ab bu.le Q⟩
  have hk : ∃ k_cut,(b=k_cut ∨ b⋖k_cut) ∧ k_cut≤u ∧ ¬AnyMotion (botElem hreg) d k_cut := by
    by_cases Mb : AnyMotion (botElem hreg) d b
    · obtain ⟨k_cut,K⟩:=exists_covBy_of_noMaxOrder b
      have W : k_cut≤u := le_of_not_gt (K.2 bu)
      exact ⟨k_cut,.inr K,W,QuietObstruction.safe_succ hreg U Mb K (W.trans D.bound)⟩
    exact ⟨b,.inl rfl,bu.le,Mb⟩
  obtain ⟨k_cut,Lcut,W_le,Ncut⟩:=hk
  have bk : b≤k_cut := Lcut.elim le_of_eq CovBy.le
  have D_b : RootGuard (botElem hreg) d b k_cut m :=
    Y.restrict db.le R'_b.1 (B_le.trans_lt U.base.bound) B_le Lcut Ncut
  exact ⟨b,jb,bu,R'_b,(D_b.last_test hreg U B_le
    (W_le.trans (reach_le Top.1)) R'_b).block (db.le.trans bk)⟩

/-- Crossing beyond the new root's greatest reach is impossible
from any input in that reach interval, even before the interior is
absorbed. No particular pin or pin multiplicity is assumed. -/
theorem swept_horizon_no_cross (ju : j<u) (ml : m≤l)
    (Fj : FixedBelow d j δ) (H : AnchoredPrefix d t δ j u)
    (C : ReachCofinal u u) (Top : IsGreatest {z | Reach u z} m)
    {n i : ℕ} {x y : ℕ→Ω}
    (e : E n x y) (V : y n<δ) (s : i<n)
    (Md : Marked (Response n x y E E) (y n) d d)
    (ux : u≤x i) (xm : x i≤m) (my : m<y i) : False := by
  classical
  obtain ⟨yl,Z⟩:=horizon_fixThrough hreg B U L ju H.swept Top.1 ml e V s Md ux xm (xm.trans_lt my)
  obtain ⟨b,jb,bu,TopB,Blk⟩:=swept_horizon_anchor hreg B U L Xmax ju (ml.trans B.top.bound) H C Top
  have um := reach_le Top.1
  have bm : b<m := bu.trans_le um
  have Nb : ¬Step b := no_step_of_reach TopB.1 bm
  have nR : ¬Reach b (y i) := fun R=>my.not_ge (TopB.2 R)
  obtain ⟨p_anc,z_fin,l_cut,ploc,Rp,Rpy,uz_fin,zfin_y,lcut_y,T_blk⟩ :=
    anchored_descent_to_horizon hreg B U L Xmax ju (um.trans ml) Fj H um my yl
      b jb.le bu.le Nb nR m (FiniteLayer.base m) TopB.1 m m le_rfl my my Blk
  have pu : p_anc≤u := by
    rcases ploc with rfl|⟨_,pu⟩
    · exact (B.roof.above.trans (B.roof.roof_lt.trans (L.lt.trans ju))).le
    exact pu
  have Mp : Marked (Response n x y E E) (y n) p_anc p_anc :=
    (Rp e V s (pu.trans (um.trans my.le)) (yl.trans B.top.bound) Rpy Md).1
  obtain ⟨A,LA,WA⟩:=T_blk
  obtain ⟨P,LP,WP⟩:=Mp
  have dm : d<m := (B.below.low.trans (B.roof.above.trans (B.roof.roof_lt.trans (L.lt.trans ju)))).trans_le um
  have yyn := e.shape.right _ _ s le_rfl
  let G : Finset Ω := {d,p_anc,z_fin,y i}∪(A∪P)
  obtain ⟨f,Resp,X⟩:=Z G (by
    intro z hz
    simp only [G,Finset.mem_union,Finset.mem_insert,Finset.mem_singleton] at hz
    rcases hz with (rfl|rfl|rfl|rfl)|hz|hz
    exacts [dm.trans (my.trans yyn),(pu.trans um).trans_lt (my.trans yyn),zfin_y.trans yyn,yyn,
      (LA z hz).trans_lt (lcut_y.trans yyn),LP z hz])
  have fd : f d=d := X d (by simp [G]) le_rfl
  have PC : PosCopy (x n) d G f := ⟨Resp.mono,fun _ hz g=>X _ hz g.le,Resp.bound,Resp.keep⟩
  have fp := WP _ _ Resp (fun _ hz=>by simp [G,hz])
  have fz := WA G (fun _ hz=>by simp [G,hz]) _ _ PC fd fp
  have yG : y i∈G := by simp [G]
  exact (xm.trans (uz_fin.trans fz)).not_gt ((Resp.mono _ (by simp [G]) _ yG zfin_y).trans_eq
    (Resp.pin _ s.le yG))

#print axioms anchored_descent_to_horizon
#print axioms swept_horizon_anchor
#print axioms swept_horizon_no_cross
end LogicUnity.CrossRepo.DotEClosureTerminalSweep
