import LogicUnity.CrossRepo.DotEClosureAnchorRestore
import LogicUnity.CrossRepo.DotEClosurePinOriginLimit
import LogicUnity.CrossRepo.JointPinsClosureRootExterior

namespace LogicUnity.CrossRepo.DotEClosureCapDescent
open JointPins JointPinsCoreLocation JointPinsStageOne JointPinsStageOneBarriers
  JointPinsStageOneParamThreshold JointPinsOpusRestart JointPinsSlidingDichotomy
  JointPinsRoom JointPinsParamClosureEquiv JointPinsLaneTwoSidedPin
open JointPinsCoreHardWalls (reach_trans reach_le reach_refl reach_right_limit)
open JointPinsSlideDemandAndPrefixBridge (exists_covBy_of_noMaxOrder)
open JointPinsClosure JointPinsClosureStuckLimit JointPinsFiniteGapRigidity
open JointPinsClosureTerminalPin (TerminalCofinalPin)
open DotEClosureSubcapSweep DotEClosureSubcapCover DotEClosurePacketGeometry DotEClosurePacketLayer
open DotEClosurePacketFrontier DotEClosureAnchorNative DotEClosureAnchorFork
open DotEClosureAnchorConcentration DotEClosurePinOriginLimit
open DotEClosureAnchorRestore
open SubtleOmega
universe u
variable {Ω:Type u} [LinearOrder Ω] [WellFoundedLT Ω]
variable {q d t δ r l a w k c j u m p h b A x y : Ω}

/-- A unique strict pin cannot target a root reaching past its
pin roof. Reflecting the whole pin through that target's Reach
would give a second distinct pin from the same unchanged source. -/
theorem single_pin_target_cap_bound (Single:SinglePin u)
    (Q:DirectPin u p h) (up:u<p) :
    ∀ z,Reach p z→z≤h := by
  classical
  intro z R
  by_contra! hz
  let F:Finset Ω:={u,p,h}
  have ph:=Q.shape.right 0 1 (by decide) le_rfl
  obtain ⟨f,P⟩:=R.respond F (by
    intro v hv
    simp only [F,Finset.mem_insert,Finset.mem_singleton] at hv
    rcases hv with rfl|rfl|rfl
    exacts [up.trans (ph.trans hz),ph.trans hz,hz])
  have fu:f u=u:=P.fix _ (by simp [F]) up
  have fp:f p<p:=P.bound _ (by simp [F])
  have strict:u<f p:=fu.symm.trans_lt (P.mono _ (by simp [F]) _ (by simp [F]) up)
  have PC:PosCopy p p F f:=⟨P.mono,P.fix,P.bound,P.keep⟩
  have Q':DirectPin u (f p) (f h):=fu ▸ Q.map PC (by simp [F]) (by simp [F]) (by simp [F])
  exact fp.ne (Single Q' strict Q up)

/-- A true descent of the roof when a moving row already fixes
the prefix of an anchor with a smaller greatest Reach containing
both moving coordinates. The maximum cap is never assumed to
move downward: positive Reach bounds it and PrefixLevel pins it. -/
theorem descend_to_own_cap (hreg:OmegaRegular Ω) (Q:Motion b A x y)
    (Top:IsGreatest {z|Reach b z} c) (yc:y≤c) (cA:c<A)
    {C:Ω} (K:c⋖C) : y<c∧Motion b C x y := by
  classical
  have nb:botElem hreg<b:= by
    by_contra! bb
    have eq:b=botElem hreg:=le_antisymm bb (botElem_le hreg _)
    have b_lt_c:=Q.lo.trans (Q.1.trans_le yc)
    have R:Reach b c:=Top.1
    exact DotEClosureAnchorSucc.bottom_not_reach hreg (eq ▸ b_lt_c) (eq ▸ R)
  have L:=max_level hreg nb Top
  obtain ⟨T,TL,W⟩:=L
  have yc':y<c:=by
    refine yc.lt_of_ne ?_
    intro eq
    let F:=insert c T
    have Fl:∀ z∈F,z<A:=by
      intro z hz
      rcases Finset.mem_insert.mp hz with rfl|hz
      exacts [cA,(TL _ hz).trans_lt cA]
    obtain ⟨f,P⟩:=Q.2.respond F Fl
    have PC:PosCopy A b F f:=⟨P.mono,P.fix,P.bound,P.keep⟩
    have ge:c≤f c:=W F (Finset.subset_insert _ _) A b f PC (by
      intro z hz zb
      rcases zb.eq_or_lt with rfl|zb
      · exact P.pin 0 (by decide) hz
      exact P.fix _ hz zb)
    have fy:f y=x:=P.pin 1 (by decide) (by simp [F,eq,triple,cons])
    exact (Q.1.trans_eq eq).not_ge (ge.trans_eq ((congrArg f eq).symm.trans fy))
  refine ⟨yc',⟨Q.1,unfold_E.mpr ⟨trip_shape Q.lo Q.1.le (yc'.trans K.lt),?_⟩⟩⟩
  intro F Fl
  let G:=F∪{b,c}
  have lowG:∀ z∈G,z<A:=by
    intro z hz
    simp only [G,Finset.mem_union,Finset.mem_insert,Finset.mem_singleton] at hz
    rcases hz with hz|rfl|rfl
    exacts [(K.le_of_lt (Fl _ hz)).trans_lt cA,Q.lo.trans (Q.1.trans (yc'.trans cA)),cA]
  obtain ⟨f,P⟩:=Q.2.respond G lowG
  have bG:b∈G:=by simp [G]
  have cG:c∈G:=by simp [G]
  have fb:f b=b:=P.pin 0 (by decide) bG
  have R':Reach b (f c):=fb ▸ P.keep 0 _ _ Top.1 (fun _ _=>⟨bG,cG⟩)
  have fc:f c≤c:=Top.2 R'
  have I:F⊆G:=Finset.subset_union_left
  refine ⟨f,fun _ z _ q l=>P.mono _ (I z) _ (I q) l,
    fun _ z l=>P.fix _ (I z) l,?_,?_,
    fun n x y e onF=>P.keep n x y e (fun i hi=>⟨I (onF i hi).1,I (onF i hi).2⟩)⟩
  · intro i hi hz
    interval_cases i
    · exact P.pin 0 (by decide) (I hz)
    · exact P.pin 1 (by decide) (I hz)
    · exact ((lt_irrefl C) (Fl _ hz)).elim
  · intro z hz
    rcases (K.le_of_lt (Fl _ hz)).eq_or_lt with eq|zc
    · exact (congrArg f eq).trans_lt (fc.trans_lt K.lt)
    exact ((P.mono _ (I hz) _ cG zc).trans_le fc).trans K.lt

variable (hreg:OmegaRegular Ω)
variable (B:PacketFarRoof hreg d r a w k c l t δ)
variable (U:QuietObstruction q d t δ)
variable (L:LayerEnd c j)
variable (Xmax:MaxPacketCover hreg d r t δ)

include hreg B U L in
/-- The actual high-motion branch now splits into a motion with
the pin source itself as fixed prefix anchor, or genuinely
cofinal common-cap native-pin sources. The first is stronger
than merely keeping the pivot coordinates fixed. -/
theorem actual_anchor_modes (ju:j<u) (ml:m≤l)
    (H:NativeAnchoredPrefix d t δ j u) (Top:IsGreatest {z|Reach u z} m)
    (up:u<p) (K:p⋖h) (hm:h≤m) (Q:DirectPin u p h)
    (Ar:AnchorResidual j u p h m δ) :
    ∃ b A x y,j<b∧b<u∧m⋖A∧A<δ∧h<x∧y<m∧
      IsGreatest {z|Reach b z} m∧PrefixLevel b m∧Motion b A x y∧
      Marked (Response 2 (triple b x A) (triple b y A) E E) A p p∧
      (∀ z q,p≤z→z<x→q<m→¬Motion b A z q)∧
      ((Motion u A x y ∧ ∀ F:Finset Ω,(∀ z∈F,z<A)→
          ∃ T f,F⊆T∧Response 2 (triple u x A) (triple u y A) E E T f∧
            f m=m∧f p=p) ∨
        ∃ ell,u<ell∧ell≤x∧ReachCofinal ell m∧Reach ell m∧
          ∀ z<ell,∃ s,z<s∧s<ell∧PinRoot u m x s∧ReachCofinal s s) := by
  classical
  obtain ⟨b,A,x,y,jb,bu,Km,Av,hm',px,ym,T,Lev,M,Mp,Mu,Min⟩:=
    actual_minimal_anchor hreg B U L ju ml H Top up K Q Ar
  have hx:h<x:=by
    have hx:h≤x:=le_of_not_gt (K.2 px)
    refine hx.lt_of_ne ?_
    intro eq
    exact M.1.ne (marked_finite M.2 Mp (i:=1) (by decide)
      (eq ▸ (FiniteLayer.base p).next K))
  refine ⟨b,A,x,y,jb,bu,Km,Av,hx,ym,T,Lev,M,Mp,Min,?_⟩
  rcases fixed_pivot_or_accumulation hreg M Km ym Lev up K hx Q Top.1
    (DotEClosurePacketSweep.native_single_pin hreg ju H) Mu with Fix|Acc
  · left
    have db:d<b:=B.below.low.trans (B.roof.above.trans (B.roof.roof_lt.trans (L.lt.trans jb)))
    exact guarded_fixed_anchor hreg U M Km ym (ml.trans B.top.bound) Av db bu
      (up.trans px) up
      (DotEClosurePacketSweep.native_guard_tail hreg B L ju
        ((reach_le Top.1).trans (ml.trans B.top.bound)) H (Q.cofinal up))
      Top.1 Fix (K.le.trans hm)
  exact .inr Acc

#print axioms single_pin_target_cap_bound
#print axioms descend_to_own_cap
#print axioms actual_anchor_modes
end LogicUnity.CrossRepo.DotEClosureCapDescent
