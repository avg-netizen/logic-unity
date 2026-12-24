import LogicUnity.CrossRepo.DotEClosureTerminalSweepAbsorb
namespace LogicUnity.CrossRepo.DotEClosureTerminalSweep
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
include hreg
open DotJointPinsReachLimitPlanPinnedFix DotJointPinsReachLimitAllOriginFloor
open DotJointPinsReachLimitGeometryOriginCap DotJointPinsReachLimitHighTopRespond
variable {m : Ω}

/-- Interior reach roots preceding the pivot inherit EndPin from
the prior swept prefix. Their greatest reach is strictly inside
the pocket, so a violation can be reflected with every coordinate. -/
theorem swept_interior_endPin (ju : j<u) (H : SweptPrefix d t δ j u)
    (Prior : ∀ a,j≤a→a<u→EndPin a)
    (R_u : Reach u m) {w h z : Ω} (uw : u<w) (wm : w<m)
    (Q : DirectPin u w h) (uz : u<z) (zw : z<w) : EndPin z := by
  classical
  have Par := (swept_single_pin hreg ju H).parent hreg Q uw
  intro v k l' P zv R
  by_contra! kl
  have lw : l'<w := lt_of_not_ge fun wl=>Par.gap _ uz zw (R.lower zw.le wl)
  have vk := P.shape.right 0 1 (by decide) le_rfl
  let F : Finset Ω := {j,z,v,k,l'}
  obtain ⟨f,E⟩:=R_u.respond F (by
    intro a ha
    simp only [F,Finset.mem_insert,Finset.mem_singleton] at ha
    rcases ha with rfl|rfl|rfl|rfl|rfl
    exacts [ju.trans (uw.trans wm),zw.trans wm,vk.trans (kl.trans (lw.trans wm)),
      kl.trans (lw.trans wm),lw.trans wm])
  let PC : PosCopy u u F f := ⟨E.mono,E.fix,E.bound,E.keep⟩
  have fj := E.fix j (by simp [F]) ju
  have jf := fj.symm.trans_lt (E.mono _ (by simp [F]) _ (by simp [F]) (ju.trans uz))
  have fu := E.bound z (by simp [F])
  have P' := P.map PC (by simp [F]) (by simp [F]) (by simp [F])
  have R' : Reach (f z) (f l') := PC.keep 0 _ _ R (fun _ _=>⟨by simp [F],by simp [F]⟩)
  exact (E.mono _ (by simp [F]) _ (by simp [F]) kl).not_ge
    (Prior _ jf.le fu P' (E.mono _ (by simp [F]) _ (by simp [F]) zv) R')

/-- If all previous roots have EndPin, the first nonterminal
greatest reach can only be the immediate successor of its pin roof. -/
theorem swept_first_nonterminal_shape (ju : j<u) (H : SweptPrefix d t δ j u)
    (Prior : ∀ a,j≤a→a<u→EndPin a)
    (R_u : Reach u m) {w h : Ω} (uw : u<w) (Q : DirectPin u w h) (hm : h<m) :
    h⋖m := by
  classical
  refine ⟨hm,?_⟩
  intro z hz zm
  have wh := Q.shape.right 0 1 (by decide) le_rfl
  let F : Finset Ω := {j,u,w,h,z}
  obtain ⟨f,E⟩:=R_u.respond F (by
    intro a ha
    simp only [F,Finset.mem_insert,Finset.mem_singleton] at ha
    rcases ha with rfl|rfl|rfl|rfl|rfl
    exacts [ju.trans (uw.trans (wh.trans hm)),uw.trans (wh.trans hm),wh.trans hm,hm,zm])
  let PC : PosCopy u u F f := ⟨E.mono,E.fix,E.bound,E.keep⟩
  have fj := E.fix j (by simp [F]) ju
  have jf := fj.symm.trans_lt (E.mono _ (by simp [F]) _ (by simp [F]) ju)
  have fu := E.bound u (by simp [F])
  have Q' := Q.map PC (by simp [F]) (by simp [F]) (by simp [F])
  have R' : Reach (f u) (f z) := PC.keep 0 _ _ (R_u.lower (uw.le.trans (wh.le.trans hz.le)) zm.le)
    (fun _ _=>⟨by simp [F],by simp [F]⟩)
  exact (E.mono _ (by simp [F]) _ (by simp [F]) hz).not_ge
    (Prior _ jf.le fu Q' (E.mono _ (by simp [F]) _ (by simp [F]) uw) R')

/-- The first nonterminal component preserves global ShortPin,
even if relative (non-native) long motions occur at its exact top. -/
theorem swept_short_first_nonterminal (ju : j<u) (H : SweptPrefix d t δ j u)
    (Prior : ∀ a,j≤a→a<u→EndPin a)
    (Top : IsGreatest {z | Reach u z} m) {w h : Ω}
    (uw : u<w) (Q : DirectPin u w h) (K : w⋖h) (hm : h<m) :
    ∀ z,u≤z→z≤m→ShortPin z := by
  classical
  have S := swept_first_nonterminal_shape hreg ju H Prior Top.1 uw Q hm
  have Par := (swept_single_pin hreg ju H).parent hreg Q uw
  intro z uz zm
  rcases uz.eq_or_lt with rfl|uz
  · intro v k y P uv R vy
    have eq := swept_single_pin hreg ju H P uv Q uw
    have wy := eq ▸ vy
    have hy := le_of_not_gt (K.2 wy)
    rcases hy.eq_or_lt with rfl|hy
    · exact ⟨w,K⟩
    have eq' := (Top.2 R).antisymm (le_of_not_gt (S.2 hy))
    exact ⟨h,eq'.symm ▸ S⟩
  rcases lt_trichotomy z w with zw|rfl|wz
  · exact (swept_interior_endPin hreg ju H Prior Top.1 uw (K.lt.trans hm) Q uz zw).short_pin hreg
  · intro v k y P wv R vy
    exact (Par.no_cofinal (P.cofinal wv)).elim
  have hz := le_of_not_gt (K.2 wz)
  rcases hz.eq_or_lt with rfl|hz
  · intro v k y P hv R vy
    exact (no_step_of_reach P.reach hv ⟨w,K⟩).elim
  have eq := zm.antisymm (le_of_not_gt (S.2 hz))
  intro v k y P hv R vy
  exact (no_step_of_reach P.reach hv ⟨h,eq.symm ▸ S⟩).elim

/-- Native-pin control is weaker than control of ALL relative
motions. It is enough to rule out the old long direct-pin packet. -/
structure NativeAnchoredPiece (d t δ j p c : Ω) : Prop where
  low : d<p
  bound : c≤t
  top : IsGreatest {z | Reach p z} c
  nativeImmediate : ∀ s z h,p≤s → s<z → h≤c → DirectPin s z h → z⋖h
  fixedAbove : ∀ ⦃n i : ℕ⦄ ⦃x y : ℕ→Ω⦄, E n x y → y n<δ → c<y n →
    Marked (Response n x y E E) (y n) d d → i<n → p≤x i → x i≤c → x i=y i
  cofinal : ReachCofinal p p
  anchor : ∃ b,j≤b ∧ b<p ∧ Reach b c ∧ BlockThrough d b c c

include B U L Xmax

/-- The native component is absorbed without solving the relative
motion at its exact top, provided prior roots satisfy ShortPin. -/
theorem swept_absorb_native (ju : j<u) (ml : m≤l)
    (Fj : FixedBelow d j δ) (H : AnchoredPrefix d t δ j u)
    (Prior : ∀ a,j≤a→a<u→ShortPin a)
    (Top : IsGreatest {z | Reach u z} m)
    {w h : Ω} (uw : u<w) (K : w⋖h) (Q : DirectPin u w h) (hm : h≤m) :
    NativeAnchoredPiece d t δ j u m := by
  classical
  have du : d<u := B.below.low.trans (B.roof.above.trans (B.roof.roof_lt.trans (L.lt.trans ju)))
  have mt := ml.trans B.top.bound
  have wm := K.le.trans hm
  have C := Q.cofinal uw
  have Par := (swept_single_pin hreg ju H.swept).parent hreg Q uw
  obtain ⟨b,jb,bu,TopB,Blk⟩:=swept_horizon_anchor hreg B U L Xmax ju mt H C Top
  refine ⟨du,mt,Top,?_,?_,C,⟨b,jb.le,bu,TopB.1,Blk⟩⟩
  · intro s z h' us sz h'm P
    have zh := P.shape.right 0 1 (by decide) le_rfl
    have V := h'm.trans_lt (mt.trans_lt U.base.bound)
    rcases us.eq_or_lt with rfl|us
    · exact swept_no_long_pin hreg B U L ju ((reach_le Top.1).trans mt) H.swept.ready sz
        (zh.le.trans (h'm.trans mt)) V P
    rcases lt_trichotomy s w with sw|rfl|ws
    · have zw := lt_of_not_ge fun wz=>Par.gap _ us sw (P.reach.lower sw.le wz)
      have Mot := P.motion (du.trans us) sz
      have Md := QuietObstruction.anchored hreg U le_rfl Mot V (zh.le.trans (h'm.trans mt))
      have hw : h'<w := lt_of_not_ge fun wh'=>
        sz.ne (swept_inside_pocket_high_fixed hreg B U L ju Fj H.swept Top.1 ml uw wm K Q
          Mot.2 V (i:=1) (by decide) Md us.le zw wh')
      exact horizon_low_param_immediate hreg B U L ju H.swept Top.1 us.le
        (hw.trans_le wm) mt Mot
    · exact (Par.no_cofinal (P.cofinal sz)).elim
    have sm := sz.trans (zh.trans_le h'm)
    have Rus := (show Reach u m from Top.1).lower us.le sm.le
    rcases later_nonstep_near_top hreg B U L ju Fj H.swept Prior Top ml uw Q ws Rus
      (no_step_of_reach P.reach sz) with eq|G
    · exact (sm.ne eq).elim
    exact (G.2 sz (zh.trans_le h'm)).elim
  intro n i x y e V far Md s ux xm
  by_contra ne
  have move := (e.shape.le _ s.le).lt_of_ne ne
  have ym := (swept_high_to_top hreg B U L Xmax ju ml Fj H C Top e V s Md ux xm move far).1
  rcases le_or_gt w (x i) with wx|xw
  · exact ne (swept_postpivot_fixed hreg B U L Xmax ju ml Fj H.swept Prior Top uw K Q
      e V s Md wx ym (hm.trans_lt far))
  rcases lt_or_ge (y i) w with yw|wy
  · exact ne (swept_inside_pocket_high_fixed hreg B U L ju Fj H.swept Top.1 ml
      uw wm K Q e V s Md ux yw (wm.trans far.le))
  exact swept_no_high_pivot_cross hreg B U L Xmax ju ml Fj H Top uw hm Q e V s Md ux xw wy far

#print axioms swept_interior_endPin
#print axioms swept_first_nonterminal_shape
#print axioms swept_short_first_nonterminal
#print axioms swept_absorb_native
end LogicUnity.CrossRepo.DotEClosureTerminalSweep
