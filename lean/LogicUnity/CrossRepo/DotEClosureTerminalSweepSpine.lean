import LogicUnity.CrossRepo.DotEClosureTerminalSweepTop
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
variable {m : Ω}

/-- One uniform finite spine test applies at every cut THROUGH the
new reach interval, before its interior has been swept. -/
theorem horizon_spine_stop (ju : j<u) (H : SweptPrefix d t δ j u)
    (R_u : Reach u m) (mt : m≤t) {z : Ω} (uz : u≤z) (zm : z≤m) :
    SpineStop d z := by
  classical
  obtain ⟨A,Al,HA⟩:=swept_base_exclusion hreg B U L
  obtain ⟨p_base,pc,Q⟩:=B.roof.base_pin hreg U
  obtain ⟨b_pin,br,a₁,p₁,w₁,k₁,da₁,_,_,a₁w₁,w₁k₁,k₁b,H_pin,_⟩:=B.pin
  have w₁b : w₁<b_pin := w₁k₁.trans k₁b
  have a₁b : a₁<b_pin := a₁w₁.trans w₁b
  have db : d<b_pin := da₁.trans a₁b
  have cu : c<u := L.lt.trans ju
  have ru : r<u := B.roof.above.trans (B.roof.roof_lt.trans cu)
  have da : d<a := B.below.low.trans B.roof.above
  let G : Finset Ω := A∪{d,a,p_base,a₁,w₁,k₁,b_pin}
  refine ⟨G,?_,?_⟩
  · intro s hs
    simp only [G,Finset.mem_union,Finset.mem_insert,Finset.mem_singleton] at hs
    rcases hs with hs|(rfl|rfl|rfl|rfl|rfl|rfl|rfl)
    exacts [(Al _ hs).trans_lt (cu.trans_le uz),(B.below.low.trans ru).trans_le uz,
      B.roof.roof_lt.trans (cu.trans_le uz),pc.trans_lt (cu.trans_le uz),
      a₁b.trans (br.trans (ru.trans_le uz)),w₁b.trans (br.trans (ru.trans_le uz)),
      k₁b.trans (br.trans (ru.trans_le uz)),br.trans (ru.trans_le uz)]
  intro F s b f I P low fd R
  by_contra! df
  have Cof := (Q.map P (I (by simp [G])) (I (by simp [G])) (I (by simp [G]))).cofinal
    (P.mono _ (I (by simp [G])) _ (I (by simp [G])) da)
  have rfd : r<f d := (B.below.source_above (ru.le.trans uz) df R).lt_of_ne
    (fun e=>B.below.no_cofinal (e.symm ▸ Cof))
  have cfd : c<f d := by
    by_contra! fdc
    have S := B.roof.local_seal hreg U B.below.low
    exact (cu.trans_le uz).not_ge (S.test.isolates S.low S.reach rfd fdc R)
  have jfd : j≤f d := by
    by_contra! fdj
    have Ffd := (L.all _ fdj).resolve_left cfd.not_gt
    exact not_step_of_reachCofinal Cof (step_of_finiteLayer_lt Ffd cfd)
  rcases lt_or_ge (f d) u with fdu|ud
  · apply HA (Finset.subset_union_left.trans I) P
    rcases H _ jfd fdu with ⟨p',c',pf,fc,_,C⟩|⟨NP,_,_⟩
    · exact .inl ⟨p',c',pf,fc,C.toClosedImmediate⟩
    exact .inr NP
  have dF : d∈F := I (by simp [G])
  have aF : a₁∈F := I (by simp [G])
  have wF : w₁∈F := I (by simp [G])
  have kF : k₁∈F := I (by simp [G])
  have bF : b_pin∈F := I (by simp [G])
  have fa := P.mono _ dF _ aF da₁
  have fw := P.mono _ aF _ wF a₁w₁
  have Q' := H_pin.map P aF wF bF
  have Mot := Q'.motion (df.trans fa) fw
  have fb : f b_pin<m := (low _ (by simp [G])).trans_le zm
  have K := horizon_low_param_immediate hreg B U L ju H R_u (ud.trans fa.le) fb mt Mot
  exact K.2 (P.mono _ wF _ kF w₁k₁) (P.mono _ kF _ bF k₁b)

/-- The unique strict pin of a cofinal swept root has its literal
roof within its own greatest reach, even when not terminal. -/
theorem swept_pin_roof_le_top (ju : j<u) (ml : m≤l)
    (Fj : FixedBelow d j δ) (H : AnchoredPrefix d t δ j u)
    (Top : IsGreatest {z | Reach u z} m)
    {w h : Ω} (uw : u<w) (Q : DirectPin u w h) (V : h<δ) : h≤m := by
  have wm := Top.2 Q.reach
  have W := swept_no_long_pin hreg B U L ju ((reach_le Top.1).trans (ml.trans B.top.bound))
    H.swept.ready uw (wm.trans (ml.trans B.top.bound)) V Q
  by_contra! mh
  have eq := wm.antisymm (W.le_of_lt mh)
  have du : d<u := B.below.low.trans (B.roof.above.trans (B.roof.roof_lt.trans (L.lt.trans ju)))
  have Mot := Q.motion du uw
  have Md := QuietObstruction.anchored hreg U le_rfl Mot V (wm.trans (ml.trans B.top.bound))
  exact (swept_high_to_top hreg B U L Xmax ju ml Fj H (Q.cofinal uw) Top
    Mot.2 V (i:=1) (by decide) Md le_rfl ((reach_le Top.1)) uw mh).1.ne eq

/-- After the unique pivot, the conditional ShortPin hypothesis
eliminates ALL proper movements whose output is strictly beneath
the maximum and whose roof is above the pin roof. -/
theorem swept_postpivot_fixed (ju : j<u) (ml : m≤l)
    (Fj : FixedBelow d j δ) (H : SweptPrefix d t δ j u)
    (Prior : ∀ a,j≤a→a<u→ShortPin a)
    (Top : IsGreatest {z | Reach u z} m)
    {w h : Ω} (uw : u<w) (K : w⋖h) (Q : DirectPin u w h)
    {n i : ℕ} {x y : ℕ→Ω} (e : E n x y) (V : y n<δ) (s : i<n)
    (Md : Marked (Response n x y E E) (y n) d d)
    (wx : w≤x i) (ym : y i<m) (far : h<y n) : x i=y i := by
  classical
  obtain ⟨b,bx,Nb,Fbx⟩:=exists_nonstep_base_of_finiteLayer (x i)
  rcases le_or_gt b w with bw|wb
  · exact swept_pivot_finite_fixed hreg B U L ju H Top.1 (ml.trans B.top.bound) uw K Q
      e V s Md (finiteLayer_from_mid Fbx bw wx) ym.le far
  have bm : b<m := bx.trans_lt ((e.shape.le _ s.le).trans_lt ym)
  have Rb := (show Reach u m from Top.1).lower (uw.le.trans wb.le) bm.le
  rcases later_nonstep_near_top hreg B U L ju Fj H Prior Top ml uw Q wb Rb Nb with eq|C
  · exact (bm.ne eq).elim
  have bx' := bx.trans (e.shape.le _ s.le)
  rcases bx'.eq_or_lt with eq|lt
  · exact (eq ▸ bx).antisymm (e.shape.le _ s.le) |>.symm
  exact (C.2 lt ym).elim
#print axioms horizon_spine_stop
#print axioms swept_pin_roof_le_top
#print axioms swept_postpivot_fixed
end LogicUnity.CrossRepo.DotEClosureTerminalSweep
