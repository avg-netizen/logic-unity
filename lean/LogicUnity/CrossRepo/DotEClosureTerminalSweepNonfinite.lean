import LogicUnity.CrossRepo.DotEClosureTerminalSweepCrossFinite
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

omit hreg B U L Xmax in
theorem finiteLayer_of_finite_Ico {w m : Ω} (wm : w≤m)
    (F : (Set.Ico w m).Finite) : FiniteLayer w m := by
  classical
  induction m using WellFoundedLT.induction with
  | ind m ih =>
    rcases wm.eq_or_lt with rfl|wm
    · exact FiniteLayer.base _
    let S := F.toFinset
    have H : S.Nonempty := ⟨w,(Set.Finite.mem_toFinset F).mpr ⟨le_rfl,wm⟩⟩
    let b := S.max' H
    have bm : b∈Set.Ico w m := (Set.Finite.mem_toFinset F).mp (S.max'_mem H)
    have K : b⋖m := ⟨bm.2,fun z bz zm=>bz.not_ge
      (S.le_max' z ((Set.Finite.mem_toFinset F).mpr ⟨bm.1.trans bz.le,zm⟩))⟩
    exact (ih _ bm.2 bm.1 (F.subset fun _ h=>⟨h.1,h.2.trans bm.2⟩)).next K

/-- With a nonfinite tail, the finite-response obstruction rules
out every marked proper motion at the exact greatest reach. -/
theorem swept_nonfinite_top_fixed (ju : j<u) (ml : m≤l)
    (Fj : FixedBelow d j δ) (H : SweptPrefix d t δ j u)
    (Prior : ∀ a,j≤a→a<u→ShortPin a)
    (Top : IsGreatest {z | Reach u z} m)
    {w h : Ω} (uw : u<w) (Q : DirectPin u w h) (K : w⋖h) (hm : h≤m)
    (N : ¬FiniteLayer w m)
    {n i : ℕ} {x y : ℕ→Ω} (e : E n x y) (V : y n<δ) (s : i<n)
    (Md : Marked (Response n x y E E) (y n) d d)
    (ux : u≤x i) (roof : y n=m) : x i=y i := by
  classical
  have hm' : h<m := hm.lt_of_ne fun eq=>N (eq ▸ ((FiniteLayer.base w).next K))
  have wm := K.le.trans hm
  have ym : y i<m := (e.shape.right _ _ s le_rfl).trans_eq roof
  rcases le_or_gt w (x i) with wx|xw
  · exact swept_postpivot_fixed hreg B U L Xmax ju ml Fj H Prior Top uw K Q
      e V s Md wx ym (hm'.trans_eq roof.symm)
  rcases lt_or_ge (y i) w with yw|wy
  · exact swept_inside_pocket_high_fixed hreg B U L ju Fj H Top.1 ml uw wm K Q
      e V s Md ux yw (wm.trans_eq roof.symm)
  exact (N (finiteLayer_of_finite_Ico wm (swept_top_cross_finite hreg B U L Xmax
    ju ml Fj H Prior Top uw Q K hm' e V s Md ux xw wy roof))).elim

/-- If the tail is not finite, the component has no top movement,
and full absorption remains valid (not merely native absorption). -/
theorem swept_absorb_nonfinite (ju : j<u) (ml : m≤l)
    (Fj : FixedBelow d j δ) (H : AnchoredPrefix d t δ j u)
    (Prior : ∀ a,j≤a→a<u→ShortPin a)
    (Top : IsGreatest {z | Reach u z} m)
    {w h : Ω} (uw : u<w) (Q : DirectPin u w h) (K : w⋖h) (hm : h≤m)
    (N : ¬FiniteLayer w m) : AnchoredPiece d t δ j u m := by
  have A := swept_absorb_native hreg B U L Xmax ju ml Fj H Prior Top uw K Q hm
  refine ⟨⟨⟨A.low,A.bound,A.top,?_⟩,A.fixedAbove⟩,A.cofinal,A.anchor⟩
  intro n i x y e V Md s ux move
  rcases V.eq_or_lt with eq|lt
  · exact (move.ne (swept_nonfinite_top_fixed hreg B U L Xmax ju ml Fj H.swept Prior Top uw Q
      K hm N e (V.trans_lt (A.bound.trans_lt U.base.bound)) s Md ux eq)).elim
  exact horizon_marked_immediate hreg B U L ju H.swept Top.1 ml e lt s Md ux move

/-- Greatest reach is a successor for every such new pinned root.
A limit top would force a nonfinite tail and hence a flat top,
which reaches its successor, contradicting greatest reach. -/
theorem swept_top_is_step (ju : j<u) (ml : m≤l)
    (Fj : FixedBelow d j δ) (H : SweptPrefix d t δ j u)
    (Prior : ∀ a,j≤a→a<u→ShortPin a)
    (Top : IsGreatest {z | Reach u z} m)
    {w h : Ω} (uw : u<w) (Q : DirectPin u w h) (K : w⋖h) (hm : h≤m) : Step m := by
  classical
  haveI : NoMaxOrder Ω := hreg.noMaxOrder
  by_contra Nm
  have wm := K.lt.trans_le hm
  have N : ¬FiniteLayer w m := fun F=>Nm (step_of_finiteLayer_lt F wm)
  have mt := ml.trans B.top.bound
  have F : FlatRoof d m := by
    intro n x y e X Y i s g a ha
    have V := Y.trans_lt (mt.trans_lt U.base.bound)
    have it := ((e.shape.right _ _ s le_rfl).trans_eq Y).le.trans mt
    have Md : Marked (Response n x y E E) (y n) d d := by
      by_contra M
      exact Nm ⟨_,Y ▸ U.immediate hreg (QuietObstruction.exceptional hreg U e V s g it M).motion⟩
    rcases ha.eq_or_lt with rfl|ha
    · exact X.trans Y.symm
    rcases le_or_gt (x a) d with dx|dx
    · have R := (U.limit.reach hreg U.lt.le).2.lower g it
      exact (RowGuard.base U e V s g it R Md).2 a ha.le dx
    rcases le_or_gt u (x a) with ux|xu
    · exact swept_nonfinite_top_fixed hreg B U L Xmax ju ml Fj H Prior Top uw Q K hm
        N e V ha Md ux Y
    exact (swept_fixed_at_cut ju.le Fj H) e V ((reach_le Top.1).trans_eq Y.symm) Md ha dx.le xu
  obtain ⟨k,C⟩ := exists_covBy_of_noMaxOrder m
  have dm : d<m := (B.below.low.trans (B.roof.above.trans (B.roof.roof_lt.trans
    (L.lt.trans ju)))).trans (uw.trans wm)
  have Rdm := (U.limit.reach hreg U.lt.le).2.lower dm.le mt
  have Rmk := (next_iff C).mpr (F.recurrent_of_limit dm Rdm Nm)
  exact C.lt.not_ge (Top.2 (reach_trans Top.1 Rmk))
#print axioms finiteLayer_of_finite_Ico
#print axioms swept_nonfinite_top_fixed
#print axioms swept_absorb_nonfinite
#print axioms swept_top_is_step
end LogicUnity.CrossRepo.DotEClosureTerminalSweep
