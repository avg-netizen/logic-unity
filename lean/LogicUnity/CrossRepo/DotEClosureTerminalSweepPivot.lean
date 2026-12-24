import LogicUnity.CrossRepo.DotEClosureTerminalSweepSpine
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
include hreg B U L
open DotJointPinsReachLimitPlanPinnedFix DotJointPinsReachLimitAllOriginFloor
open DotJointPinsReachLimitGeometryOriginCap DotJointPinsReachLimitHighTopRespond
variable {m : Ω}

/-- No relative motion supported at or after the new root can have
roof exactly its strict pin target. Reflection through the actual
pin lands at the old swept CUT, not inside an earlier component. -/
theorem swept_pivot_roof_free (ju : j<u) (Fj : FixedBelow d j δ)
    (H : SweptPrefix d t δ j u) {w h : Ω}
    (uw : u<w) (wl : w≤l) (Q : DirectPin u w h)
    {s z : Ω} (us : u≤s) (N : Motion d w s z) : False := by
  classical
  have dj : d<j := B.below.low.trans (B.roof.above.trans (B.roof.roof_lt.trans L.lt))
  have wh := Q.shape.right 0 1 (by decide) le_rfl
  let F : Finset Ω := {d,j,s,z,w}
  obtain ⟨f,P⟩:=Q.respond F (by
    intro a ha
    simp only [F,Finset.mem_insert,Finset.mem_singleton] at ha
    rcases ha with rfl|rfl|rfl|rfl|rfl
    exacts [dj.trans (ju.trans (uw.trans wh)),ju.trans (uw.trans wh),
      N.1.trans (N.hi.trans wh),N.hi.trans wh,wh])
  let PC : PosCopy h u F f := ⟨P.mono,P.fix,P.bound,P.keep⟩
  have fd := P.fix d (by simp [F]) (dj.trans ju)
  have fj := P.fix j (by simp [F]) ju
  have fw : f w=u := P.pin 0 (by decide) (show w∈F by simp [F])
  have fsj : j<f s := fj.symm.trans_lt (P.mono _ (by simp [F]) _ (by simp [F]) (ju.trans_le us))
  have fsu : f s<u := (P.mono _ (by simp [F]) _ (by simp [F]) (N.1.trans N.hi)).trans_eq fw
  have N' := N.map PC (by simp [F]) (by simp [F]) (by simp [F]) (by simp [F])
  rw [fd,fw] at N'
  have ut := uw.le.trans (wl.trans B.top.bound)
  have V := ut.trans_lt U.base.bound
  have Md := QuietObstruction.anchored hreg U le_rfl N' V (N'.hi.le.trans ut)
  have Fix := swept_fixed_at_cut ju.le Fj H
  exact N'.1.ne (Fix N'.2 V le_rfl Md (i:=1) (by decide) (dj.trans fsj).le fsu)

/-- The entire pre-pivot pocket is fixed when the output remains
inside that pocket and the row roof is at or beyond the pivot.
This allows nested low immediate pins without blocking the argument. -/
theorem swept_inside_pocket_high_fixed (ju : j<u) (Fj : FixedBelow d j δ)
    (H : SweptPrefix d t δ j u) (R_u : Reach u m) (ml : m≤l)
    {w h : Ω} (uw : u<w) (wm : w≤m) (K : w⋖h) (Q : DirectPin u w h)
    {n i : ℕ} {x y : ℕ→Ω} (e : E n x y) (V : y n<δ) (s : i<n)
    (Md : Marked (Response n x y E E) (y n) d d)
    (ux : u≤x i) (yw : y i<w) (wn : w≤y n) : x i=y i := by
  classical
  by_contra ne
  have move := (e.shape.le _ s.le).lt_of_ne ne
  have xm := (move.le.trans yw.le).trans wm
  obtain ⟨_,Z⟩:=horizon_fixThrough hreg B U L ju H R_u ml e V s Md ux xm move
  have du : d<u := B.below.low.trans (B.roof.above.trans (B.roof.roof_lt.trans (L.lt.trans ju)))
  have dx := du.trans_le ux
  have noM : ¬Motion d w (x i) (y i) := fun N=>
    swept_pivot_roof_free hreg B U L ju Fj H uw (wm.trans ml) Q ux N
  rcases wn.eq_or_lt with eq|wn
  · exact noM (eq.symm ▸ Z.relative_motion e s dx move)
  have Single := swept_single_pin hreg ju H
  have Par := Single.parent hreg Q uw
  have Ruy := R_u.lower (ux.trans move.le) (yw.le.trans wm)
  have Mu : Marked (Response n x y E E) (y n) u u := by
    rcases swept_cofinal_row hreg B U L ju ((reach_le R_u).trans (ml.trans B.top.bound))
      H.ready (Q.cofinal uw) e V s (ux.trans move.le) (yw.le.trans (wm.trans (ml.trans B.top.bound)))
      Ruy Md with A|⟨_,uz,P⟩
    · exact A.1
    exact (yw.ne (Single P uz Q uw)).elim
  obtain ⟨S,LS,WS⟩:=Mu
  apply noM
  refine ⟨move,unfold_E.mpr ⟨trip_shape dx move.le yw,?_⟩⟩
  intro F LF
  let G : Finset Ω := {d,u,w,y i}∪(S∪F)∪(if h<y n then {h} else ∅)
  have I : F⊆G := by intro z hz; simp [G,hz]
  have yyn := e.shape.right _ _ s le_rfl
  obtain ⟨f,P,X⟩:=Z G (by
    intro z hz
    simp only [G,Finset.mem_union,Finset.mem_insert,Finset.mem_singleton] at hz
    rcases hz with ((rfl|rfl|rfl|rfl)|r|r)|r
    · exact dx.trans (move.trans yyn)
    · exact uw.trans wn
    · exact wn
    · exact yyn
    · exact LS _ r
    · exact (LF _ r).trans wn
    · split_ifs at r with hn
      · exact (Finset.mem_singleton.mp r) ▸ hn
      exact (Finset.notMem_empty _ r).elim)
  have PC : PosCopy (x n) d G f := ⟨P.mono,fun _ hz g=>X _ hz g.le,P.bound,P.keep⟩
  have uG : u∈G := by simp [G]
  have wG : w∈G := by simp [G]
  have yG : y i∈G := by simp [G]
  have fu := WS _ _ P (fun _ hz=>by simp [G,hz])
  have fy := P.pin _ s.le yG
  have fux : f u≤x i := (P.mono _ uG _ yG (ux.trans_lt move)).le.trans_eq fy
  have fw : f w≤w := by
    rcases le_or_gt (y n) h with nh|hn
    · exact K.le_of_lt ((P.bound _ wG).trans_le ((e.shape.le _ le_rfl).trans nh))
    by_contra! wfw
    have Rf : Reach (f u) (f w) := PC.keep 0 _ _ Q.reach (fun _ _=>⟨uG,wG⟩)
    have fuw := fux.trans_lt (move.trans yw)
    have eq : f u=u := (le_of_not_gt fun g=>Par.gap _ g fuw (Rf.lower fuw.le wfw.le)).antisymm fu
    have hG : h∈G := by simp [G,hn]
    have Q' := Q.map PC uG wG hG
    have strict := P.mono _ uG _ wG uw
    rw [eq] at Q' strict
    exact wfw.ne' (Single Q' strict Q uw)
  refine ⟨f,fun a ha b hb l=>P.mono _ (I ha) _ (I hb) l,fun a ha l=>X _ (I ha) l.le,?_,
    fun a ha=>(P.mono _ (I ha) _ wG (LF _ ha)).trans_le fw,
    fun k a b e g=>P.keep _ _ _ e (fun m r=>⟨I (g _ r).1,I (g _ r).2⟩)⟩
  intro a r ha
  interval_cases a
  · exact X _ (I ha) le_rfl
  · exact fy
  exact (lt_irrefl _ (LF _ ha)).elim
#print axioms swept_pivot_roof_free
#print axioms swept_inside_pocket_high_fixed
end LogicUnity.CrossRepo.DotEClosureTerminalSweep
