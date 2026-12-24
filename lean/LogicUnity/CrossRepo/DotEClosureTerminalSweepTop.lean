import LogicUnity.CrossRepo.DotEClosureTerminalSweepTail
import LogicUnity.CrossRepo.DotEClosureTerminalSweepCrossAny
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

/-- Any high internal motion can be lowered to its actual greatest
reachable roof. The finite block at a prior reaching root stamps the
roof even though the motion need not originate at the pivot. -/
theorem swept_high_to_top (ju : j<u) (ml : m≤l)
    (Fj : FixedBelow d j δ) (H : AnchoredPrefix d t δ j u)
    (C : ReachCofinal u u) (Top : IsGreatest {z | Reach u z} m)
    {n i : ℕ} {x y : ℕ→Ω} (e : E n x y) (V : y n<δ) (s : i<n)
    (Md : Marked (Response n x y E E) (y n) d d)
    (ux : u≤x i) (xm : x i≤m) (move : x i<y i) (far : m<y n) :
    y i<m ∧ Motion d m (x i) (y i) := by
  classical
  have um := reach_le Top.1
  have du : d<u := B.below.low.trans (B.roof.above.trans
    (B.roof.roof_lt.trans (L.lt.trans ju)))
  obtain ⟨yl,Z⟩:=horizon_fixThrough hreg B U L ju H.swept Top.1 ml e V s Md ux xm move
  have ym : y i≤m := le_of_not_gt fun my=>
    swept_horizon_no_cross hreg B U L Xmax ju ml Fj H C Top e V s Md ux xm my
  have Ruy := (show Reach u m from Top.1).lower (ux.trans move.le) ym
  obtain ⟨b,jb,bu,TopB,Blk⟩:=swept_horizon_anchor hreg B U L Xmax ju
    (ml.trans B.top.bound) H C Top
  have Ub : Uncovered d t δ j u b := by
    rintro ⟨a,c',ab,bc,cu,S⟩
    exact (cu.trans_le um).not_ge
      (S.top.2 (reach_trans ((show Reach a c' from S.top.1).lower ab bc) TopB.1))
  have Nb := no_step_of_reach TopB.1 (bu.trans_le um)
  have Rb : RowGuard d b t δ := by
    rcases H b jb.le bu with C'|⟨_,G,_⟩
    · exact (Ub C').elim
    exact G Nb
  have Mb := (Rb e V s (bu.le.trans (ux.trans move.le))
    (ym.trans (ml.trans B.top.bound)) ((show Reach b m from TopB.1).lower (bu.le.trans (ux.trans move.le)) ym) Md).1
  obtain ⟨A,LA,WA⟩:=Blk
  obtain ⟨P,LP,WP⟩:=Mb
  have yyn := e.shape.right _ _ s le_rfl
  have Low₀ : ∀ z∈({d,b,m,y i}∪(A∪P) : Finset Ω),z<y n := by
    intro z hz
    simp only [Finset.mem_union,Finset.mem_insert,Finset.mem_singleton] at hz
    rcases hz with (rfl|rfl|rfl|rfl)|hz|hz
    exacts [du.trans (um.trans_lt far),(bu.trans_le um).trans far,far,yyn,
      (LA _ hz).trans_lt far,LP _ hz]
  have ym' : y i<m := by
    by_contra! my
    let G : Finset Ω := {d,b,m,y i}∪(A∪P)
    obtain ⟨f,Resp,X⟩:=Z G Low₀
    have PC : PosCopy (x n) d G f := ⟨Resp.mono,fun _ hz g=>X _ hz g.le,Resp.bound,Resp.keep⟩
    have fd := X d (by simp [G]) le_rfl
    have fb := WP _ _ Resp (fun _ hz=>by simp [G,hz])
    have fm := WA G (fun _ hz=>by simp [G,hz]) _ _ PC fd fb
    have eq := ym.antisymm my
    have fy := Resp.pin _ s.le (show y i∈G by simp [G])
    exact (move.trans_eq eq).not_ge (fm.trans_eq ((congrArg f eq).symm.trans fy))
  have Mu : Marked (Response n x y E E) (y n) u u := by
    rcases swept_cofinal_row hreg B U L ju (um.trans (ml.trans B.top.bound)) H.swept.ready
      C e V s (ux.trans move.le) (ym.trans (ml.trans B.top.bound)) Ruy Md with R|⟨K,_,_⟩
    · exact R.1
    exact (K.2 ym' far).elim
  obtain ⟨S,LS,WS⟩:=Mu
  refine ⟨ym',move,unfold_E.mpr ⟨trip_shape (du.trans_le ux) move.le ym',?_⟩⟩
  intro F LF
  let G : Finset Ω := ({d,b,m,y i}∪(A∪P))∪({u}∪(S∪F))
  have I : F⊆G := by intro z hz; simp [G,hz]
  obtain ⟨f,Resp,X⟩:=Z G (by
    intro z hz
    simp only [G,Finset.mem_union] at hz
    rcases hz with h|h|h|h
    · exact Low₀ _ (by simpa only [Finset.mem_union] using h)
    · have eq : z=u := Finset.mem_singleton.mp h
      exact eq ▸ um.trans_lt far
    · exact LS _ h
    exact (LF _ h).trans far)
  have PC : PosCopy (x n) d G f := ⟨Resp.mono,fun _ hz g=>X _ hz g.le,Resp.bound,Resp.keep⟩
  have fd := X d (by simp [G]) le_rfl
  have fb := WP _ _ Resp (fun _ hz=>by simp [G,hz])
  have fm := WA G (fun _ hz=>by simp [G,hz]) _ _ PC fd fb
  have fu := WS _ _ Resp (fun _ hz=>by simp [G,hz])
  have uG : u∈G := by simp [G]
  have mG : m∈G := by simp [G]
  have yG : y i∈G := by simp [G]
  have fy := Resp.pin _ s.le yG
  have fux : f u≤x i := by
    rcases (ux.trans move.le).eq_or_lt with eq|lt
    · exact (congrArg f eq).le.trans_eq fy
    exact (Resp.mono _ uG _ yG lt).le.trans_eq fy
  have Rf : Reach (f u) (f m) := PC.keep 0 _ _ Top.1 (fun _ _=>⟨uG,mG⟩)
  have feq : f m=m := (Top.2 (reach_trans ((show Reach u m from Top.1).lower fu (fux.trans xm)) Rf)).antisymm fm
  refine ⟨f,fun a ha b hb h=>Resp.mono a (I ha) b (I hb) h,
    fun a ha h=>X a (I ha) h.le,?_,fun a ha=>(Resp.mono a (I ha) m mG (LF _ ha)).trans_eq feq,
    fun k a b h v=>Resp.keep k a b h (fun w z=>let Q:=v w z;⟨I Q.1,I Q.2⟩)⟩
  intro a h ha
  interval_cases a
  · exact X d (I ha) le_rfl
  · exact fy
  exact (lt_irrefl _ (LF _ ha)).elim
#print axioms swept_high_to_top
end LogicUnity.CrossRepo.DotEClosureTerminalSweep
