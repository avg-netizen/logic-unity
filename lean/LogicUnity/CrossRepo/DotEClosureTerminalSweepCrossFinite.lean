import LogicUnity.CrossRepo.DotEClosureTerminalSweepNative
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
include hreg B U L Xmax
open DotJointPinsReachLimitPlanPinnedFix DotJointPinsReachLimitAllOriginFloor
open DotJointPinsReachLimitGeometryOriginCap DotJointPinsReachLimitHighTopRespond
variable {m : Ω}

/-- All proper interior pin roots inherit ShortPin from the old
prefix. A nonstep reached inside the pocket has its successor still
strictly below the outer greatest reach. -/
theorem swept_interior_shortPin (ju : j<u) (Fj : FixedBelow d j δ)
    (H : SweptPrefix d t δ j u) (Prior : ∀ a,j≤a→a<u→ShortPin a)
    (R_u : Reach u m) (ml : m≤l)
    {w h z : Ω} (uw : u<w) (wm : w<m)
    (Q : DirectPin u w h) (uz : u<z) (zw : z<w) : ShortPin z := by
  classical
  haveI : NoMaxOrder Ω := hreg.noMaxOrder
  have Par := (swept_single_pin hreg ju H).parent hreg Q uw
  intro v k y P zv R vy
  by_contra Ny
  have yw : y<w := lt_of_not_ge fun wy=>Par.gap _ uz zw (R.lower zw.le wy)
  obtain ⟨k',K⟩:=exists_covBy_of_noMaxOrder v
  obtain ⟨y',Y⟩:=exists_covBy_of_noMaxOrder y
  have ky := le_of_not_gt (K.2 vy)
  have y'w := le_of_not_gt (Y.2 yw)
  have P' := P.pull (reach_refl _) zv K
  have uy := uz.le.trans (zv.le.trans vy.le)
  have dy : d<y := (B.below.low.trans (B.roof.above.trans (B.roof.roof_lt.trans
    (L.lt.trans ju)))).trans_le uy
  have Rdy := (U.limit.reach hreg U.lt.le).2.lower dy.le (yw.le.trans (wm.le.trans (ml.trans B.top.bound)))
  have Ry' := (next_iff Y).mpr ((horizon_flat_below hreg B U L ju Fj H R_u ml uy
    (yw.trans wm) Ny).recurrent_of_limit dy Rdy Ny)
  let F : Finset Ω := {j,z,v,k',y,y'}
  obtain ⟨f,E⟩:=R_u.respond F (by
    intro a ha
    simp only [F,Finset.mem_insert,Finset.mem_singleton] at ha
    rcases ha with rfl|rfl|rfl|rfl|rfl|rfl
    exacts [ju.trans (uw.trans wm),zw.trans wm,vy.trans (yw.trans wm),
      ky.trans_lt (yw.trans wm),yw.trans wm,y'w.trans_lt wm])
  let PC : PosCopy u u F f := ⟨E.mono,E.fix,E.bound,E.keep⟩
  have fj := E.fix j (by simp [F]) ju
  have jf := fj.symm.trans_lt (E.mono _ (by simp [F]) _ (by simp [F]) (ju.trans uz))
  have fu := E.bound z (by simp [F])
  have T := P'.map PC (by simp [F]) (by simp [F]) (by simp [F])
  have R' : Reach (f z) (f y) := PC.keep 0 _ _ R (fun _ _=>⟨by simp [F],by simp [F]⟩)
  have R'' : Reach (f y) (f y') := PC.keep 0 _ _ Ry' (fun _ _=>⟨by simp [F],by simp [F]⟩)
  have Nf := no_step_of_reach R'' (E.mono _ (by simp [F]) _ (by simp [F]) Y.lt)
  exact Nf (Prior _ jf.le fu T (E.mono _ (by simp [F]) _ (by simp [F]) zv) R'
    (E.mono _ (by simp [F]) _ (by simp [F]) vy))

/-- Any crossing of the pivot at the exact top forces the ENTIRE
tail from the pivot to the top to be finite. Uniformity comes from
the least possible inner pin origin reaching the fixed input,
not from a bounded number of candidate roots. -/
theorem swept_top_cross_finite (ju : j<u) (ml : m≤l)
    (Fj : FixedBelow d j δ) (H : SweptPrefix d t δ j u)
    (Prior : ∀ a,j≤a→a<u→ShortPin a)
    (Top : IsGreatest {z | Reach u z} m)
    {w h : Ω} (uw : u<w) (Q : DirectPin u w h) (K : w⋖h) (hm : h<m)
    {n i : ℕ} {x y : ℕ→Ω} (e : E n x y) (V : y n<δ) (s : i<n)
    (Md : Marked (Response n x y E E) (y n) d d)
    (ux : u≤x i) (xw : x i<w) (wy : w≤y i) (roof : y n=m) :
    (Set.Ico w m).Finite := by
  classical
  have wm := K.lt.trans hm
  have move := xw.trans_le wy
  have xm := xw.le.trans wm.le
  have ym : y i<m := (e.shape.right _ _ s le_rfl).trans_eq roof
  obtain ⟨_,Z⟩:=horizon_fixThrough hreg B U L ju H Top.1 ml e V s Md ux xm move
  have Ruy := (show Reach u m from Top.1).lower (ux.trans move.le) ym.le
  have mt := ml.trans B.top.bound
  have um := reach_le Top.1
  have Single := swept_single_pin hreg ju H
  have Par := Single.parent hreg Q uw
  have Mu : Marked (Response n x y E E) (y n) u u := by
    rcases swept_cofinal_row hreg B U L ju (um.trans mt) H.ready (Q.cofinal uw)
      e V s (ux.trans move.le) (ym.le.trans mt) Ruy Md with A|⟨K',uy,P⟩
    · exact A.1
    have eq := Single P uy Q uw
    exact (K'.2 (eq.symm ▸ K.lt) (hm.trans_eq roof.symm)).elim
  obtain ⟨S,LS,WS⟩:=Mu
  let Cand : Set Ω := {p | u<p ∧ p<w ∧ ∃ v k, p<v ∧ v≤x i ∧ DirectPin p v k ∧ Reach p (x i)}
  have reply (F : Finset Ω) (LF : ∀ z∈F,z<m) :
      ∃ G f,F⊆G ∧ Response n x y E E G f ∧ f u∈Cand ∧
        ∀ z∈F,w≤z→Reach (f u) (f z) ∧ f w≤f z ∧
          ∃ k, DirectPin (f u) (f w) k ∧ f u<f w ∧ f w≤x i := by
    let G : Finset Ω := {u,w,h,y i}∪(S∪F)
    have I : F⊆G := by intro z hz; simp [G,hz]
    obtain ⟨f,P,_⟩:=Z G (by
      intro z hz
      simp only [G,Finset.mem_union,Finset.mem_insert,Finset.mem_singleton] at hz
      rcases hz with (rfl|rfl|rfl|rfl)|hz|hz
      exacts [(uw.trans wm).trans_eq roof.symm,wm.trans_eq roof.symm,hm.trans_eq roof.symm,
        e.shape.right _ _ s le_rfl,LS _ hz,(LF _ hz).trans_eq roof.symm])
    have uG : u∈G := by simp [G]
    have wG : w∈G := by simp [G]
    have hG : h∈G := by simp [G]
    have yG : y i∈G := by simp [G]
    let PC : PosCopy (x n) (x 0) G f := ⟨P.mono,P.fix,P.bound,P.keep⟩
    have fu := WS _ _ P (fun _ hz=>by simp [G,hz])
    have fy := P.pin _ s.le yG
    have fw : f w≤x i := (wy.eq_or_lt.elim (fun z=>(congrArg f z).le)
      (fun z=>(P.mono _ wG _ yG z).le)).trans_eq fy
    have fuw := P.mono _ uG _ wG uw
    have Q' := Q.map PC uG wG hG
    have ufu : u<f u := fu.lt_of_ne fun eq=>by
      rw [←eq] at Q' fuw
      exact (fw.trans_lt xw).ne (Single Q' fuw Q uw)
    have Rs : Reach (f u) (x i) := fy ▸ (PC.keep 0 _ _ Ruy (fun _ _=>⟨uG,yG⟩))
    refine ⟨G,f,I,P,⟨ufu,fuw.trans (fw.trans_lt xw),f w,f h,fuw,fw,Q',Rs⟩,?_⟩
    intro z hz wz
    refine ⟨PC.keep 0 _ _ ((show Reach u m from Top.1).lower (uw.le.trans wz) (LF _ hz).le)
      (fun _ _=>⟨uG,I hz⟩),?_,f h,Q',fuw,fw⟩
    exact wz.eq_or_lt.elim (fun z=>(congrArg f z).le) (fun l=>(P.mono _ wG _ (I hz) l).le)
  obtain ⟨G₀,f₀,_,_,C₀,_⟩:=reply ∅ (by simp)
  obtain ⟨p,Hp,Min⟩:=(@wellFounded_lt Ω _ _).has_min Cand ⟨f₀ u,C₀⟩
  obtain ⟨up,pw,v,k,pv,vs,P,Rps⟩:=Hp
  have Cp := P.cofinal pv
  have dp : d<p := (B.below.low.trans (B.roof.above.trans (B.roof.roof_lt.trans
    (L.lt.trans ju)))).trans up
  obtain ⟨a,m',HS,mt'⟩:=Cp.shared U dp (pw.le.trans (wm.le.trans mt))
  have Rpm := HS.closed hreg Cp
  have TopP : IsGreatest {z | Reach p z} m' :=
    ⟨Rpm,fun _ R=>HS.top.2 (reach_trans HS.to_limit R)⟩
  have sm := TopP.2 Rps
  have Before : ∀ p',u<p'→p'<w→ShortPin p' := fun p' g k=>
    swept_interior_shortPin hreg B U L Xmax ju Fj H Prior Top.1 ml uw wm Q g k
  obtain ⟨b,bs,Nb,Fbs⟩:=exists_nonstep_base_of_finiteLayer (x i)
  have base_le {p' v' k' : Ω} (up' : u<p') (p'w : p'<w) (pv' : p'<v')
      (v's : v'≤x i) (P' : DirectPin p' v' k') (R : Reach p' (x i)) : b≤v' := by
    by_contra! vb
    exact Nb (Before _ up' p'w P' pv' (R.lower (pv'.le.trans vb.le) bs) vb)
  have bv := base_le up pw pv vs P Rps
  let A : Set Ω := Set.Icc b (x i) ∪ Set.Icc v m'
  have FinA : A.Finite := by
    obtain ⟨a,F⟩:=Fbs
    obtain ⟨c,G⟩:=(Before _ up pw).finite P pv Rpm (vs.trans sm)
    exact (finite_interval F).union (finite_interval G)
  by_contra Inf
  obtain ⟨F,Inc,Card⟩ := (show (Set.Ico w m).Infinite from Inf).exists_subset_card_eq
    (FinA.toFinset.card+1)
  have LF (z) (hz : z∈F) : z<m := (Inc hz).2
  obtain ⟨G,f,I,Resp,Cf,T⟩:=reply F LF
  rcases Cf with ⟨ufu,fuw,v',k',pv',vs',P',Rs⟩
  have pp' : p≤f u := le_of_not_gt fun h=>Min _ ⟨ufu,fuw,v',k',pv',vs',P',Rs⟩ h
  have Rpp := Rps.lower pp' (pv'.le.trans vs')
  have Inc' : F.image f⊆FinA.toFinset := by
    intro z hz
    obtain ⟨a,ha,rfl⟩:=Finset.mem_image.mp hz
    obtain ⟨Ra,fa,kh,Q',pfw,fws⟩:=T a ha (Inc ha).1
    have fwm : f a≤m' := TopP.2 (reach_trans Rpp Ra)
    have bfw := base_le ufu fuw pfw fws Q' Rs
    apply (Set.Finite.mem_toFinset FinA).mpr
    rcases le_or_gt (f a) (x i) with hs|hs
    · exact .inl ⟨bfw.trans fa,hs⟩
    exact .inr ⟨vs.trans hs.le,fwm⟩
  have Inj : Set.InjOn f ↑F := by
    intro a ha b hb eq
    rcases lt_trichotomy a b with l|rfl|l
    · exact ((Resp.mono _ (I ha) _ (I hb) l).ne eq).elim
    · rfl
    exact ((Resp.mono _ (I hb) _ (I ha) l).ne eq.symm).elim
  have Count := Finset.card_le_card Inc'
  rw [Finset.card_image_of_injOn Inj,Card] at Count
  omega
#print axioms swept_interior_shortPin
#print axioms swept_top_cross_finite
end LogicUnity.CrossRepo.DotEClosureTerminalSweep
