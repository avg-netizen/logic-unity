import LogicUnity.CrossRepo.DotJointPinsAccumulationFrameLimit
import LogicUnity.CrossRepo.DotJointPinsAccumulationEqualHorizon

namespace LogicUnity.CrossRepo.DotJointPinsAccumulationFrameShield

open JointPins JointPinsCoreLocation JointPinsClosure SubtleOmega
open JointPinsClosureStuckLimit (QuietObstruction)
open JointPinsSlideDemandAndPrefixBridge (exists_covBy_of_noMaxOrder)
open JointPinsCoreHardWalls (reach_trans reach_le)
open DotJointPinsReachLimitGeometryWindow
open DotJointPinsAccumulationPocketBelow DotJointPinsAccumulationRelativeThrough
open DotJointPinsAccumulationPlainFrame DotJointPinsAccumulationPlainFrameGeometry
open DotJointPinsAccumulationFrameRestore DotJointPinsAccumulationNestedGlue
open DotJointPinsAccumulationGlue DotJointPinsAccumulationEndpointTest
open DotJointPinsAccumulationHorizon

universe u
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω]
variable (hreg : OmegaRegular Ω)
local notation "o" => botElem hreg
variable {q d t δ r s h l : Ω}

def FrameStops (d r h : Ω) : Prop :=
  ∀ ⦃v j k⦄, r ≤ v → v ≤ h → h < j → j < k → ChainStop d r v k

structure FrameShield (d r h t δ : Ω) : Prop where
  fixed : HorizonFixed d r h δ
  stops : h < t → FrameStops d r h

/-- Half-open horizon coverage implies a full relative shield. At an
endpoint the only new exact image to exclude is the horizon itself. -/
theorem frame_shield_of_cover (U : QuietObstruction q d t δ) (dr : d < r)
    {p : Ω} (G : SourceGeometry (o) d p r t δ h)
    (P : PocketBelow d r h h δ) (Outer : OutsideGuard d r h δ)
    (A₀ : PlainAnchor d r t δ) (Pr : PlainPrior d r t δ) (Mr : AnyMotion (o) d r) :
    FrameShield d r h t δ := by
  classical
  haveI : NoMaxOrder Ω := hreg.noMaxOrder
  have Stop : h < t → FrameStops d r h := by
    intro ht v j k rv vh hj jk
    rcases vh.eq_or_lt with E | vh
    · subst v
      obtain ⟨u,K⟩ := exists_covBy_of_noMaxOrder h
      have ut := le_of_not_gt (K.2 ht)
      have uk := (le_of_not_gt (K.2 hj)).trans_lt jk
      obtain ⟨A,AL,AT⟩ := no_lift_plain_top hreg U dr G K.lt ut uk
      refine ⟨A,AL,?_⟩
      intro F b f I Q R
      by_contra! rf
      have Fh := (reach_le R).eq_or_lt.resolve_right fun fh =>
        (lt_irrefl h) (P.closed rf fh R)
      exact AT I Q Fh
    exact P.stop rv vh hj.le (.inl jk)
  refine ⟨?_,Stop⟩
  intro n i x y e V hy Md si rx xh
  rcases xh.eq_or_lt with E | X
  · have yt := U.base.proper _ _ _ e V _ si (U.limit.1.le.trans (dr.le.trans rx)) (xh.trans G.bound)
    rcases G.bound.eq_or_lt with H | ht
    · exact (e.shape.le _ si.le).antisymm (yt.trans_eq (E.trans H).symm)
    refine (e.shape.le _ si.le).eq_or_lt.resolve_right fun M => ?_
    have Y := E.symm.trans_lt M
    have Fix : FixThrough d n x y := by
      by_contra N
      obtain ⟨A,AL,AT⟩ := Stop ht rx xh Y (e.shape.right _ _ si le_rfl)
      obtain ⟨u,K⟩ := exists_covBy_of_noMaxOrder r
      have uh := le_of_not_gt (K.2 G.longer)
      have D := QuietObstruction.direct hreg U (Mr.choose_spec.trim K) (uh.trans G.bound)
      have yY := e.shape.right _ _ si le_rfl
      let F := {d,r,u,y i} ∪ A
      obtain ⟨f,_,Q,df,_,R,Fy⟩ := rising_replies hreg U e V si
        (dr.trans (G.longer.trans Y)) yt Md N F (by
          intro z m
          simp only [F,Finset.mem_union,Finset.mem_insert,Finset.mem_singleton] at m
          rcases m with (rfl | rfl | rfl | rfl) | m
          exacts [dr.trans (G.longer.trans (Y.trans yY)),G.longer.trans (Y.trans yY),
            uh.trans_lt (Y.trans yY),yY,AL _ m])
      have Fdr := AT Finset.subset_union_right Q R
      have A' : PlainAnchor d (f d) t δ := by
        rcases Fdr.eq_or_lt with E' | L
        · exact E'.symm ▸ A₀
        exact Pr _ df L (R.lower L.le rx)
      have Pin := D.map Q (by simp [F]) (by simp [F]) (by simp [F])
      have fr := Q.mono _ (by simp [F]) _ (by simp [F]) dr
      have fh := (Q.mono _ (by simp [F]) _ (by simp [F]) (G.longer.trans Y)).trans_eq (Fy.trans E)
      exact plain_root_has_no_outpin hreg U df A' fr fh G.bound Pin.reach ⟨df,fr,_,Pin⟩
    exact Outer e V si rx xh Y Md Fix
  exact P.fixed e V hy.le Md si rx X

theorem frame_stops_glue (U : QuietObstruction q d t δ) (dr : d < r)
    (P : PocketBelow d r s h δ) (S : SourceGeometry (o) d r s t δ l)
    (PS : RowGuard d s t δ) (Mr : AnyMotion (o) d r)
    (Stop : FrameStops d s l) (lt : l < t) : FrameStops d r l := by
  haveI : NoMaxOrder Ω := hreg.noMaxOrder
  intro v j k rv vl lj jk
  rcases lt_or_ge v s with vs | sv
  · exact P.stop rv vs (S.longer.le.trans lj.le) (.inl jk)
  obtain ⟨u,K⟩ := exists_covBy_of_noMaxOrder l
  have ut := le_of_not_gt (K.2 lt)
  have uk := (le_of_not_gt (K.2 lj)).trans_lt jk
  obtain ⟨A,AL,AT⟩ := no_lift_plain_from_seed hreg U (dr.trans P.low) S PS P.low.le Mr K.lt ut uk
  obtain ⟨B,BL,BT⟩ := Stop sv vl lj jk
  refine ⟨A ∪ B, fun z m => (Finset.mem_union.mp m).elim (AL z) (BL z), ?_⟩
  intro F b f I Q R
  by_contra! rf
  have sf := le_of_not_gt fun fs => sv.not_gt (P.closed rf fs R)
  exact AT (Finset.subset_union_left.trans I) Q
    (le_antisymm (BT (Finset.subset_union_right.trans I) Q R) sf)

theorem frame_shield_glue (U : QuietObstruction q d t δ) (dr : d < r)
    (P : PocketBelow d r s h δ) (S : SourceGeometry (o) d r s t δ l)
    (PS : RowGuard d s t δ) (Mr : AnyMotion (o) d r)
    (Shield : FrameShield d s l t δ) : FrameShield d r l t δ := by
  refine ⟨?_, fun lt => frame_stops_glue hreg U dr P S PS Mr (Shield.stops lt) lt⟩
  intro n i x y e V ly Md si rx xl
  rcases lt_or_ge (x i) s with xs | sx
  · exact P.fixed e V (S.longer.le.trans ly.le) Md si rx xs
  exact Shield.fixed e V ly Md si sx xl

/-- The same child shield is decisive at either a proper or equal horizon.
It is strictly weaker than asking for a full family of nested pockets. -/
theorem child_shield_impossible (U : QuietObstruction q d t δ) (dr : d < r)
    {p : Ω} (G : SourceGeometry (o) d p r t δ h)
    (P : PocketBelow d r s h δ) (S : SourceGeometry (o) d r s t δ l)
    (PS : RowGuard d s t δ) (Mr : AnyMotion (o) d r)
    (Lev : PrefixLevel r l) (lh : l ≤ h)
    (M : ∀ u, PocketBelow d r u h δ → u ≤ s)
    (Bad : ¬FrameShield d r h t δ) : ¬FrameShield d s l t δ := by
  intro H
  have Parent := frame_shield_glue hreg U dr P S PS Mr H
  rcases lh.eq_or_lt with E | L
  · exact Bad (E ▸ Parent)
  have W : PocketThrough d r l h δ := by
    refine ⟨P.low.trans S.longer,L,Lev,?_,Parent.stops (L.trans_le G.bound),Parent.fixed⟩
    intro u z ru ul R
    rcases lt_or_ge u s with us | su
    · exact (P.closed ru us R).le.trans S.longer.le
    exact S.top.2 (reach_trans ((show Reach s l from S.top.1).lower su ul) R)
  haveI : NoMaxOrder Ω := hreg.noMaxOrder
  obtain ⟨k,K⟩ := exists_covBy_of_noMaxOrder l
  exact (S.longer.trans K.lt).not_ge (M _ (PocketBelow.of_through W K))

theorem initial_bad_shield (U : QuietObstruction q d t δ)
    (P : ThinProtectedBelow (o) d r t δ)
    (G : SourceGeometry (o) d d r t δ h) (Mr : AnyMotion (o) d r)
    (Max : ∀ u, ThinProtectedBelow (o) d u t δ → u ≤ r)
    (Lev : PrefixLevel d h) : ¬FrameShield d r h t δ := by
  intro H
  obtain ⟨ht,Ob⟩ := (maximal_horizon_obstruction hreg U P G Max Lev).resolve_left
    (not_not_intro H.fixed)
  apply Ob
  intro v j k rv vh hj jk
  haveI : NoMaxOrder Ω := hreg.noMaxOrder
  obtain ⟨a,A⟩ := exists_covBy_of_noMaxOrder r
  obtain ⟨b,B⟩ := exists_covBy_of_noMaxOrder h
  have bt := le_of_not_gt (B.2 ht)
  have bk := (le_of_not_gt (B.2 hj)).trans_lt jk
  obtain ⟨F,FL,FT⟩ := no_lift_boundary hreg U P G Mr A B.lt bt bk
  obtain ⟨L,LL,LT⟩ := H.stops ht rv vh hj jk
  refine ⟨F ∪ L,fun z m => (Finset.mem_union.mp m).elim (FL z) (LL z),?_⟩
  intro T a f I Q R
  by_contra! df
  exact FT (Finset.subset_union_left.trans I) Q
    (le_antisymm (LT (Finset.subset_union_right.trans I) Q R) (P.source_above rv df R))

#print axioms frame_shield_of_cover
#print axioms frame_shield_glue
#print axioms child_shield_impossible
#print axioms initial_bad_shield
end LogicUnity.CrossRepo.DotJointPinsAccumulationFrameShield
