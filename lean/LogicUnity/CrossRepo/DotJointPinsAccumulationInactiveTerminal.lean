import LogicUnity.CrossRepo.DotJointPinsAccumulationSafeRootRestore
namespace LogicUnity.CrossRepo.DotJointPinsAccumulationInactiveTerminal
open JointPins JointPinsCoreLocation JointPinsClosure SubtleOmega
open JointPinsClosureStuckLimit (QuietObstruction)
open JointPinsSlideDemandAndPrefixBridge (exists_covBy_of_noMaxOrder)
open JointPinsCoreHardWalls (reach_le)
open JointPinsSlidingDichotomy (PosCopy)
open JointPinsRoom (Age)
open DotJointPinsReachLimitGeometryWindow
open DotJointPinsAccumulationPocketBelow DotJointPinsAccumulationRelativeBoundary
open DotJointPinsAccumulationRelativeThrough DotJointPinsAccumulationSafeRootRestore
open DotJointPinsAccumulationGlue DotJointPinsAccumulationEndpointTest
open DotJointPinsAccumulationInactiveComponent DotJointPinsAccumulationHorizon
universe u
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω]
variable (hreg : OmegaRegular Ω)
local notation "o" => botElem hreg
variable {q d t δ r s h l : Ω}

theorem inactive_below_top_impossible (U : QuietObstruction q d t δ)
    (J : LeastObstructionBound δ)
    (PB : ThinProtectedBelow (o) d r t δ) (G : SourceGeometry (o) d d r t δ h)
    (P : PocketBelow d r s h δ) (S : SourceGeometry (o) d r s t δ h)
    (N : ¬AnyMotion (o) d s) (ht : h < t) (Mr : AnyMotion (o) d r)
    (Lev : PrefixLevel d h) (Max : ∀ u, ThinProtectedBelow (o) d u t δ → u ≤ r) : False := by
  classical
  haveI : NoMaxOrder Ω := hreg.noMaxOrder
  obtain ⟨r', Kr⟩ := exists_covBy_of_noMaxOrder r
  obtain ⟨j, Jj⟩ := exists_covBy_of_noMaxOrder h
  have jt := le_of_not_gt (Jj.2 ht)
  have Stop : HorizonStops d r h := by
    intro v j' k rv vh hj' jk
    obtain ⟨A, AL, AT⟩ := inactive_component_stops hreg U PB P S N ht rv vh hj' jk
    have j'k := (le_of_not_gt (Jj.2 hj')).trans_lt jk
    obtain ⟨B, BL, BT⟩ := no_lift_boundary hreg U PB G Mr Kr Jj.lt jt j'k
    refine ⟨A ∪ B,fun z m => (Finset.mem_union.mp m).elim (AL z) (BL z),?_⟩
    intro F a f I Q R
    by_contra! df
    have E := le_antisymm (AT (Finset.subset_union_left.trans I) Q R) (PB.source_above rv df R)
    exact BT (Finset.subset_union_right.trans I) Q E
  have HFix : HorizonFixed d r h δ := by
    intro n i x y e V hy Md si rx xh
    rcases lt_or_ge (x i) s with xs | sx
    · exact P.fixed e V (S.longer.le.trans hy.le) Md si rx xs
    rcases le_or_gt (y i) h with Y | Y
    · exact inactive_component_quiet hreg U J PB P S N ht e V si sx Y hy
    exfalso
    have yY := e.shape.right _ _ si le_rfl
    have yt := U.base.proper _ _ _ e V _ si (U.limit.1.le.trans (PB.low.le.trans rx)) (xh.trans G.bound)
    have F : FixThrough d n x y := by
      by_contra NF
      obtain ⟨A, AL, AT⟩ := Stop rx xh Y yY
      obtain ⟨f, _, C, dF, _, R, _⟩ :=
        rising_replies hreg U e V si (PB.low.trans (G.longer.trans Y)) yt Md NF A AL
      exact dF.not_ge (AT (Finset.Subset.refl _) C R)
    obtain ⟨A, AL, AT⟩ := Lev
    let T := {h,y i} ∪ A
    obtain ⟨f,C,Z⟩ := F T (by
      intro z m
      simp only [T, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at m
      rcases m with (rfl | rfl) | m
      exacts [hy,yY,(AL _ m).trans_lt hy])
    have Q : PosCopy (x n) d T f := ⟨C.mono,fun _ m z => Z _ m z.le,C.bound,C.keep⟩
    have Fh := AT T Finset.subset_union_right _ _ _ Q Z
    exact xh.not_gt (Fh.trans_lt ((Q.mono _ (by simp [T]) _ (by simp [T]) Y).trans_eq
      (C.pin _ si.le (by simp [T]))))
  exact ((maximal_horizon_obstruction hreg U PB G Max Lev).resolve_left (not_not_intro HFix)).2 Stop

theorem inactive_at_top_path (U : QuietObstruction q d t δ)
    (J : LeastObstructionBound δ)
    (PB : ThinProtectedBelow (o) d r t δ) (G : SourceGeometry (o) d d r t δ t)
    (P : PocketBelow d r s t δ) (S : SourceGeometry (o) d r s t δ t)
    (N : ¬AnyMotion (o) d s) (Mr : AnyMotion (o) d r) : PathSuccess (o) q d t δ := by
  obtain ⟨a,w,D,A,R⟩ := PathBlock.of_quiet hreg U
  have ra := D.last.greatest _ G.top.1 Mr
  have ar : a ≤ r := le_of_not_gt fun RR => by
    rcases lt_or_ge a s with as | sa
    · exact (P.closed RR as D.last.reaches).not_ge P.bound
    have Rs := (show Reach s t from S.top.1).lower sa (reach_le D.last.reaches)
    exact N ((ChainActive.before hreg (.inr (D.last.moves (PB.low.trans RR))) Rs
      (PB.low.le.trans P.low.le)).resolve_left (PB.low.trans P.low).ne')
  have ar' := le_antisymm ar ra
  subst a
  have sw : s ≤ w := le_of_not_gt fun ws => (P.closed A.lt ws R).not_ge P.bound
  have ws : w ≤ s := le_of_not_gt fun sw' =>
    A.gap _ P.low sw' ((show Reach s t from S.top.1).lower sw'.le (reach_le R))
  have Eq := le_antisymm ws sw
  subst w
  have Row := relative_cut_plain hreg U PB G P S.longer
  have Reg := Row.full hreg U J (PB.low.trans P.low) N S.longer S.top.1
  refine ⟨r,s,D,A.lt,A.gap,Reg,?_⟩
  intro n x y e Roof i si qx
  have ry := (e.shape.right _ _ si le_rfl).trans_eq Roof
  have V := Roof.trans_lt (S.longer.trans U.base.bound)
  rcases lt_or_ge (x i) d with xd | dx
  · exact U.quiet _ _ _ e (PB.low.le.trans (P.low.le.trans Roof.ge)) V _ si qx xd
  have Md : Marked (Response n x y E E) (y n) d d := by
    by_contra M
    have T := QuietObstruction.exceptional hreg U e V si (dx.trans (e.shape.le _ si.le))
      (ry.le.trans S.longer.le) M
    exact S.nonstep ⟨_, Roof ▸ U.immediate hreg T.motion⟩
  have xs := (e.shape.le _ si.le).trans_lt ry
  rcases lt_or_ge (x i) r with xr | rx
  · exact PB.fixed e V (P.low.le.trans Roof.ge) Md si dx xr
  exact P.fixed e V Roof.ge Md si rx xs

theorem maximal_nonstep_relative_cut_active (U : QuietObstruction q d t δ)
    (J : LeastObstructionBound δ) (No : ¬PathSuccess (o) q d t δ)
    (PB : ThinProtectedBelow (o) d r t δ) (G : SourceGeometry (o) d d r t δ h)
    (P : PocketBelow d r s h δ) (sh : s < h) (NS : ¬Step s)
    (Mr : AnyMotion (o) d r) (NoAge : ∀ z, h < z → ¬Age d r z)
    (Max : ∀ u, ThinProtectedBelow (o) d u t δ → u ≤ r)
    (MaxP : ∀ u, PocketBelow d r u h δ → u ≤ s) : AnyMotion (o) d s := by
  classical
  by_contra N
  haveI : NoMaxOrder Ω := hreg.noMaxOrder
  have Outer := (first_fixed_base_level_at_horizon hreg G NoAge).1.2
  obtain ⟨l,S,lh,Lev⟩ := relative_cut_exact_level hreg U PB G P sh NS Mr
  rcases lh.eq_or_lt with E | L
  · subst l
    rcases G.bound.eq_or_lt with E | H
    · subst h
      exact No (inactive_at_top_path hreg U J PB G P S N Mr)
    exact inactive_below_top_impossible hreg U J PB G P S N H Mr Outer Max
  have T := inactive_proper_component_extends hreg U J PB G P S N L Mr Lev.1.2 Outer
  obtain ⟨u,K⟩ := exists_covBy_of_noMaxOrder l
  exact (S.longer.trans K.lt).not_ge (MaxP _ (PocketBelow.of_through T K))

#print axioms inactive_below_top_impossible
#print axioms inactive_at_top_path
#print axioms maximal_nonstep_relative_cut_active
end LogicUnity.CrossRepo.DotJointPinsAccumulationInactiveTerminal
