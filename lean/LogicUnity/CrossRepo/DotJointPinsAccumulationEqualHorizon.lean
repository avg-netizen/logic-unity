import LogicUnity.CrossRepo.DotJointPinsAccumulationActiveFrontier
import LogicUnity.CrossRepo.DotJointPinsAccumulationNestedSeed

namespace LogicUnity.CrossRepo.DotJointPinsAccumulationEqualHorizon
open JointPins JointPinsCoreLocation JointPinsClosure SubtleOmega
open JointPinsClosureStuckLimit (QuietObstruction)
open JointPinsSlideDemandAndPrefixBridge (exists_covBy_of_noMaxOrder)
open JointPinsCoreHardWalls (reach_le)
open JointPinsSlidingDichotomy (PosCopy)
open JointPinsRoom (Age)
open DotJointPinsAccumulationNestedSeed
open DotJointPinsReachLimitGeometryWindow
open DotJointPinsAccumulationPocketBelow DotJointPinsAccumulationRelativeBoundary
open DotJointPinsAccumulationRelativeThrough DotJointPinsAccumulationSafeRootRestore
open DotJointPinsAccumulationGlue DotJointPinsAccumulationEndpointTest
open DotJointPinsAccumulationInactiveComponent DotJointPinsAccumulationHorizon DotJointPinsAccumulationNestedGlue
universe u
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω]
variable (hreg : OmegaRegular Ω)
local notation "o" => botElem hreg
variable {q d t δ r s h l : Ω}

theorem equal_horizon_cover_impossible (U : QuietObstruction q d t δ)
    (PB : ThinProtectedBelow (o) d r t δ) (G : SourceGeometry (o) d d r t δ h)
    (P : PocketBelow d r s h δ) (S : SourceGeometry (o) d r s t δ h)
    (Q : PocketBelow d s h h δ) (Mr : AnyMotion (o) d r)
    (Lev : PrefixLevel d h) (Max : ∀ u, ThinProtectedBelow (o) d u t δ → u ≤ r) : False := by
  classical
  have PS := relative_cut_plain hreg U PB G P S.longer
  have Slice : ∀ {n i : ℕ} {x y : ℕ → Ω}, E n x y → y n < δ → h < y n →
      Marked (Response n x y E E) (y n) d d →
      i < n → r ≤ x i → x i < h → x i = y i := by
    intro n i x y e V hy Md si rx X
    rcases lt_or_ge (x i) s with xs | sx
    · exact P.fixed e V (S.longer.le.trans hy.le) Md si rx xs
    exact Q.fixed e V hy.le Md si sx X
  have Ob := maximal_horizon_obstruction hreg U PB G Max Lev
  rcases G.bound.eq_or_lt with E | ht
  · have Fix : HorizonFixed d r h δ := by
      intro n i x y e V hy Md si rx xh
      rcases xh.eq_or_lt with X | X
      · exact (e.shape.le _ si.le).antisymm
          ((U.base.proper _ _ _ e V _ si (U.limit.1.le.trans (PB.low.le.trans rx))
            (X.le.trans G.bound)).trans_eq (X.trans E).symm)
      exact Slice e V hy Md si rx X
    exact (Ob.resolve_left (not_not_intro Fix)).1.ne E
  haveI : NoMaxOrder Ω := hreg.noMaxOrder
  obtain ⟨r', Kr⟩ := exists_covBy_of_noMaxOrder r
  obtain ⟨j, Jj⟩ := exists_covBy_of_noMaxOrder h
  have jt := le_of_not_gt (Jj.2 ht)
  have Stop : HorizonStops d r h := by
    intro v j' k rv vh hj' jk
    obtain ⟨A, AL, AT⟩ := nested_stops hreg U PB P S PS ⟨r,P.low.le,Mr⟩ Q ht rv vh hj' jk
    have j'k := (le_of_not_gt (Jj.2 hj')).trans_lt jk
    obtain ⟨B, BL, BT⟩ := no_lift_boundary hreg U PB G Mr Kr Jj.lt jt j'k
    refine ⟨A ∪ B,fun z m => (Finset.mem_union.mp m).elim (AL z) (BL z),?_⟩
    intro F a f I Q R
    by_contra! df
    have E := le_antisymm (AT (Finset.subset_union_left.trans I) Q R) (PB.source_above rv df R)
    exact BT (Finset.subset_union_right.trans I) Q E
  have HFix : HorizonFixed d r h δ := by
    intro n i x y e V hy Md si rx xh
    by_cases X : x i < h
    · exact Slice e V hy Md si rx X
    have X := le_antisymm xh (le_of_not_gt X)
    rcases le_or_gt (y i) h with Y | Y
    · exact (e.shape.le _ si.le).antisymm (Y.trans_eq X.symm)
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


theorem nested_max_below_child_horizon (U : QuietObstruction q d t δ)
    (PB : ThinProtectedBelow (o) d r t δ) (G : SourceGeometry (o) d d r t δ h)
    (P : PocketBelow d r s h δ) (S : SourceGeometry (o) d r s t δ l)
    (sh : s < h) (lh : l ≤ h) (Mr : AnyMotion (o) d r)
    (Lev : PrefixLevel r l) (Outer : PrefixLevel d h)
    (Max : ∀ b, ThinProtectedBelow (o) d b t δ → b ≤ r)
    (MaxP : ∀ b, PocketBelow d r b h δ → b ≤ s) :
    ∃ b, s < b ∧ b < l ∧ PocketBelow d s b l δ ∧ ∀ u, PocketBelow d s u l δ → u ≤ b := by
  haveI : NoMaxOrder Ω := hreg.noMaxOrder
  obtain ⟨k,K⟩ := exists_covBy_of_noMaxOrder s
  have Seed := nested_seed hreg U PB G P S sh lh Mr Lev Outer K
  obtain ⟨b,Q,M⟩ := PocketBelow.exists_max ⟨k,Seed⟩
  have bl := Q.bound.lt_of_ne fun E => by
    subst b
    rcases lh.eq_or_lt with H | H
    · subst l
      exact equal_horizon_cover_impossible hreg U PB G P S Q Mr Outer Max
    have PS := relative_cut_plain hreg U PB G P sh
    have W := nested_proper_component_extends hreg U PB G P S PS Mr Q H Lev Outer
    obtain ⟨j,J⟩ := exists_covBy_of_noMaxOrder l
    exact (S.longer.trans J.lt).not_ge (MaxP _ (PocketBelow.of_through W J))
  exact ⟨b,Q.low,bl,Q,M⟩

#print axioms equal_horizon_cover_impossible
#print axioms nested_max_below_child_horizon
end LogicUnity.CrossRepo.DotJointPinsAccumulationEqualHorizon
