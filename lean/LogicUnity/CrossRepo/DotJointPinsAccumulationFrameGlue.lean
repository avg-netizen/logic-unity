import LogicUnity.CrossRepo.DotJointPinsAccumulationFrameSuccessor
namespace LogicUnity.CrossRepo.DotJointPinsAccumulationFrameGlue
open JointPins JointPinsCoreLocation JointPinsClosure SubtleOmega
open JointPinsCoreHardWalls
open JointPinsClosureStuckLimit (QuietObstruction)
open JointPinsSlideDemandAndPrefixBridge (exists_covBy_of_noMaxOrder)
open JointPinsCoreHardWalls (reach_le)
open JointPinsSlidingDichotomy (PosCopy)
open DotJointPinsReachLimitGeometryWindow
open DotJointPinsAccumulationPocketBelow DotJointPinsAccumulationRelativeBoundary
open DotJointPinsAccumulationRelativeThrough DotJointPinsAccumulationSafeRootRestore
open DotJointPinsAccumulationPlainFrame DotJointPinsAccumulationPlainFrameGeometry DotJointPinsAccumulationFrameRestore
universe u
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω]
variable (hreg : OmegaRegular Ω)
local notation "o" => botElem hreg
open DotJointPinsAccumulationNestedGlue
variable {q d t δ r s h l : Ω}

theorem frame_nested_stops (U : QuietObstruction q d t δ)
    (dr : d < r) (P : PocketBelow d r s h δ)
    (S : SourceGeometry (o) d r s t δ l) (PS : RowGuard d s t δ)
    (Seed : ∃ p, p ≤ s ∧ AnyMotion (o) d p) (Q : PocketBelow d s l l δ) (lt : l < t) :
    ∀ ⦃v j k⦄, r ≤ v → v ≤ l → l < j → j < k → ChainStop d r v k := by
  classical
  haveI : NoMaxOrder Ω := hreg.noMaxOrder
  intro v j k rv vl lj jk
  have sl := S.longer
  have ds := dr.trans P.low
  rcases lt_or_ge v s with vs | sv
  · exact P.stop rv vs (sl.le.trans lj.le) (.inl jk)
  obtain ⟨p, ps, Mp⟩ := Seed
  obtain ⟨j', Kj⟩ := exists_covBy_of_noMaxOrder l
  have j'j := le_of_not_gt (Kj.2 lj)
  have j't := le_of_not_gt (Kj.2 lt)
  have j'k := j'j.trans_lt jk
  obtain ⟨A, AL, AT⟩ := no_lift_plain_from_seed hreg U ds S PS ps Mp Kj.lt j't j'k
  rcases vl.eq_or_lt with rfl | vl
  · obtain ⟨B, BL, BT⟩ := no_lift_plain_top hreg U ds S Kj.lt j't j'k
    refine ⟨A ∪ B, fun z m => (Finset.mem_union.mp m).elim (AL z) (BL z), ?_⟩
    intro F a f I C R
    by_contra! rf
    have sf := le_of_not_gt fun fs => (sl.le.not_gt (P.closed rf fs R))
    rcases sf.eq_or_lt with E | E
    · exact AT (Finset.subset_union_left.trans I) C E.symm
    rcases (reach_le R).eq_or_lt with H | H
    · exact BT (Finset.subset_union_right.trans I) C H
    exact (lt_irrefl _ (Q.closed E H R))
  obtain ⟨B, BL, BT⟩ := Q.stop sv vl lj.le (.inl jk)
  refine ⟨A ∪ B, fun z m => (Finset.mem_union.mp m).elim (AL z) (BL z), ?_⟩
  intro F a f I C R
  by_contra! rf
  have sf := le_of_not_gt fun fs => (sv.not_gt (P.closed rf fs R))
  exact AT (Finset.subset_union_left.trans I) C
    (le_antisymm (BT (Finset.subset_union_right.trans I) C R) sf)

/-- At an inner endpoint only fixed-original-base replies can remain.
A rising reply is capped by the new relative stops, and placing its
base at r transports the actual pin into r to a forbidden pin from r. -/
theorem frame_endpoint_fixes_base (U : QuietObstruction q d t δ)
    (dr : d < r) (A₀ : PlainAnchor d r t δ) (Pr : PlainPrior d r t δ)
    {p : Ω} (G : SourceGeometry (o) d p r t δ h)
    (P : PocketBelow d r s h δ) (S : SourceGeometry (o) d r s t δ l)
    (PS : RowGuard d s t δ) (Seed : ∃ p, p ≤ s ∧ AnyMotion (o) d p) (Mr : AnyMotion (o) d r)
    (Q : PocketBelow d s l l δ) (lh : l < h)
    {n i : ℕ} {x y : ℕ → Ω} (e : E n x y) (V : y n < δ) (si : i < n)
    (X : x i = l) (Y : l < y i) (Md : Marked (Response n x y E E) (y n) d d) :
    FixThrough d n x y := by
  classical
  by_contra N
  haveI : NoMaxOrder Ω := hreg.noMaxOrder
  have rl := P.low.trans S.longer
  have yl := e.shape.right _ _ si le_rfl
  have yt := U.base.proper _ _ _ e V _ si (U.limit.1.le.trans (dr.le.trans (rl.le.trans_eq X.symm)))
    (X.trans_le S.bound)
  obtain ⟨A, AL, AT⟩ := frame_nested_stops hreg U dr P S PS Seed Q (lh.trans_le G.bound) rl.le le_rfl Y yl
  obtain ⟨r', K⟩ := exists_covBy_of_noMaxOrder r
  have r's := le_of_not_gt (K.2 P.low)
  have dy := dr.trans (rl.trans Y)
  have D := QuietObstruction.direct hreg U (Mr.choose_spec.trim K) (r's.trans (S.longer.le.trans S.bound))
  let T := {d,r,r',y i} ∪ A
  obtain ⟨f, _, W, db, fx, R, Fy⟩ := rising_replies hreg U e V si dy yt Md N T (by
    intro z m
    simp only [T, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at m
    rcases m with (rfl | rfl | rfl | rfl) | m
    exacts [dy.trans yl, (rl.trans Y).trans yl,
      r's.trans_lt (S.longer.trans (Y.trans yl)), yl, AL _ m])
  have R' : Reach (f d) l := X ▸ R
  have Fdr := AT Finset.subset_union_right W R'
  have A' : PlainAnchor d (f d) t δ := by
    rcases Fdr.eq_or_lt with E | L
    · exact E.symm ▸ A₀
    exact Pr _ db L (R'.lower L.le rl.le)
  have Map := D.map W (by simp [T]) (by simp [T]) (by simp [T])
  have frr := W.mono _ (by simp [T]) _ (by simp [T]) dr
  have fh := (W.mono _ (by simp [T]) _ (by simp [T]) (rl.trans Y)).trans_eq (Fy.trans X)
  exact plain_root_has_no_outpin hreg U db A' frr fh (lh.le.trans G.bound)
    Map.reach ⟨db,frr,_,Map⟩

theorem frame_through_of_endpoint (U : QuietObstruction q d t δ)
    (dr : d < r) {p : Ω} (G : SourceGeometry (o) d p r t δ h)
    (P : PocketBelow d r s h δ) (S : SourceGeometry (o) d r s t δ l)
    (PS : RowGuard d s t δ) (Seed : ∃ p, p ≤ s ∧ AnyMotion (o) d p)
    (Q : PocketBelow d s l l δ) (lh : l < h) (Lev : PrefixLevel r l)
    (Fix : FixedAtEndpoint d l δ) : PocketThrough d r l h δ := by
  refine ⟨P.low.trans S.longer, lh, Lev, ?_, ?_, ?_⟩
  · intro u z ru ul R
    rcases lt_trichotomy u s with us | us | su
    · exact (P.closed ru us R).le.trans S.longer.le
    · exact S.top.2 (us ▸ R)
    rcases ul.eq_or_lt with E | E
    · exact S.top.2 (reach_trans S.top.1 (E ▸ R))
    exact (Q.closed su E R).le
  · exact fun {_ _ _} rv vl lj jk => frame_nested_stops hreg U dr P S PS Seed Q (lh.trans_le G.bound) rv vl lj jk
  · intro n i x y e V H Md si rx xl
    rcases lt_or_ge (x i) s with xs | sx
    · exact P.fixed e V (S.longer.le.trans H.le) Md si rx xs
    rcases xl.eq_or_lt with E | E
    · exact Fix e V H Md si E
    exact Q.fixed e V H.le Md si sx E

theorem frame_proper_cover (U : QuietObstruction q d t δ)
    (dr : d < r) (A : PlainAnchor d r t δ) (Pr : PlainPrior d r t δ)
    {p : Ω} (G : SourceGeometry (o) d p r t δ h)
    (P : PocketBelow d r s h δ) (S : SourceGeometry (o) d r s t δ l)
    (Mr : AnyMotion (o) d r) (Q : PocketBelow d s l l δ) (lh : l < h)
    (Lev : PrefixLevel r l) (Outer : OutsideGuard d r h δ) : PocketThrough d r l h δ := by
  have PS := (frame_cut_plain hreg U dr A G P (S.longer.trans lh)).row
  have Seed : ∃ v, v ≤ s ∧ AnyMotion (o) d v := ⟨r,P.low.le,Mr⟩
  apply frame_through_of_endpoint hreg U dr G P S PS Seed Q lh Lev
  intro n i x y e V ly Md si X
  refine (e.shape.le _ si.le).eq_or_lt.resolve_right fun M => ?_
  have Y := X.symm.trans_lt M
  have Fix := frame_endpoint_fixes_base hreg U dr A Pr G P S PS Seed Mr Q lh e V si X Y Md
  rcases le_or_gt (y i) h with Yh | Hy
  · exact frame_cap_crossing_impossible hreg U dr A G Mr (P.low.trans S.longer) lh.le Lev
      e V si ((P.low.trans S.longer).le.trans_eq X.symm) X.le Y Yh Md Fix
  exact Outer e V si ((P.low.trans S.longer).le.trans_eq X.symm) (X.trans_le lh.le) Hy Md Fix

#print axioms frame_nested_stops
#print axioms frame_endpoint_fixes_base
#print axioms frame_proper_cover
end LogicUnity.CrossRepo.DotJointPinsAccumulationFrameGlue
