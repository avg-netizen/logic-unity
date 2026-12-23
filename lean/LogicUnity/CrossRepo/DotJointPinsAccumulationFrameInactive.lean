import LogicUnity.CrossRepo.DotJointPinsAccumulationFrameGlue
namespace LogicUnity.CrossRepo.DotJointPinsAccumulationFrameInactive
open JointPins JointPinsCoreLocation JointPinsClosure SubtleOmega
open JointPinsClosureStuckLimit (QuietObstruction)
open JointPinsSlideDemandAndPrefixBridge (exists_covBy_of_noMaxOrder)
open JointPinsCoreHardWalls (reach_le reach_trans)
open JointPinsSlidingDichotomy (PosCopy)
open DotJointPinsReachLimitGeometryWindow
open DotJointPinsAccumulationPocketBelow DotJointPinsAccumulationRelativeBoundary DotJointPinsAccumulationRelativeThrough
open DotJointPinsAccumulationPlainFrame DotJointPinsAccumulationPlainFrameGeometry DotJointPinsAccumulationFrameRestore
universe u
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω]
variable (hreg : OmegaRegular Ω)
local notation "o" => botElem hreg
variable {q d t δ r s l h : Ω}

/-- The entire next component can be handled at once for stops when its
entry is inactive. There is no need to exhibit any family of inner pockets. -/
theorem frame_inactive_stops (U : QuietObstruction q d t δ)
    (dr : d < r) (P : PocketBelow d r s h δ)
    (S : SourceGeometry (o) d r s t δ l) (N : ¬AnyMotion (o) d s) (lt : l < t) :
    ∀ ⦃v j k⦄, r ≤ v → v ≤ l → l < j → j < k → ChainStop d r v k := by
  classical
  haveI : NoMaxOrder Ω := hreg.noMaxOrder
  intro v j k rv vl lj jk
  rcases lt_or_ge v s with vs | sv
  · exact P.stop rv vs (S.longer.le.trans lj.le) (.inl jk)
  obtain ⟨j', K⟩ := exists_covBy_of_noMaxOrder l
  have j't := le_of_not_gt (K.2 lt)
  have j'k := (le_of_not_gt (K.2 lj)).trans_lt jk
  obtain ⟨A, AL, AT⟩ := local_source_relative hreg U S (S.bound.trans_lt U.base.bound) dr.le N
  let T := {d,s,l,j'} ∪ A
  refine ⟨T, ?_, ?_⟩
  · intro z m
    simp only [T, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at m
    have dl := dr.trans (P.low.trans S.longer)
    rcases m with (rfl | rfl | rfl | rfl) | m
    exacts [dl.trans (K.lt.trans j'k), S.longer.trans (K.lt.trans j'k), K.lt.trans j'k, j'k,
      (AL _ m).trans_lt (K.lt.trans j'k)]
  intro F a f I Q R
  by_contra! rf
  have sf := le_of_not_gt fun fs => sv.not_gt (P.closed rf fs R)
  have fr := sf.trans (Q.mono _ (I (by simp [T])) _ (I (by simp [T])) (dr.trans P.low)).le
  have Z := AT _ (Finset.subset_union_right.trans I) _ _ _ Q fr
  have Dj := (U.limit.reach hreg U.lt.le).2.lower
    (dr.trans (P.low.trans (S.longer.trans K.lt))).le j't
  have R' : Reach (f d) (f j') := Q.keep _ _ _ Dj (fun _ _ => ⟨I (by simp [T]), I (by simp [T])⟩)
  have Rf := (show Reach s l from S.top.1).lower sf ((reach_le R).trans vl)
  exact (Z.trans_lt (Q.mono _ (I (by simp [T])) _ (I (by simp [T])) K.lt)).not_ge
    (S.top.2 (reach_trans Rf R'))

/-- An inactive next component also forbids a motion whose output remains
inside its own greatest reach, regardless of the original-base mark. -/
theorem frame_inactive_quiet (U : QuietObstruction q d t δ)
    (J : LeastObstructionBound δ) (dr : d < r)
    (P : PocketBelow d r s h δ) (S : SourceGeometry (o) d r s t δ l)
    (N : ¬AnyMotion (o) d s) (lt : l < t)
    {n i : ℕ} {x y : ℕ → Ω} (e : E n x y) (V : y n < δ) (si : i < n)
    (sx : s ≤ x i) (yl : y i ≤ l) (ly : l < y n) : x i = y i :=
  (S.row.ordinary hreg N (dr.trans P.low)).quiet hreg U J
    (dr.trans P.low) N S.top lt e V si sx yl ly

/-- For an inactive inner component, any surviving marked drop must
cross its reach cap and remain strictly within the enclosing horizon.
This reduction does not assume nested coverage. -/
theorem frame_inactive_crossing (U : QuietObstruction q d t δ)
    (J : LeastObstructionBound δ) (dr : d < r)
    (A₀ : PlainAnchor d r t δ) (Pr : PlainPrior d r t δ)
    {p : Ω} (G : SourceGeometry (o) d p r t δ h) (P : PocketBelow d r s h δ)
    (S : SourceGeometry (o) d r s t δ l) (N : ¬AnyMotion (o) d s) (lh : l < h)
    (Mr : AnyMotion (o) d r)
    {n i : ℕ} {x y : ℕ → Ω} (e : E n x y) (V : y n < δ) (si : i < n)
    (sx : s ≤ x i) (xl : x i ≤ l) (ly : l < y n)
    (Md : Marked (Response n x y E E) (y n) d d) (Move : x i < y i) :
    l < y i ∧ FixThrough d n x y := by
  classical
  haveI : NoMaxOrder Ω := hreg.noMaxOrder
  have Y : l < y i := lt_of_not_ge fun B =>
    Move.ne (frame_inactive_quiet hreg U J dr P S N (lh.trans_le G.bound) e V si sx B ly)
  have rx := P.low.le.trans sx
  have yl := e.shape.right _ _ si le_rfl
  have yt := U.base.proper _ _ _ e V _ si (U.limit.1.le.trans (dr.le.trans rx))
    (xl.trans S.bound)
  have Fix : FixThrough d n x y := by
    by_contra No
    obtain ⟨A, AL, AT⟩ := frame_inactive_stops hreg U dr P S N (lh.trans_le G.bound) rx xl Y yl
    obtain ⟨r', K⟩ := exists_covBy_of_noMaxOrder r
    have r's := le_of_not_gt (K.2 P.low)
    have dy := dr.trans (P.low.trans (S.longer.trans Y))
    have D := QuietObstruction.direct hreg U (Mr.choose_spec.trim K) (r's.trans (S.longer.le.trans S.bound))
    let T := {d,r,r',y i} ∪ A
    obtain ⟨f, _, W, db, _, R, Fy⟩ := rising_replies hreg U e V si dy yt Md No T (by
      intro z m
      simp only [T, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at m
      rcases m with (rfl | rfl | rfl | rfl) | m
      exacts [dy.trans yl, (P.low.trans (S.longer.trans Y)).trans yl,
        r's.trans_lt (S.longer.trans (Y.trans yl)), yl, AL _ m])
    have Fdr := AT Finset.subset_union_right W R
    have A' : PlainAnchor d (f d) t δ := by
      rcases Fdr.eq_or_lt with E | L
      · exact E.symm ▸ A₀
      exact Pr _ db L (R.lower L.le rx)
    have Map := D.map W (by simp [T]) (by simp [T]) (by simp [T])
    have frr := W.mono _ (by simp [T]) _ (by simp [T]) dr
    have fh := (W.mono _ (by simp [T]) _ (by simp [T]) (P.low.trans (S.longer.trans Y))).trans_eq Fy
    exact plain_root_has_no_outpin hreg U db A' frr (fh.trans_le xl)
      (lh.le.trans G.bound) Map.reach ⟨db,frr,_,Map⟩
  exact ⟨Y, Fix⟩

theorem frame_inactive_proper_cover (U : QuietObstruction q d t δ)
    (J : LeastObstructionBound δ)
    (dr : d < r) (A : PlainAnchor d r t δ) (Pr : PlainPrior d r t δ)
    {p : Ω} (G : SourceGeometry (o) d p r t δ h)
    (P : PocketBelow d r s h δ) (S : SourceGeometry (o) d r s t δ l)
    (N : ¬AnyMotion (o) d s) (lh : l < h) (Mr : AnyMotion (o) d r)
    (Lev : PrefixLevel r l) (Outer : OutsideGuard d r h δ) : PocketThrough d r l h δ := by
  refine ⟨P.low.trans S.longer, lh, Lev, ?_, ?_, ?_⟩
  · intro u z ru ul R
    rcases lt_or_ge u s with us | su
    · exact (P.closed ru us R).le.trans S.longer.le
    exact S.top.2 (reach_trans ((show Reach s l from S.top.1).lower su ul) R)
  · intro v j k rv vl lj jk
    exact frame_inactive_stops hreg U dr P S N (lh.trans_le G.bound) rv vl lj jk
  · intro n i x y e V ly Md si rx xl
    rcases lt_or_ge (x i) s with X | X
    · exact P.fixed e V (S.longer.le.trans ly.le) Md si rx X
    refine (e.shape.le _ si.le).eq_or_lt.resolve_right fun M => ?_
    obtain ⟨L, F⟩ := frame_inactive_crossing hreg U J dr A Pr G P S N lh
      Mr e V si X xl ly Md M
    rcases le_or_gt (y i) h with Yh | Hy
    · exact frame_cap_crossing_impossible hreg U dr A G Mr (P.low.trans S.longer)
        lh.le Lev e V si rx xl L Yh Md F
    exact Outer e V si rx (xl.trans lh.le) Hy Md F

#print axioms frame_inactive_stops
#print axioms frame_inactive_crossing
#print axioms frame_inactive_proper_cover
end LogicUnity.CrossRepo.DotJointPinsAccumulationFrameInactive
