import LogicUnity.CrossRepo.DotJointPinsAccumulationNestedResidual
namespace LogicUnity.CrossRepo.DotJointPinsAccumulationInactiveComponent
open JointPins JointPinsCoreLocation JointPinsClosure SubtleOmega
open JointPinsClosureStuckLimit (QuietObstruction)
open JointPinsSlideDemandAndPrefixBridge (exists_covBy_of_noMaxOrder)
open JointPinsCoreHardWalls (reach_le reach_trans)
open JointPinsSlidingDichotomy (PosCopy)
open DotJointPinsReachLimitGeometryWindow
open DotJointPinsAccumulationPocketBelow DotJointPinsAccumulationRelativeBoundary DotJointPinsAccumulationRelativeThrough
universe u
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω]
variable (hreg : OmegaRegular Ω)
local notation "o" => botElem hreg
variable {q d t δ r s l h : Ω}

/-- The entire next component can be handled at once for stops when its
entry is inactive. There is no need to exhibit any family of inner pockets. -/
theorem inactive_component_stops (U : QuietObstruction q d t δ)
    (PB : ThinProtectedBelow (o) d r t δ) (P : PocketBelow d r s h δ)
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
  obtain ⟨A, AL, AT⟩ := local_source_relative hreg U S (S.bound.trans_lt U.base.bound) PB.low.le N
  let T := {d,s,l,j'} ∪ A
  refine ⟨T, ?_, ?_⟩
  · intro z m
    simp only [T, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at m
    have dl := PB.low.trans (P.low.trans S.longer)
    rcases m with (rfl | rfl | rfl | rfl) | m
    exacts [dl.trans (K.lt.trans j'k), S.longer.trans (K.lt.trans j'k), K.lt.trans j'k, j'k,
      (AL _ m).trans_lt (K.lt.trans j'k)]
  intro F a f I Q R
  by_contra! rf
  have sf := le_of_not_gt fun fs => sv.not_gt (P.closed rf fs R)
  have fr := sf.trans (Q.mono _ (I (by simp [T])) _ (I (by simp [T])) (PB.low.trans P.low)).le
  have Z := AT _ (Finset.subset_union_right.trans I) _ _ _ Q fr
  have Dj := (U.limit.reach hreg U.lt.le).2.lower
    (PB.low.trans (P.low.trans (S.longer.trans K.lt))).le j't
  have R' : Reach (f d) (f j') := Q.keep _ _ _ Dj (fun _ _ => ⟨I (by simp [T]), I (by simp [T])⟩)
  have Rf := (show Reach s l from S.top.1).lower sf ((reach_le R).trans vl)
  exact (Z.trans_lt (Q.mono _ (I (by simp [T])) _ (I (by simp [T])) K.lt)).not_ge
    (S.top.2 (reach_trans Rf R'))

/-- An inactive next component also forbids a motion whose output remains
inside its own greatest reach, regardless of the original-base mark. -/
theorem inactive_component_quiet (U : QuietObstruction q d t δ)
    (J : LeastObstructionBound δ) (PB : ThinProtectedBelow (o) d r t δ)
    (P : PocketBelow d r s h δ) (S : SourceGeometry (o) d r s t δ l)
    (N : ¬AnyMotion (o) d s) (lt : l < t)
    {n i : ℕ} {x y : ℕ → Ω} (e : E n x y) (V : y n < δ) (si : i < n)
    (sx : s ≤ x i) (yl : y i ≤ l) (ly : l < y n) : x i = y i :=
  (S.row.ordinary hreg N (PB.low.trans P.low)).quiet hreg U J
    (PB.low.trans P.low) N S.top lt e V si sx yl ly

/-- For an inactive inner component, any surviving marked drop must
cross its reach cap and remain strictly within the enclosing horizon.
This reduction does not assume nested coverage. -/
theorem inactive_component_marked_crossing (U : QuietObstruction q d t δ)
    (J : LeastObstructionBound δ) (PB : ThinProtectedBelow (o) d r t δ)
    (G : SourceGeometry (o) d d r t δ h) (P : PocketBelow d r s h δ)
    (S : SourceGeometry (o) d r s t δ l) (N : ¬AnyMotion (o) d s) (lh : l < h)
    (Mr : AnyMotion (o) d r) (Level : PrefixLevel d h)
    {n i : ℕ} {x y : ℕ → Ω} (e : E n x y) (V : y n < δ) (si : i < n)
    (sx : s ≤ x i) (xl : x i ≤ l) (ly : l < y n)
    (Md : Marked (Response n x y E E) (y n) d d) (Move : x i < y i) :
    l < y i ∧ y i < h ∧ FixThrough d n x y := by
  classical
  haveI : NoMaxOrder Ω := hreg.noMaxOrder
  have Y : l < y i := lt_of_not_ge fun B =>
    Move.ne (inactive_component_quiet hreg U J PB P S N (lh.trans_le G.bound) e V si sx B ly)
  have rx := P.low.le.trans sx
  have yl := e.shape.right _ _ si le_rfl
  have yt := U.base.proper _ _ _ e V _ si (U.limit.1.le.trans (PB.low.le.trans rx))
    (xl.trans S.bound)
  have Fix : FixThrough d n x y := by
    by_contra No
    obtain ⟨A, AL, AT⟩ := inactive_component_stops hreg U PB P S N (lh.trans_le G.bound) rx xl Y yl
    obtain ⟨r', K⟩ := exists_covBy_of_noMaxOrder r
    have r's := le_of_not_gt (K.2 P.low)
    have dy := PB.low.trans (P.low.trans (S.longer.trans Y))
    have D := QuietObstruction.direct hreg U (Mr.choose_spec.trim K) (r's.trans (S.longer.le.trans S.bound))
    let T := {d,r,r',y i} ∪ A
    obtain ⟨f, _, W, db, _, R, Fy⟩ := rising_replies hreg U e V si dy yt Md No T (by
      intro z m
      simp only [T, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at m
      rcases m with (rfl | rfl | rfl | rfl) | m
      exacts [dy.trans yl, (P.low.trans (S.longer.trans Y)).trans yl,
        r's.trans_lt (S.longer.trans (Y.trans yl)), yl, AL _ m])
    have Fd := le_antisymm (AT Finset.subset_union_right W R) (PB.source_above rx db R)
    have Map : DirectPin r (f r) (f r') := Fd ▸ D.map W (by simp [T]) (by simp [T]) (by simp [T])
    have frr := W.mono _ (by simp [T]) _ (by simp [T]) PB.low
    rw [Fd] at frr
    have fh := (W.mono _ (by simp [T]) _ (by simp [T]) (P.low.trans (S.longer.trans Y))).trans_eq Fy
    exact no_pin_from_enclosing_root hreg U PB G frr ((fh.trans_le xl).trans lh) ⟨PB.low,frr,_,Map⟩
  refine ⟨Y, ?_, Fix⟩
  by_contra! hy
  obtain ⟨A, AL, AT⟩ := Level
  let T := {h,y i} ∪ A
  obtain ⟨f, C, Z⟩ := Fix T (by
    intro z m
    simp only [T, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at m
    rcases m with (rfl | rfl) | m
    exacts [hy.trans_lt yl,yl,(AL _ m).trans_lt (hy.trans_lt yl)])
  have W : PosCopy (x n) d T f := ⟨C.mono,fun _ m z => Z _ m z.le,C.bound,C.keep⟩
  have Fh := AT T Finset.subset_union_right _ _ _ W Z
  have Fy := C.pin _ si.le (show y i ∈ T by simp [T])
  have Fhy : f h ≤ f (y i) := hy.eq_or_lt.elim (fun E => (congrArg f E).le)
    (fun E => (W.mono _ (by simp [T]) _ (by simp [T]) E).le)
  exact lh.not_ge (Fh.trans ((Fhy.trans_eq Fy).trans xl))

theorem maximal_inactive_cut_needs_crossing
    (U : QuietObstruction q d t δ) (J : LeastObstructionBound δ)
    (PB : ThinProtectedBelow (o) d r t δ) (G : SourceGeometry (o) d d r t δ h)
    (P : PocketBelow d r s h δ) (Max : ∀ b, PocketBelow d r b h δ → b ≤ s)
    (S : SourceGeometry (o) d r s t δ l) (N : ¬AnyMotion (o) d s) (lh : l < h)
    (Mr : AnyMotion (o) d r) (Lev : PrefixLevel r l) (Level : PrefixLevel d h) :
    ∃ (n i : ℕ) (x y : ℕ → Ω), E n x y ∧ y n < δ ∧
      i < n ∧ s ≤ x i ∧ x i ≤ l ∧ l < y i ∧ y i < h ∧
      Marked (Response n x y E E) (y n) d d ∧ FixThrough d n x y := by
  classical
  haveI : NoMaxOrder Ω := hreg.noMaxOrder
  by_contra Fail
  have T : PocketThrough d r l h δ := by
    refine ⟨P.low.trans S.longer, lh, Lev, ?_, ?_, ?_⟩
    · intro u z ru ul R
      rcases lt_or_ge u s with us | su
      · exact (P.closed ru us R).le.trans S.longer.le
      exact S.top.2 (reach_trans ((show Reach s l from S.top.1).lower su ul) R)
    · intro v j k rv vl lj jk
      exact inactive_component_stops hreg U PB P S N (lh.trans_le G.bound) rv vl lj jk
    · intro n i x y e V ly Md si rx xl
      rcases lt_or_ge (x i) s with X | X
      · exact P.fixed e V (S.longer.le.trans ly.le) Md si rx X
      refine (e.shape.le _ si.le).eq_or_lt.resolve_right fun M => ?_
      obtain ⟨L, H, F⟩ := inactive_component_marked_crossing hreg U J PB G P S N lh
        Mr Level e V si X xl ly Md M
      exact Fail ⟨n,i,x,y,e,V,si,X,xl,L,H,Md,F⟩
  obtain ⟨k,K⟩ := exists_covBy_of_noMaxOrder l
  exact (S.longer.trans K.lt).not_ge (Max _ (PocketBelow.of_through T K))

/-- In an inactive component, the possible lift of the enclosing root to
the relative boundary disappears entirely. A fixed-d copy carries the
old short pin, so the image of r is active; that image cannot lie in the
inactive component and cannot reach it from within the protected prefix. -/
theorem inactive_crossing_replies_fix_root (U : QuietObstruction q d t δ)
    (PB : ThinProtectedBelow (o) d r t δ) (G : SourceGeometry (o) d d r t δ h)
    (P : PocketBelow d r s h δ) (S : SourceGeometry (o) d r s t δ l)
    (N : ¬AnyMotion (o) d s) (Mr : AnyMotion (o) d r)
    {n i : ℕ} {x y : ℕ → Ω} (e : E n x y) (V : y n < δ) (si : i < n)
    (sx : s ≤ x i) (xl : x i ≤ l) (Y : l < y i) (yh : y i ≤ h)
    (Md : Marked (Response n x y E E) (y n) d d) (Fix : FixThrough d n x y) :
    ∀ F : Finset Ω, (∀ z ∈ F, z < y n) →
      ∃ f, Response n x y E E F f ∧ (∀ z ∈ F, z ≤ d → f z = z) ∧ f r = r := by
  classical
  haveI : NoMaxOrder Ω := hreg.noMaxOrder
  obtain ⟨p,K⟩ := exists_covBy_of_noMaxOrder r
  have ps := le_of_not_gt (K.2 P.low)
  have pt := ps.trans (S.longer.le.trans S.bound)
  have Pin := QuietObstruction.direct hreg U (Mr.choose_spec.trim K) pt
  have ry := P.low.trans (S.longer.trans Y)
  have Ry := (show Reach r h from G.top.1).lower ry.le yh
  obtain ⟨A, AL, AT⟩ := ((G.row.plain hreg PB.no_incoming PB.no_cofinal) e V si ry.le
    (yh.trans G.bound) Ry Md).1
  intro F FL
  let T := {d,r,p,y i} ∪ (A ∪ F)
  have Sub : F ⊆ T := fun _ m => by simp [T,m]
  have yY := e.shape.right _ _ si le_rfl
  obtain ⟨f,C,Z⟩ := Fix T (by
    intro z m
    simp only [T,Finset.mem_union,Finset.mem_insert,Finset.mem_singleton] at m
    rcases m with (rfl | rfl | rfl | rfl) | m | m
    exacts [PB.low.trans (ry.trans yY), ry.trans yY,
      ps.trans_lt (S.longer.trans (Y.trans yY)), yY, AL _ m, FL _ m])
  have W : PosCopy (x n) d T f := ⟨C.mono,fun _ m z => Z _ m z.le,C.bound,C.keep⟩
  have Fy := C.pin _ si.le (show y i ∈ T by simp [T])
  have fd := Z _ (show d ∈ T by simp [T]) le_rfl
  have Hr := AT _ _ C (fun _ m => by simp [T,m])
  have Rf : Reach (f r) (x i) := Fy ▸ C.keep _ _ _ Ry (fun _ _ => ⟨by simp [T],by simp [T]⟩)
  have Fr : f r = r := by
    by_contra E
    have rf := Hr.lt_of_ne (Ne.symm E)
    have sf := le_of_not_gt fun fs => sx.not_gt (P.closed rf fs Rf)
    have Di : DirectPin d (f r) (f p) := fd ▸ Pin.map W (by simp [T]) (by simp [T]) (by simp [T])
    have Mr' : AnyMotion (o) d (f r) :=
      ⟨_,Di.motion ((botElem_le hreg _).trans_lt U.limit.1) (PB.low.trans rf)⟩
    have Tf := (show Reach s l from S.top.1).lower sf ((reach_le Rf).trans xl)
    exact N ((ChainActive.before hreg (.inr Mr') Tf (PB.low.le.trans P.low.le)).resolve_left
      (PB.low.trans P.low).ne')
  exact ⟨f, ⟨fun _ u _ v z => C.mono _ (Sub u) _ (Sub v) z,fun _ u z => C.fix _ (Sub u) z,
    fun _ i u => C.pin _ i (Sub u),fun _ u => C.bound _ (Sub u),
    fun _ _ _ e On => C.keep _ _ _ e (fun _ i => ⟨Sub (On _ i).1, Sub (On _ i).2⟩)⟩,
    fun _ z p => Z _ (Sub z) p, Fr⟩

#print axioms inactive_component_stops
#print axioms inactive_component_quiet
#print axioms inactive_component_marked_crossing
#print axioms maximal_inactive_cut_needs_crossing
#print axioms inactive_crossing_replies_fix_root
end LogicUnity.CrossRepo.DotJointPinsAccumulationInactiveComponent
