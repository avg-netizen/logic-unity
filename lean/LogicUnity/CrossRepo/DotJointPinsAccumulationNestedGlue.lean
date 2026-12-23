import LogicUnity.CrossRepo.DotJointPinsAccumulationRelativeBoundary
namespace LogicUnity.CrossRepo.DotJointPinsAccumulationNestedGlue
open JointPins JointPinsCoreLocation JointPinsClosure SubtleOmega
open JointPinsClosureStuckLimit (QuietObstruction)
open JointPinsSlideDemandAndPrefixBridge (exists_covBy_of_noMaxOrder)
open JointPinsCoreHardWalls (reach_le reach_trans)
open JointPinsSlidingDichotomy (PosCopy)
open DotJointPinsReachLimitGeometryWindow
open DotJointPinsAccumulationPocketBelow DotJointPinsAccumulationRelativeThrough
open DotJointPinsAccumulationEndpointTest DotJointPinsAccumulationRelativeBoundary
universe u
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω]
variable (hreg : OmegaRegular Ω)
local notation "o" => botElem hreg
variable {q d t δ r s h l : Ω}

/-- Exact image exclusion at any internal active plain boundary. It does
not rely on being the first reach child of the original base. -/
theorem no_lift_plain (U : QuietObstruction q d t δ) (ds : d < s)
    (S : SourceGeometry (o) d r s t δ l) (Ps : RowGuard d s t δ)
    (Ms : AnyMotion (o) d s) {s' j k : Ω}
    (Ks : s ⋖ s') (lj : l < j) (jt : j ≤ t) (jk : j < k) :
    NoLift d s k := by
  classical
  have sl := S.longer
  have s'l := le_of_not_gt (Ks.2 sl)
  have s'j := s'l.trans_lt lj
  have Pin := QuietObstruction.direct hreg U (Ms.choose_spec.trim Ks) (s'l.trans S.bound)
  refine ⟨{d,s,s',j}, ?_, ?_⟩
  · intro u m
    simp only [Finset.mem_insert,Finset.mem_singleton] at m
    rcases m with rfl | rfl | rfl | rfl
    exacts [ds.trans (sl.trans (lj.trans jk)), sl.trans (lj.trans jk), s'j.trans jk, jk]
  intro F a f I Q Fd
  have dF : d ∈ F := I (by simp)
  have sF : s ∈ F := I (by simp)
  have pF : s' ∈ F := I (by simp)
  have jF : j ∈ F := I (by simp)
  have R := (U.limit.reach hreg U.lt.le).2.lower (ds.trans (sl.trans lj)).le jt
  have Rf : Reach s (f j) := Fd ▸ Q.keep _ _ _ R (fun _ _ => ⟨dF,jF⟩)
  have fj := S.top.2 Rf
  have ff := Q.mono _ dF _ sF ds
  rw [Fd] at ff
  have fp := (Q.mono _ pF _ jF s'j).trans_le fj
  have fs := (Q.mono _ sF _ pF Ks.lt).trans fp
  have D : DirectPin s (f s) (f s') := Fd ▸ Pin.map Q dF sF pF
  have W : Marked (Response 1 (cons s (fun _ => f s')) (cons (f s) (fun _ => f s')) E E)
      (f s') d d := by
    refine ⟨{d}, ?_, ?_⟩
    · intro z m
      obtain rfl := Finset.mem_singleton.mp m
      exact ds.trans (ff.trans (Q.mono _ sF _ pF Ks.lt))
    intro F' g P T
    exact (P.fix _ (T (Finset.mem_singleton_self d)) ds).ge
  have RR := (show Reach s l from S.top.1).lower ff.le fs.le
  have X := Ps D (fp.trans (S.bound.trans_lt U.base.bound)) (i := 0) (by decide)
    ff.le (fs.le.trans S.bound) RR W
  exact ff.ne (X.2 0 (by decide) le_rfl)

theorem no_lift_plain_from_seed (U : QuietObstruction q d t δ) (ds : d < s)
    (S : SourceGeometry (o) d r s t δ l) (Ps : RowGuard d s t δ)
    {p : Ω} (ps : p ≤ s) (Mp : AnyMotion (o) d p) {j k : Ω}
    (lj : l < j) (jt : j ≤ t) (jk : j < k) :
    NoLift d s k := by
  classical
  haveI : NoMaxOrder Ω := hreg.noMaxOrder
  obtain ⟨s', Ks⟩ := exists_covBy_of_noMaxOrder p
  have sl := ps.trans_lt S.longer
  have dp := Mp.choose_spec.1
  have s'l := le_of_not_gt (Ks.2 sl)
  have s'j := s'l.trans_lt lj
  have Pin := QuietObstruction.direct hreg U (Mp.choose_spec.trim Ks) (s'l.trans S.bound)
  refine ⟨{d,p,s',j}, ?_, ?_⟩
  · intro u m
    simp only [Finset.mem_insert,Finset.mem_singleton] at m
    rcases m with rfl | rfl | rfl | rfl
    exacts [dp.trans (sl.trans (lj.trans jk)), sl.trans (lj.trans jk), s'j.trans jk, jk]
  intro F a f I Q Fd
  have dF : d ∈ F := I (by simp)
  have sF : p ∈ F := I (by simp)
  have pF : s' ∈ F := I (by simp)
  have jF : j ∈ F := I (by simp)
  have R := (U.limit.reach hreg U.lt.le).2.lower (dp.trans (sl.trans lj)).le jt
  have Rf : Reach s (f j) := Fd ▸ Q.keep _ _ _ R (fun _ _ => ⟨dF,jF⟩)
  have fj := S.top.2 Rf
  have ff := Q.mono _ dF _ sF dp
  rw [Fd] at ff
  have fp := (Q.mono _ pF _ jF s'j).trans_le fj
  have fs := (Q.mono _ sF _ pF Ks.lt).trans fp
  have D : DirectPin s (f p) (f s') := Fd ▸ Pin.map Q dF sF pF
  have W : Marked (Response 1 (cons s (fun _ => f s')) (cons (f p) (fun _ => f s')) E E)
      (f s') d d := by
    refine ⟨{d}, ?_, ?_⟩
    · intro z m
      obtain rfl := Finset.mem_singleton.mp m
      exact ds.trans (ff.trans (Q.mono _ sF _ pF Ks.lt))
    intro F' g P T
    exact (P.fix _ (T (Finset.mem_singleton_self d)) ds).ge
  have RR := (show Reach s l from S.top.1).lower ff.le fs.le
  have X := Ps D (fp.trans (S.bound.trans_lt U.base.bound)) (i := 0) (by decide)
    ff.le (fs.le.trans S.bound) RR W
  exact ff.ne (X.2 0 (by decide) le_rfl)

theorem no_lift_plain_top (U : QuietObstruction q d t δ) (ds : d < s)
    (S : SourceGeometry (o) d r s t δ l) {j k : Ω} (lj : l < j) (jt : j ≤ t) (jk : j < k) :
    NoLift d l k := by
  classical
  have dl := ds.trans S.longer
  refine ⟨{d,j}, ?_, ?_⟩
  · intro z m
    simp only [Finset.mem_insert,Finset.mem_singleton] at m
    rcases m with rfl | rfl
    exacts [dl.trans (lj.trans jk), jk]
  intro F a f I Q Fd
  have R := (U.limit.reach hreg U.lt.le).2.lower (dl.trans lj).le jt
  have Rf : Reach l (f j) := Fd ▸ Q.keep _ _ _ R (fun _ _ => ⟨I (by simp), I (by simp)⟩)
  have fj := Q.mono _ (I (by simp)) _ (I (by simp)) (dl.trans lj)
  rw [Fd] at fj
  exact fj.not_ge (S.top.2 (reach_trans S.top.1 Rf))

/-- Once the nested component is relatively covered, all stops through its
end descend again to the old allowed root r. -/
theorem nested_stops (U : QuietObstruction q d t δ)
    (PB : ThinProtectedBelow (o) d r t δ) (P : PocketBelow d r s h δ)
    (S : SourceGeometry (o) d r s t δ l) (PS : RowGuard d s t δ)
    (Seed : ∃ p, p ≤ s ∧ AnyMotion (o) d p) (Q : PocketBelow d s l l δ) (lt : l < t) :
    ∀ ⦃v j k⦄, r ≤ v → v ≤ l → l < j → j < k → ChainStop d r v k := by
  classical
  haveI : NoMaxOrder Ω := hreg.noMaxOrder
  intro v j k rv vl lj jk
  have sl := S.longer
  have ds := PB.low.trans P.low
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
theorem nested_endpoint_fixes_base (U : QuietObstruction q d t δ)
    (PB : ThinProtectedBelow (o) d r t δ) (G : SourceGeometry (o) d d r t δ h)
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
  have yt := U.base.proper _ _ _ e V _ si (U.limit.1.le.trans (PB.low.le.trans (rl.le.trans_eq X.symm)))
    (X.trans_le S.bound)
  obtain ⟨A, AL, AT⟩ := nested_stops hreg U PB P S PS Seed Q (lh.trans_le G.bound) rl.le le_rfl Y yl
  obtain ⟨r', K⟩ := exists_covBy_of_noMaxOrder r
  have r's := le_of_not_gt (K.2 P.low)
  have dy := PB.low.trans (rl.trans Y)
  have D := QuietObstruction.direct hreg U (Mr.choose_spec.trim K) (r's.trans (S.longer.le.trans S.bound))
  let T := {d,r,r',y i} ∪ A
  obtain ⟨f, _, W, db, fx, R, Fy⟩ := rising_replies hreg U e V si dy yt Md N T (by
    intro z m
    simp only [T, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at m
    rcases m with (rfl | rfl | rfl | rfl) | m
    exacts [dy.trans yl, (rl.trans Y).trans yl,
      r's.trans_lt (S.longer.trans (Y.trans yl)), yl, AL _ m])
  have Fd := le_antisymm (AT Finset.subset_union_right W (X ▸ R))
    (PB.source_above (rl.le.trans_eq X.symm) db R)
  have Map : DirectPin r (f r) (f r') := Fd ▸ D.map W (by simp [T]) (by simp [T]) (by simp [T])
  have frr := W.mono _ (by simp [T]) _ (by simp [T]) PB.low
  rw [Fd] at frr
  have fh := (W.mono _ (by simp [T]) _ (by simp [T]) (rl.trans Y)).trans_eq (Fy.trans X)
  exact no_pin_from_enclosing_root hreg U PB G frr (fh.trans lh) ⟨PB.low,frr,_,Map⟩

/-- An endpoint drop is confined to the old enclosing component;
outside it the original absolute horizon test suffices. Inside, concrete
fixed-base replies send r only to r or to the new boundary s. -/
theorem nested_endpoint_position (U : QuietObstruction q d t δ)
    (PB : ThinProtectedBelow (o) d r t δ) (G : SourceGeometry (o) d d r t δ h)
    (P : PocketBelow d r s h δ) (S : SourceGeometry (o) d r s t δ l)
    (PS : RowGuard d s t δ) (Seed : ∃ p, p ≤ s ∧ AnyMotion (o) d p) (Mr : AnyMotion (o) d r)
    (Q : PocketBelow d s l l δ) (lh : l < h) (Level : PrefixLevel d h)
    {n i : ℕ} {x y : ℕ → Ω} (e : E n x y) (V : y n < δ) (si : i < n)
    (X : x i = l) (Y : l < y i) (Md : Marked (Response n x y E E) (y n) d d) :
    y i < h ∧ ∀ F : Finset Ω, (∀ z ∈ F, z < y n) →
      ∃ f, Response n x y E E F f ∧ (∀ z ∈ F, z ≤ d → f z = z) ∧
        (f r = r ∨ f r = s) := by
  classical
  have Fix := nested_endpoint_fixes_base hreg U PB G P S PS Seed Mr Q lh e V si X Y Md
  have ry := P.low.trans (S.longer.trans Y)
  have yY := e.shape.right _ _ si le_rfl
  have yh : y i < h := by
    by_contra! hy
    obtain ⟨A, AL, AT⟩ := Level
    let T := {h,y i} ∪ A
    obtain ⟨f, C, Z⟩ := Fix T (by
      intro z m
      simp only [T,Finset.mem_union,Finset.mem_insert,Finset.mem_singleton] at m
      rcases m with (rfl | rfl) | m
      exacts [hy.trans_lt yY,yY,(AL _ m).trans_lt (hy.trans_lt yY)])
    have W : PosCopy (x n) d T f := ⟨C.mono,fun _ m z => Z _ m z.le,C.bound,C.keep⟩
    have Fh := AT T Finset.subset_union_right _ _ _ W Z
    have Fy := (C.pin _ si.le (show y i ∈ T by simp [T])).trans X
    have Fhy : f h ≤ f (y i) := hy.eq_or_lt.elim (fun E => (congrArg f E).le)
      (fun E => (W.mono _ (by simp [T]) _ (by simp [T]) E).le)
    exact lh.not_ge (Fh.trans (Fhy.trans_eq Fy))
  refine ⟨yh, ?_⟩
  intro F FL
  have Ry := (show Reach r h from G.top.1).lower ry.le yh.le
  obtain ⟨A, AL, AT⟩ := ((G.row.plain hreg PB.no_incoming PB.no_cofinal) e V si ry.le
    (yh.le.trans G.bound) Ry Md).1
  let T := {r,y i} ∪ (A ∪ F)
  have Sub : F ⊆ T := fun _ z => by simp [T,z]
  obtain ⟨f, C, Z⟩ := Fix T (by
    intro z m
    simp only [T,Finset.mem_union,Finset.mem_insert,Finset.mem_singleton] at m
    rcases m with (rfl | rfl) | m | m
    exacts [ry.trans yY,yY,AL _ m,FL _ m])
  have Hr := AT _ _ C (fun _ z => by simp [T,z])
  have Fy := (C.pin _ si.le (show y i ∈ T by simp [T])).trans X
  have frl := (C.mono _ (by simp [T]) _ (by simp [T]) ry).trans_eq Fy
  have Rl : Reach (f r) l := Fy ▸ C.keep _ _ _ Ry (fun _ _ => ⟨by simp [T],by simp [T]⟩)
  have Fp : f r = r ∨ f r = s := by
    rcases Hr.eq_or_lt with E | E
    · exact .inl E.symm
    have H := le_of_not_gt fun H => S.longer.le.not_gt (P.closed E H Rl)
    rcases H.eq_or_lt with E | E
    · exact .inr E.symm
    exact (lt_irrefl l (Q.closed E frl Rl)).elim
  exact ⟨f, ⟨fun _ u _ v z => C.mono _ (Sub u) _ (Sub v) z,fun _ u z => C.fix _ (Sub u) z,
    fun _ i u => C.pin _ i (Sub u),fun _ u => C.bound _ (Sub u),
    fun _ _ _ e On => C.keep _ _ _ e (fun _ i => ⟨Sub (On _ i).1, Sub (On _ i).2⟩)⟩,
    fun _ z p => Z _ (Sub z) p, Fp⟩

def FixedAtEndpoint (d l δ : Ω) : Prop :=
  ∀ ⦃n i : ℕ⦄ ⦃x y : ℕ → Ω⦄, E n x y → y n < δ → l < y n →
    Marked (Response n x y E E) (y n) d d →
    i < n → x i = l → x i = y i

/-- The exact remaining glue after spanning a proper nested component is
one endpoint marker, not protection on the already covered interval. -/
theorem nested_through_of_endpoint (U : QuietObstruction q d t δ)
    (PB : ThinProtectedBelow (o) d r t δ) (G : SourceGeometry (o) d d r t δ h)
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
  · exact fun {_ _ _} rv vl lj jk => nested_stops hreg U PB P S PS Seed Q (lh.trans_le G.bound) rv vl lj jk
  · intro n i x y e V H Md si rx xl
    rcases lt_or_ge (x i) s with xs | sx
    · exact P.fixed e V (S.longer.le.trans H.le) Md si rx xs
    rcases xl.eq_or_lt with E | E
    · exact Fix e V H Md si E
    exact Q.fixed e V H.le Md si sx E

/-- A landing strictly before the enclosing horizon is forced to keep
the enclosing root, unless its row roof is the immediate successor. -/
theorem nested_endpoint_room_fixes_root (U : QuietObstruction q d t δ)
    (PB : ThinProtectedBelow (o) d r t δ) (G : SourceGeometry (o) d d r t δ h)
    (P : PocketBelow d r s h δ) (S : SourceGeometry (o) d r s t δ l)
    (PS : RowGuard d s t δ) (Seed : ∃ p, p ≤ s ∧ AnyMotion (o) d p) (Mr : AnyMotion (o) d r)
    (Q : PocketBelow d s l l δ) (lh : l < h) (Level : PrefixLevel d h)
    {n i : ℕ} {x y : ℕ → Ω} (e : E n x y) (V : y n < δ) (si : i < n)
    (X : x i = l) (Y : l < y i) (Md : Marked (Response n x y E E) (y n) d d)
    {z : Ω} (yz : y i < z) (zh : z ≤ h) (zY : z < y n)
    (F : Finset Ω) (FL : ∀ v ∈ F, v < y n) :
    ∃ f, Response n x y E E F f ∧ (∀ v ∈ F, v ≤ d → f v = v) ∧ f r = r := by
  classical
  have ry := P.low.trans (S.longer.trans Y)
  let T := {r,y i,z} ∪ F
  have Sub : F ⊆ T := Finset.subset_union_right
  obtain ⟨_, H⟩ := nested_endpoint_position hreg U PB G P S PS Seed Mr Q lh Level e V si X Y Md
  obtain ⟨f, C, Z, Fr⟩ := H T (by
    intro b m
    simp only [T, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at m
    rcases m with (rfl | rfl | rfl) | m
    exacts [ry.trans (yz.trans zY), yz.trans zY, zY, FL _ m])
  have Rz := (show Reach r h from G.top.1).lower (ry.trans yz).le zh
  have Fz := C.keep _ _ _ Rz (fun _ _ => ⟨by simp [T], by simp [T]⟩)
  have H := (C.pin _ si.le (show y i ∈ T by simp [T])).trans X
  have L := H.symm.trans_lt (C.mono _ (by simp [T]) _ (by simp [T]) yz)
  have Frr := Fr.resolve_right fun E => L.not_ge (S.top.2 (E ▸ Fz))
  exact ⟨f, ⟨fun _ u _ v z => C.mono _ (Sub u) _ (Sub v) z,fun _ u z => C.fix _ (Sub u) z,
    fun _ i u => C.pin _ i (Sub u),fun _ u => C.bound _ (Sub u),
    fun _ _ _ e On => C.keep _ _ _ e (fun _ i => ⟨Sub (On _ i).1, Sub (On _ i).2⟩)⟩,
    fun _ z p => Z _ (Sub z) p, Frr⟩

#print axioms no_lift_plain
#print axioms no_lift_plain_from_seed
#print axioms no_lift_plain_top
#print axioms nested_stops
#print axioms nested_endpoint_fixes_base
#print axioms nested_endpoint_position
#print axioms nested_through_of_endpoint
#print axioms nested_endpoint_room_fixes_root
end LogicUnity.CrossRepo.DotJointPinsAccumulationNestedGlue
