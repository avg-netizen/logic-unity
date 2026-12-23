import LogicUnity.CrossRepo.DotJointPinsAccumulationEqualHorizon
namespace LogicUnity.CrossRepo.DotJointPinsAccumulationRelativeObstruction
open JointPins JointPinsCoreLocation JointPinsClosure SubtleOmega
open JointPinsClosureStuckLimit (QuietObstruction)
open JointPinsSlideDemandAndPrefixBridge (exists_covBy_of_noMaxOrder)
open JointPinsCoreHardWalls (reach_le reach_trans)
open JointPinsFiniteGapRigidity
open JointPinsRoom
open JointPinsSlidingDichotomy (PosCopy)
open DotJointPinsReachLimitGeometryWindow
open DotJointPinsAccumulationPocketBelow DotJointPinsAccumulationRelativeBoundary
open DotJointPinsAccumulationRelativeThrough DotJointPinsAccumulationSafeRootRestore
universe u
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω]
variable (hreg : OmegaRegular Ω)
local notation "o" => botElem hreg
variable {q d t δ r s h l : Ω}

def RelativeHorizonStops (d r s l : Ω) : Prop :=
  ∀ ⦃v j k⦄, s ≤ v → v ≤ l → l < j → j < k → ChainStop d r v k

def RelativeHorizonFixed (d s l δ : Ω) : Prop :=
  ∀ ⦃n i : ℕ⦄ ⦃x y : ℕ → Ω⦄, E n x y → y n < δ → l < y n →
    Marked (Response n x y E E) (y n) d d →
    i < n → s ≤ x i → x i ≤ l → x i = y i

theorem relative_through_of_controls (P : PocketBelow d r s h δ)
    (S : SourceGeometry (o) d r s t δ l) (lh : l < h) (Lev : PrefixLevel r l)
    (Stop : RelativeHorizonStops d r s l) (Fix : RelativeHorizonFixed d s l δ) :
    PocketThrough d r l h δ := by
  refine ⟨P.low.trans S.longer, lh, Lev, ?_, ?_, ?_⟩
  · intro u z ru ul R
    rcases lt_or_ge u s with us | su
    · exact (P.closed ru us R).le.trans S.longer.le
    exact S.top.2 (reach_trans ((show Reach s l from S.top.1).lower su ul) R)
  · intro v j K rv vl lj jK
    rcases lt_or_ge v s with vs | sv
    · exact P.stop rv vs (S.longer.le.trans lj.le) (.inl jK)
    exact Stop sv vl lj jK
  · intro n i x y e V ly Md si rx xl
    rcases lt_or_ge (x i) s with xs | sx
    · exact P.fixed e V (S.longer.le.trans ly.le) Md si rx xs
    exact Fix e V ly Md si sx xl

theorem stop_floor (K : l ⋖ b) (J : b ⋖ c) :
    RelativeHorizonStops d r s l ↔ ∀ v, s ≤ v → v ≤ l → ChainStop d r v c := by
  constructor
  · exact fun H _ sv vl => H sv vl K.lt J.lt
  intro H v j k sv vl lj jk
  obtain ⟨A, AL, AT⟩ := H v sv vl
  have bj := le_of_not_gt (K.2 lj)
  have ck := le_of_not_gt (J.2 (bj.trans_lt jk))
  exact ⟨A, fun _ z => (AL _ z).trans_le ck, AT⟩

def JumpsAfter (d a v k : Ω) : Prop :=
  ∀ F : Finset Ω, (∀ z ∈ F, z < k) →
    ∃ b f, PosCopy b d F f ∧ a < f d ∧ Reach (f d) v

/-- A stop obstruction at a proper active component cannot consist of
small displacements of the base. Every finite test admits a copy that
jumps strictly past the safe successor and still reaches the input. -/
theorem failed_relative_stop_jumps (U : QuietObstruction q d t δ)
    (PB : ThinProtectedBelow (o) d r t δ) (G : SourceGeometry (o) d d r t δ h)
    (P : PocketBelow d r s h δ) (S : SourceGeometry (o) d r s t δ l)
    (Ms : AnyMotion (o) d s) (lh : l ≤ h) (lt : l < t)
    {k b c v : Ω} (K : s ⋖ k) (B : l ⋖ b) (C : b ⋖ c)
    (sv : s ≤ v) (vl : v ≤ l) (NS : ¬ChainStop d r v c) :
    JumpsAfter d k v c := by
  classical
  have kl := le_of_not_gt (K.2 S.longer)
  have bt := le_of_not_gt (B.2 lt)
  have ds := PB.low.trans P.low
  have Guard := (relative_cut_plain hreg U PB G P (S.longer.trans_le lh)).restrict ds.le S.top.1
    (S.bound.trans_lt U.base.bound) S.bound (.inr K)
    (QuietObstruction.safe_succ hreg U Ms K (kl.trans S.bound))
  obtain ⟨A, AL, AT⟩ := Guard.last_test hreg U S.bound kl S.top
  intro F FL
  let T := {d,s,l,b} ∪ (A ∪ F)
  have TL : ∀ z ∈ T, z < c := by
    intro z m
    simp only [T,Finset.mem_union,Finset.mem_insert,Finset.mem_singleton] at m
    rcases m with (rfl | rfl | rfl | rfl) | m | m
    exacts [ds.trans (S.longer.trans (B.lt.trans C.lt)),S.longer.trans (B.lt.trans C.lt),
      B.lt.trans C.lt,C.lt,(AL _ m).trans_lt (B.lt.trans C.lt),FL _ m]
  have H : ∃ a f, PosCopy a d T f ∧ r < f d ∧ Reach (f d) v := by
    by_contra N
    apply NS
    refine ⟨T, TL, ?_⟩
    intro F a f I Q R
    by_contra df
    exact N ⟨a,f,Q.restrict I,lt_of_not_ge df,R⟩
  obtain ⟨a,f,Q,rf,R⟩ := H
  have sf := le_of_not_gt fun fs => sv.not_gt (P.closed rf fs R)
  have fs := sf.trans (Q.mono _ (by simp [T]) _ (by simp [T]) ds).le
  refine ⟨a,f,Q.restrict (fun _ m => by simp [T,m]),?_ ,R⟩
  by_contra! fk
  have Fl := AT T (fun _ z => by simp [T,z]) _ _ Q fs fk
  have Dj := (U.limit.reach hreg U.lt.le).2.lower (ds.trans (S.longer.trans B.lt)).le bt
  have FJ : Reach (f d) (f b) := Q.keep _ _ _ Dj (fun _ _ => ⟨by simp [T],by simp [T]⟩)
  have top := S.top.2 (reach_trans ((show Reach s l from S.top.1).lower sf
    ((reach_le R).trans vl)) FJ)
  exact (Fl.trans_lt (Q.mono _ (by simp [T]) _ (by simp [T]) B.lt)).not_ge top

theorem maximal_proper_relative_obstruction (U : QuietObstruction q d t δ)
    (PB : ThinProtectedBelow (o) d r t δ) (G : SourceGeometry (o) d d r t δ h)
    (P : PocketBelow d r s h δ) (S : SourceGeometry (o) d r s t δ l)
    (Ms : AnyMotion (o) d s) (lh : l < h) (Lev : PrefixLevel r l)
    (Max : ∀ z, PocketBelow d r z h δ → z ≤ s) :
    ¬RelativeHorizonFixed d s l δ ∨
    ∃ k b c v, s ⋖ k ∧ l ⋖ b ∧ b ⋖ c ∧ k < v ∧ v ≤ l ∧ JumpsAfter d k v c := by
  classical
  by_cases Fix : RelativeHorizonFixed d s l δ
  · right
    haveI : NoMaxOrder Ω := hreg.noMaxOrder
    obtain ⟨k,K⟩ := exists_covBy_of_noMaxOrder s
    obtain ⟨b,B⟩ := exists_covBy_of_noMaxOrder l
    obtain ⟨c,C⟩ := exists_covBy_of_noMaxOrder b
    have X : ¬RelativeHorizonStops d r s l := fun Stop =>
      (S.longer.trans B.lt).not_ge (Max _ (PocketBelow.of_through
        (relative_through_of_controls hreg P S lh Lev Stop Fix) B))
    rw [stop_floor B C] at X
    push Not at X
    obtain ⟨v,sv,vl,Fail⟩ := X
    have H := failed_relative_stop_jumps hreg U PB G P S Ms lh.le (lh.trans_le G.bound) K B C sv vl Fail
    obtain ⟨_, f, _, z, R⟩ := H ∅ (by simp)
    exact ⟨k,b,c,v,K,B,C,z.trans_le (reach_le R),vl,H⟩
  exact .inl Fix

/-- If the relative stops pass, a high offending row cannot cross the
cap. All its requested finite replies can fix the original base and
the cap simultaneously. This leaves a genuine motion below that cap. -/
theorem high_marker_failure_has_fixed_cap (U : QuietObstruction q d t δ)
    (PB : ThinProtectedBelow (o) d r t δ) (G : SourceGeometry (o) d d r t δ h)
    (P : PocketBelow d r s h δ) (S : SourceGeometry (o) d r s t δ l)
    (Ms : AnyMotion (o) d s) (Mr : AnyMotion (o) d r)
    (lh : l ≤ h) (Lev : PrefixLevel r l) (Outer : PrefixLevel d h)
    (Stop : RelativeHorizonStops d r s l)
    {n i : ℕ} {x y : ℕ → Ω} (e : E n x y) (V : y n < δ) (si : i < n)
    (sx : s ≤ x i) (xl : x i ≤ l) {b : Ω} (B : l ⋖ b) (bY : b < y n)
    (Md : Marked (Response n x y E E) (y n) d d) (M : x i < y i) :
    y i ≤ l ∧ ∀ F, (∀ z ∈ F, z < y n) →
      ∃ f, Response n x y E E F f ∧ (∀ z ∈ F, z ≤ d → f z = z) ∧ f l = l := by
  classical
  haveI : NoMaxOrder Ω := hreg.noMaxOrder
  have rx := P.low.le.trans sx
  have ds := PB.low.trans P.low
  have dy := (PB.low.trans_le rx).trans M
  have yY := e.shape.right _ _ si le_rfl
  have yt := U.base.proper _ _ _ e V _ si (U.limit.1.le.trans (PB.low.le.trans rx)) (xl.trans S.bound)
  have Fix : FixThrough d n x y := by
    by_contra No
    obtain ⟨A, AL, AT⟩ := Stop sx xl B.lt bY
    obtain ⟨r', K⟩ := exists_covBy_of_noMaxOrder r
    have r's := le_of_not_gt (K.2 P.low)
    have D := QuietObstruction.direct hreg U (Mr.choose_spec.trim K) (r's.trans (S.longer.le.trans S.bound))
    let T := {d,r,r',y i} ∪ A
    obtain ⟨f, _, W, db, _, R, Fy⟩ := rising_replies hreg U e V si dy yt Md No T (by
      intro z m
      simp only [T, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at m
      rcases m with (rfl | rfl | rfl | rfl) | m
      exacts [dy.trans yY,(rx.trans_lt M).trans yY,r's.trans_lt ((sx.trans_lt M).trans yY),yY,AL _ m])
    have Fd := le_antisymm (AT Finset.subset_union_right W R) (PB.source_above rx db R)
    have Pin : DirectPin r (f r) (f r') := Fd ▸ D.map W (by simp [T]) (by simp [T]) (by simp [T])
    have fr := W.mono _ (by simp [T]) _ (by simp [T]) PB.low
    rw [Fd] at fr
    have fh := (W.mono _ (by simp [T]) _ (by simp [T]) (rx.trans_lt M)).trans_eq Fy
    exact no_pin_from_enclosing_root hreg U PB G fr ((fh.trans_le xl).trans_le lh) ⟨PB.low,fr,_,Pin⟩
  have yh : y i < h := by
    by_contra! hy
    obtain ⟨A, AL, AT⟩ := Outer
    let T := {h,y i} ∪ A
    obtain ⟨f,C,Z⟩ := Fix T (by
      intro z m
      simp only [T,Finset.mem_union,Finset.mem_insert,Finset.mem_singleton] at m
      rcases m with (rfl | rfl) | m
      exacts [hy.trans_lt yY,yY,(AL _ m).trans_lt (hy.trans_lt yY)])
    have W : PosCopy (x n) d T f := ⟨C.mono,fun _ m z => Z _ m z.le,C.bound,C.keep⟩
    have Fh := AT T Finset.subset_union_right _ _ _ W Z
    have Fy := C.pin _ si.le (show y i ∈ T by simp [T])
    rcases hy.eq_or_lt with E | E
    · exact (M.trans_eq E.symm).not_ge (Fh.trans_eq ((congrArg f E).trans Fy))
    exact lh.not_gt (Fh.trans_lt (((W.mono _ (by simp [T]) _ (by simp [T]) E).trans_eq Fy).trans_le xl))
  have yl : y i ≤ l := le_of_not_gt fun Y =>
    no_fixed_base_relative_cap_crossing hreg U PB G Mr (P.low.trans S.longer) lh Lev
      e V si rx xl Y yh.le Md Fix
  have PS := relative_cut_plain hreg U PB G P (S.longer.trans_le lh)
  have sy := sx.trans_lt M
  have Ry := (show Reach s l from S.top.1).lower sy.le yl
  obtain ⟨A, AL, AT⟩ := (PS e V si sy.le yt Ry Md).1
  obtain ⟨k,K⟩ := exists_covBy_of_noMaxOrder s
  have kl := le_of_not_gt (K.2 S.longer)
  have Guard := PS.restrict ds.le S.top.1 (S.bound.trans_lt U.base.bound) S.bound (.inr K)
    (QuietObstruction.safe_succ hreg U Ms K (kl.trans S.bound))
  obtain ⟨T, TL, TT⟩ := Guard.last_test hreg U S.bound kl S.top
  refine ⟨yl, ?_⟩
  intro F FL
  let W := {d,s,l,y i} ∪ (A ∪ T ∪ F)
  have Sub : F ⊆ W := fun _ z => by simp [W,z]
  obtain ⟨f,C,Z⟩ := Fix W (by
    intro z m
    simp only [W,Finset.mem_union,Finset.mem_insert,Finset.mem_singleton] at m
    rcases m with (rfl | rfl | rfl | rfl) | (m | m) | m
    exacts [dy.trans yY,sy.trans yY,B.lt.trans bY,yY,AL _ m,(TL _ m).trans_lt (B.lt.trans bY),FL _ m])
  have CP : PosCopy (x n) d W f := ⟨C.mono,fun _ m z => Z _ m z.le,C.bound,C.keep⟩
  have Fs := AT _ _ C (fun _ b => by simp [W,b])
  have Fd := (Z _ (show d ∈ W by simp [W]) le_rfl).le.trans (ds.le.trans K.le)
  have Fl := TT W (fun _ z => by simp [W,z]) _ _ CP Fs Fd
  have Fy := C.pin _ si.le (show y i ∈ W by simp [W])
  have fs := ((C.mono _ (by simp [W]) _ (by simp [W]) sy).trans_eq Fy).le.trans xl
  have Rf := C.keep _ _ _ (show Reach s l from S.top.1) (fun _ _ => ⟨by simp [W],by simp [W]⟩)
  have FL' := le_antisymm (S.top.2 (reach_trans ((show Reach s l from S.top.1).lower Fs fs) Rf)) Fl
  exact ⟨f, ⟨fun _ u _ v z => C.mono _ (Sub u) _ (Sub v) z,fun _ u z => C.fix _ (Sub u) z,
    fun _ i u => C.pin _ i (Sub u),fun _ u => C.bound _ (Sub u),
    fun _ _ _ e On => C.keep _ _ _ e (fun _ j => ⟨Sub (On _ j).1, Sub (On _ j).2⟩)⟩,
    fun _ z p => Z _ (Sub z) p, FL'⟩

/-- A high marker failure with working stops gives an actual motion
at the inner cap, not just nonuniqueness of copies. The cap is inactive. -/
theorem high_marker_failure_motion_at_cap (U : QuietObstruction q d t δ)
    (PB : ThinProtectedBelow (o) d r t δ) (G : SourceGeometry (o) d d r t δ h)
    (P : PocketBelow d r s h δ) (S : SourceGeometry (o) d r s t δ l)
    (Ms : AnyMotion (o) d s) (Mr : AnyMotion (o) d r)
    (lh : l ≤ h) (Lev : PrefixLevel r l) (Outer : PrefixLevel d h)
    (Stop : RelativeHorizonStops d r s l)
    {n i : ℕ} {x y : ℕ → Ω} (e : E n x y) (V : y n < δ) (si : i < n)
    (sx : s ≤ x i) (xl : x i ≤ l) {b : Ω} (B : l ⋖ b) (bY : b < y n)
    (Md : Marked (Response n x y E E) (y n) d d) (M : x i < y i) :
    Motion q l (x i) (y i) ∧ ¬AnyMotion (o) d l := by
  classical
  obtain ⟨Y, Reply⟩ := high_marker_failure_has_fixed_cap hreg U PB G P S Ms Mr lh Lev
    Outer Stop e V si sx xl B bY Md M
  have qx := U.limit.1.trans (PB.low.trans_le (P.low.le.trans sx))
  have Ql := qx.trans_le xl
  have ly := B.lt.trans bY
  have YY : y i < l := Y.lt_of_ne fun E => by
    obtain ⟨f, P, _, Fl⟩ := Reply {l} (by
      intro z m
      obtain rfl := Finset.mem_singleton.mp m
      exact ly)
    have G : y i ∈ ({l} : Finset Ω) := by simp [E]
    exact M.ne ((P.pin _ si.le G).symm.trans ((congrArg f E).trans (Fl.trans E.symm)))
  have Mot : Motion q l (x i) (y i) := by
    refine ⟨M,unfold_E.mpr ⟨trip_shape qx M.le YY,?_⟩⟩
    intro F low
    let T := {q,y i,l} ∪ F
    have Sub : F ⊆ T := Finset.subset_union_right
    obtain ⟨f,P,Z,Fl⟩ := Reply T (by
      intro z m
      simp only [T, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at m
      rcases m with (rfl | rfl | rfl) | m
      exacts [Ql.trans ly,e.shape.right _ _ si le_rfl,ly,(low _ m).trans ly])
    refine ⟨f,fun _ u _ v L => P.mono _ (Sub u) _ (Sub v) L,
      fun _ u L => Z _ (Sub u) (L.le.trans U.limit.1.le), ?_,
      fun _ u => (P.mono _ (Sub u) _ (show l ∈ T by simp [T]) (show _ < l from low _ u)).trans_eq Fl,
      fun _ _ _ e' On => P.keep _ _ _ e' (fun _ b => ⟨Sub (On _ b).1,Sub (On _ b).2⟩)⟩
    intro j D z
    interval_cases j
    exacts [Z _ (Sub z) U.limit.1.le,P.pin _ si.le (Sub z),(lt_irrefl _ (low _ z)).elim]
  refine ⟨Mot,?_⟩
  intro A
  have Quiet := U.quiet_at hreg A.choose_spec S.bound
  exact M.ne (Quiet _ _ _ Mot.2 rfl 1 (by decide) qx.le)

/-- A stop jump transports the actual short pin out of the old base.
Its new source strictly exceeds the safe successor. It cannot have an
ordinary row, on any of the finite tests witnessing the jump. -/
theorem jumps_expose_nonordinary_source (U : QuietObstruction q d t δ)
    (PB : ThinProtectedBelow (o) d r t δ) (G : SourceGeometry (o) d d r t δ h) (P : PocketBelow d r s h δ)
    (S : SourceGeometry (o) d r s t δ l) (Ms : AnyMotion (o) d s) (lh : l < h)
    {k b c v : Ω} (K : s ⋖ k) (B : l ⋖ b) (C : b ⋖ c)
    (vl : v ≤ l) (J : JumpsAfter d k v c)
    (F : Finset Ω) (FL : ∀ z ∈ F, z < c) :
    ∃ a f, PosCopy a d F f ∧ k < f d ∧ Reach (f d) v ∧ f d < l ∧
      ¬RowGuard d (f d) t δ ∧
      (SourceRow (o) d (f d) t δ → AnyMotion (o) d (f d)) := by
  classical
  have ds := PB.low.trans P.low
  have kl := le_of_not_gt (K.2 S.longer)
  have Pin := QuietObstruction.direct hreg U (Ms.choose_spec.trim K) (kl.trans S.bound)
  let T := {d,s,k,b} ∪ F
  obtain ⟨a,f,Q,Jf,R⟩ := J T (by
    intro z m
    simp only [T,Finset.mem_union,Finset.mem_insert,Finset.mem_singleton] at m
    rcases m with (rfl | rfl | rfl | rfl) | m
    exacts [ds.trans (S.longer.trans (B.lt.trans C.lt)), S.longer.trans (B.lt.trans C.lt),
      kl.trans_lt (B.lt.trans C.lt), C.lt, FL _ m])
  have df := (ds.trans K.lt).trans Jf
  have sf := K.lt.trans Jf
  have Rf := (show Reach s l from S.top.1).lower sf.le ((reach_le R).trans vl)
  have Dj := (U.limit.reach hreg U.lt.le).2.lower (ds.trans (S.longer.trans B.lt)).le
    ((le_of_not_gt (B.2 lh)).trans G.bound)
  have FJ : Reach (f d) (f b) := Q.keep _ _ _ Dj (fun _ _ => ⟨by simp [T],by simp [T]⟩)
  have Cap := S.top.2 (reach_trans Rf FJ)
  have fk := (Q.mono _ (by simp [T]) _ (by simp [T]) (kl.trans_lt B.lt)).trans_le Cap
  have fs := (Q.mono _ (by simp [T]) _ (by simp [T]) K.lt).trans fk
  have dS := Q.mono _ (by simp [T]) _ (by simp [T]) ds
  have Pin' := Pin.map Q (by simp [T]) (by simp [T]) (by simp [T])
  have Bad : ¬RowGuard d (f d) t δ := by
    intro Ordinary
    have Md : Marked (Response 1 (cons (f d) (fun _ => f k))
        (cons (f s) (fun _ => f k)) E E) (f k) d d := by
      refine ⟨{d}, ?_, ?_⟩
      · intro z m
        obtain rfl := Finset.mem_singleton.mp m
        exact df.trans (dS.trans (Q.mono _ (by simp [T]) _ (by simp [T]) K.lt))
      intro F' g E Z
      exact (E.fix _ (Z (Finset.mem_singleton_self d)) df).ge
    have H := Ordinary Pin' (fk.trans (S.bound.trans_lt U.base.bound))
      (i:=0) (by decide) dS.le (fs.le.trans S.bound) Pin'.reach Md
    exact dS.ne (H.2 0 (by decide) le_rfl)
  exact ⟨a,f,Q.restrict Finset.subset_union_right,Jf,R,dS.trans fs,Bad,
    fun H => of_not_not fun N => Bad (H.ordinary hreg N df)⟩

/-- A persistent stop jump has a least uniform ceiling. At that ceiling
either every finite support can realize the same base image, or strict
images accumulate cofinally at a nonstep boundary. -/
theorem least_jump_ceiling {k v c : Ω} (H : JumpsAfter d k v c) :
    ∃ a, k < a ∧ a ≤ v ∧
      ((∀ F : Finset Ω, (∀ z ∈ F, z < c) →
        ∃ b f, PosCopy b d F f ∧ f d = a ∧ Reach (f d) v) ∨
       (¬Step a ∧ ∀ w < a, ∀ F : Finset Ω, (∀ z ∈ F, z < c) →
        ∃ b f, PosCopy b d F f ∧ k < f d ∧ w < f d ∧ f d < a ∧ Reach (f d) v)) := by
  classical
  let Good : Set Ω := {u | ∀ F : Finset Ω, (∀ z ∈ F, z < c) →
    ∃ b f, PosCopy b d F f ∧ k < f d ∧ f d ≤ u ∧ Reach (f d) v}
  have V : v ∈ Good := by
    intro F FL
    obtain ⟨b,f,Q,A,R⟩ := H F FL
    exact ⟨b,f,Q,A,reach_le R,R⟩
  obtain ⟨a,A,Min⟩ := (@wellFounded_lt Ω _ _).has_min Good ⟨v,V⟩
  have av := le_of_not_gt (Min _ V)
  have ka : k < a := by
    obtain ⟨b,f,Q,kf,fa,R⟩ := A ∅ (by simp)
    exact kf.trans_le fa
  refine ⟨a,ka,av,?_⟩
  by_cases Exact : ∀ F : Finset Ω, (∀ z ∈ F, z < c) →
      ∃ b f, PosCopy b d F f ∧ f d = a ∧ Reach (f d) v
  · exact .inl Exact
  push Not at Exact
  obtain ⟨T,TL,NT⟩ := Exact
  have Strict (w) (wa : w < a) (F : Finset Ω) (FL : ∀ z ∈ F, z < c) :
      ∃ b f, PosCopy b d F f ∧ k < f d ∧ w < f d ∧ f d < a ∧ Reach (f d) v := by
    have NW : w ∉ Good := fun L => Min _ L wa
    change ¬(∀ B : Finset Ω, (∀ z ∈ B, z < c) →
      ∃ b f, PosCopy b d B f ∧ k < f d ∧ f d ≤ w ∧ Reach (f d) v) at NW
    push Not at NW
    obtain ⟨B,BL,NB⟩ := NW
    let U := F ∪ T ∪ B
    obtain ⟨b,f,Q,kf,fa,R⟩ := A U (fun z m =>
      (Finset.mem_union.mp m).elim (fun u => (Finset.mem_union.mp u).elim (FL z) (TL z)) (BL z))
    have I : F ⊆ U := fun _ z => by simp [U,z]
    have IT : T ⊆ U := fun _ z => by simp [U,z]
    have IB : B ⊆ U := fun _ z => by simp [U,z]
    have WF : w < f d := lt_of_not_ge fun W => NB _ _ (Q.restrict IB) kf W R
    exact ⟨b,f,Q.restrict I,kf,WF,fa.lt_of_ne (fun E => NT _ _ (Q.restrict IT) E R),R⟩
  refine .inr ⟨?_, Strict⟩
  rintro ⟨b,K⟩
  obtain ⟨_,_,_,_,W,L,_⟩ := Strict b K.lt ∅ (by simp)
  exact K.2 W L

#print axioms relative_through_of_controls
#print axioms stop_floor
#print axioms failed_relative_stop_jumps
#print axioms maximal_proper_relative_obstruction
#print axioms high_marker_failure_has_fixed_cap
#print axioms high_marker_failure_motion_at_cap
#print axioms jumps_expose_nonordinary_source
#print axioms least_jump_ceiling
end LogicUnity.CrossRepo.DotJointPinsAccumulationRelativeObstruction
