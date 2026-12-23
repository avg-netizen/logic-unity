import LogicUnity.CrossRepo.JointPinsClosureHorizonFar
import LogicUnity.CrossRepo.JointPinsClosureRootGuardTest

/-!
# Agreement up to the first limit after a nested roof

At an active, unpinned parent, the successor guard tests the last point of
its reach. On finite prefixes below that point we can stop a moved base even
though the parent still reaches further. For a fixed base, an earlier child
reaching the roof supplies the upper bound on its image.
-/

namespace LogicUnity.CrossRepo.JointPinsClosure

open JointPins JointPinsCoreLocation JointPinsStageOne JointPinsStageOneBarriers
  JointPinsStageOneParamThreshold JointPinsOpusRestart JointPinsSlidingDichotomy
  JointPinsRoom JointPinsParamClosureEquiv JointPinsLaneTwoSidedPin
  JointPinsFiniteGapRigidity JointPinsClosureFiniteRankAdvance JointPinsClosureStuckLimit
  JointPinsClosureLimitHorizon SubtleOmega
open JointPinsCoreHardWalls (reach_trans reach_le reach_refl reach_right_limit)
open JointPinsSlideDemandAndPrefixBridge (exists_covBy_of_noMaxOrder)

universe u
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω]
variable {a b c d p q r t w k l v j δ z₀ : Ω}
variable (hreg : OmegaRegular Ω)
local notation "o" => botElem hreg
open DotJointPinsReachLimitGeometryWindow DotJointPinsReachLimitCoreReduction
  DotJointPinsReachLimitRestoreOrigin
variable {n i : ℕ} {x y : ℕ → Ω} {m u : Ω}

/-- At a protected boundary we can test the greatest reach even on the active
branch. The test fixes the original base and works through the successor
guard at the new boundary. -/
theorem ProtectedBelow.test_last (P : ProtectedBelow (o) d r t δ)
    (U : QuietObstruction q d t δ) (G : SourceGeometry (o) d d r t δ l)
    (N : ∀ z, l < z → ¬Age d r z) (M : AnyMotion (o) d r) : BlockThrough d d l l := by
  haveI : NoMaxOrder Ω := hreg.noMaxOrder
  obtain ⟨b,K⟩ := exists_covBy_of_noMaxOrder r
  have bl := le_of_not_gt (K.2 G.longer)
  have Row := G.row.plain hreg P.no_incoming P.no_cofinal
  have Guard := Row.restrict P.low.le G.top.1 (G.bound.trans_lt U.base.bound) G.bound
    (.inr K) (QuietObstruction.safe_succ hreg U M K (bl.trans G.bound))
  have T := (Guard.last_test hreg U G.bound bl G.top).block (P.low.le.trans K.le)
  exact T.compose (blockThrough_of_protected_limit hreg P G.top.1 N)

/-- The part of a nested roof which is independent of the distance to the
greatest reach. -/
structure FarRoof (z₀ d r a w k c l t δ : Ω) : Prop where
  below : ProtectedBelow z₀ d r t δ
  cover : CofinalCover z₀ d r
  pin : ∃ b, b < r ∧ PinInterval d b
  roof : InteriorRoof z₀ d r a w k c t δ
  top : SourceGeometry z₀ d d r t δ l
  noAge : ∀ z, l < z → ¬Age d r z
  past : c < l
  active : AnyMotion z₀ d r

namespace FarRoof
variable (B : FarRoof (botElem hreg) d r a w k c l t δ)
  (U : QuietObstruction q d t δ) (J : LeastObstructionBound δ)
include B U

omit U in
theorem band (cv : c < v) (vl : v ≤ l) (F : FiniteLayer c v) :
    RoofBand (o) d r a w k c v t δ :=
  ⟨B.below,B.cover,B.pin,B.roof,(show Reach r l from B.top.top.1).lower
    (B.roof.above.trans (B.roof.roof_lt.trans cv)).le vl,vl.trans B.top.bound,cv,F,B.active⟩

theorem level : PrefixLevel d l :=
  blockThrough_self_to_prefixLevel (B.below.low.trans B.top.longer).le
    (B.below.test_last hreg U B.top B.noAge B.active)

omit U in
theorem guard : RowGuard d r t δ :=
  B.top.row.plain hreg B.below.no_incoming B.below.no_cofinal

include J in
theorem entry :
    ∃ u, r < u ∧ u ≤ a ∧ Reach u c ∧ MovingWindowFrom (o) d r r u t δ := by
  have D := B.roof
  obtain ⟨u,ru,Z,R⟩ := first_reaching D.above
  have ua := reach_le R
  have ul := ua.trans (D.roof_lt.le.trans B.past.le)
  have W : ReachParent r u :=
    ⟨ru,(show Reach r l from B.top.top.1).lower ru.le ul,Z⟩
  have A : ChainActive (o) d r := .inr B.active
  have ut := ul.trans B.top.bound
  exact ⟨u,ru,ua,reach_trans R D.reach,A,W,ru.le,ut,D.early.mono ua,D.rows.mono ua,
    fun _ _ _ _ H => skip_no_actual_move hreg U B.below le_rfl W A ru.le ut J
      (D.early.mono ua) (D.rows.mono ua) H⟩

include J in
theorem stop_before (L : LayerEnd c j) (jl : j ≤ l) (dv : d ≤ v) (vj : v < j)
    (jm : j ≤ m) : ChainStop d d v m := by
  rcases lt_or_ge c v with cv | vc
  · have F := (L.all _ vj).resolve_left cv.not_gt
    exact (B.band hreg cv (vj.le.trans jl) F).stop hreg U J dv le_rfl (vj.trans_le jm)
  haveI : NoMaxOrder Ω := hreg.noMaxOrder
  obtain ⟨b,K⟩ := exists_covBy_of_noMaxOrder c
  have bj := NearLayer.apart (NearLayer.step (NearLayer.of_le le_rfl) K) L.out
  exact (B.band hreg K.lt (bj.le.trans jl) ((FiniteLayer.base c).next K)).stop
    hreg U J dv (vc.trans K.le) (bj.trans_le jm)


/-- Once d is fixed, the row must respect the finite tail over c. -/
theorem finite_bound (e : E n x y) (s : i < n) (h : x i < y i) (H : c < y n)
    (Z : FixThrough d n x y) (Mr : Marked (Response n x y E E) (y n) r r)
    (cx : c ≤ x i) (F : FiniteLayer c (x i)) : False := by
  classical
  have T := B.roof.relative_roof hreg U B.below.low
  obtain ⟨A,L,W⟩ := (T.enlarge cx).finite F le_rfl
  obtain ⟨P,K,R⟩ := Mr
  have xn := h.trans (e.shape.right _ _ s le_rfl)
  have dc := B.below.low.trans (B.roof.above.trans B.roof.roof_lt)
  let G := {d,x i,y i} ∪ (A ∪ P)
  obtain ⟨f,Y,X⟩ := Z G (by
    intro z m
    simp only [G, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at m
    rcases m with (rfl | rfl | rfl) | m | m
    exacts [dc.trans H,xn,e.shape.right _ _ s le_rfl,(L _ m).trans_lt xn,K _ m])
  have fd := X d (by simp [G]) le_rfl
  have C : PosCopy (x n) d G f := ⟨Y.mono,fun _ m g => X _ m g.le,Y.bound,Y.keep⟩
  have fr := R _ _ Y (fun _ m => by simp [G,m])
  have fx := W _ (fun _ m => by simp [G,m]) _ _ C fd fr
  have yG : y i ∈ G := by simp [G]
  exact fx.not_gt ((Y.mono _ (by simp [G]) _ yG h).trans_eq (Y.pin _ s.le yG))

/-- For an output strictly below c the input must also be strictly below c. -/
theorem input_lt (e : E n x y) (s : i < n) (xc : x i < c) (H : c < y n)
    (Z : FixThrough d n x y) (Mr : Marked (Response n x y E E) (y n) r r) : y i < c := by
  classical
  by_contra! cy
  obtain ⟨A,L,W⟩ := B.roof.relative_roof hreg U B.below.low
  obtain ⟨P,K,R⟩ := Mr
  have dc := B.below.low.trans (B.roof.above.trans B.roof.roof_lt)
  let G := {d,c,y i} ∪ (A ∪ P)
  obtain ⟨f,Y,X⟩ := Z G (by
    intro z m
    simp only [G, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at m
    rcases m with (rfl | rfl | rfl) | m | m
    exacts [dc.trans H,H,e.shape.right _ _ s le_rfl,(L _ m).trans_lt H,K _ m])
  have fd := X d (by simp [G]) le_rfl
  have C : PosCopy (x n) d G f := ⟨Y.mono,fun _ m g => X _ m g.le,Y.bound,Y.keep⟩
  have fr := R _ _ Y (fun _ m => by simp [G,m])
  have fc := W _ (fun _ m => by simp [G,m]) _ _ C fd fr
  have yG : y i ∈ G := by simp [G]
  have fy : f c ≤ f (y i) := cy.eq_or_lt.elim (fun h => (congrArg f h).le)
    (fun h => (Y.mono _ (by simp [G]) _ yG h).le)
  exact xc.not_ge ((fc.trans fy).trans_eq (Y.pin _ s.le yG))

include J in
theorem agree (e : E n x y) (V : y n < δ) (s : i < n)
    (rx : r ≤ x i) (xc : x i < c) (H : c < y n)
    (Md : Marked (Response n x y E E) (y n) d d)
    (Z : FixThrough d n x y) (Mr : Marked (Response n x y E E) (y n) r r) : x i = y i := by
  classical
  refine (e.shape.le _ s.le).eq_or_lt.resolve_right fun h => ?_
  have yc := B.input_lt hreg U e s xc H Z Mr
  have ry := rx.trans_lt h
  have R := (show Reach r l from B.top.top.1).lower ry.le (yc.trans B.past).le
  obtain ⟨u,ru,ua,Ru,Y⟩ := B.entry hreg U J
  have ux : u ≤ x i := by
    by_contra! xu
    have un := ua.trans_lt (B.roof.roof_lt.trans H)
    have Mr' : SourceMark d r n x y := ⟨Mr,fun b P => (B.below.no_incoming ⟨b,P⟩).elim⟩
    rcases skip_window_fixed_or_escape hreg Y e V un.le (.inl un) s rx xu R
        (yc.le.trans B.roof.bound) Md Mr' with E' | X
    exacts [h.ne E', X.step.2 yc H]
  have D := B.roof
  have dr := B.below.low
  have qr := U.limit.1.trans dr
  have Q := U.quiet_at hreg (D.pin.active hreg D.active D.lt).choose_spec
    ((D.first.le.trans D.second.le).trans D.bound)
  have S := D.local_seal hreg U dr
  refine h.ne (S.hold hreg Q qr e s (qr.trans_le rx) xc.le ?_)
  intro F L
  obtain ⟨A,AL,T⟩ := D.relative_roof hreg U dr
  obtain ⟨W,WL,TW⟩ := Mr
  let G := {q,d,r,u,c,y i} ∪ (A ∪ (W ∪ F))
  have uc := reach_le Ru
  have rc := ru.trans_le uc
  obtain ⟨f,P,X⟩ := Z G (by
    intro z m
    simp only [G,Finset.mem_union,Finset.mem_insert,Finset.mem_singleton] at m
    rcases m with (rfl | rfl | rfl | rfl | rfl | rfl) | m | m | m
    exacts [qr.trans (rc.trans H),dr.trans (rc.trans H),rc.trans H,uc.trans_lt H,H,
      yc.trans H,(AL _ m).trans_lt H,WL _ m,(L _ m).trans_lt H])
  have fd := X d (by simp [G]) le_rfl
  have fr := TW _ _ P (fun _ m => by simp [G,m])
  have uG : u ∈ G := by simp [G]
  have yG : y i ∈ G := by simp [G]
  have fy := P.pin _ s.le yG
  have fu := fr.trans_lt (P.mono _ (by simp [G]) _ uG ru)
  have fuc := ((P.mono _ uG _ yG (ux.trans_lt h)).trans_eq fy).trans xc
  have R' : Reach (f u) (f c) := P.keep 0 _ _ Ru (fun _ _ => ⟨uG,by simp [G]⟩)
  have C : PosCopy (x n) d G f := ⟨P.mono,fun _ m g => X _ m g.le,P.bound,P.keep⟩
  have fc := le_antisymm (S.test.isolates S.low S.reach fu fuc.le R')
    (T _ (fun _ m => by simp [G,m]) _ _ C fd fr)
  have C' : PosCopy (x n) q G f :=
    ⟨P.mono,fun _ m g => X _ m (g.trans U.limit.1).le,P.bound,P.keep⟩
  have I : insert (y i) F ⊆ G := fun _ m => (Finset.mem_insert.mp m).elim
    (fun h => by simp [G,h]) (fun h => by simp [G,h])
  exact ⟨f,C'.restrict I,X _ (by simp [G]) U.limit.1.le,fy,fc⟩

include J in
theorem fixed (L : LayerEnd c j) (jl : j ≤ l) (e : E n x y) (V : y n < δ)
    (H : j ≤ y n) (Md : Marked (Response n x y E E) (y n) d d)
    (s : i < n) (dx : d ≤ x i) (xj : x i < j) : x i = y i := by
  have rj := B.roof.above.trans (B.roof.roof_lt.trans L.lt)
  rcases lt_or_ge (x i) r with xr | rx
  · exact B.below.fixed e V (rj.le.trans H) Md s dx xr
  refine (e.shape.le _ s.le).eq_or_lt.resolve_right fun m => ?_
  have Y := U.base.proper _ _ _ e V _ s (U.limit.1.le.trans dx)
    (xj.le.trans (jl.trans B.top.bound))
  have Z : FixThrough d n x y := by
    by_contra N
    obtain ⟨A,T,W⟩ := B.stop_before hreg U J L jl dx xj H
    obtain ⟨_,_,P,df,_,R,_⟩ := rising_replies hreg U e V s (dx.trans_lt m) Y Md N A T
    exact df.not_ge (W (Finset.Subset.refl _) P R)
  have yl := (B.level hreg U).blocks
    (age_motion (Z.relative_motion e s (B.below.low.trans_le rx) m)) (xj.le.trans jl)
  have ry := (rx.trans_lt m).le
  have Mr := (B.guard hreg e V s ry Y ((show Reach r l from B.top.top.1).lower ry yl) Md).1
  have H' := L.lt.trans_le H
  rcases L.all _ xj with xc | F
  · exact m.ne (B.agree hreg U J e V s rx xc H' Md Z Mr)
  exact B.finite_bound hreg U e s m H' Z Mr F.le F


theorem parent (L : LayerEnd c j) (jl : j ≤ l) : ReachParent r j := by
  have rj := B.roof.above.trans (B.roof.roof_lt.trans L.lt)
  refine ⟨rj,(show Reach r l from B.top.top.1).lower rj.le jl,?_⟩
  intro u ru uj R
  rcases L.all _ uj with uc | F
  · have D := B.roof.local_seal hreg U B.below.low
    exact L.lt.not_ge (D.test.isolates D.low D.reach ru uc.le R)
  obtain ⟨n,T⟩ := F
  cases n with
  | zero =>
    obtain rfl := iterSucc_zero.mp T
    exact no_step_of_reach R uj ⟨_,B.roof.second⟩
  | succ n =>
    obtain ⟨b,_,K⟩ := T
    exact no_step_of_reach R uj ⟨_,K⟩

omit U in
theorem levels (L : LayerEnd c j) (A : BlockThrough d r c c)
    (rv : r < v) (vj : v < j) : ∃ b, v ≤ b ∧ b < j ∧ PrefixLevel r b := by
  have rc := B.roof.above.trans B.roof.roof_lt
  rcases L.all _ vj with h | F
  · exact ⟨c,h.le,L.lt,A.level B.below.low rc.le⟩
  exact ⟨v,le_rfl,vj,((A.enlarge F.le).finite F le_rfl).level B.below.low rv.le⟩

end FarRoof

/-- Marked rows do not move earlier outputs across a cut, or within the
earlier part once the row's roof reaches the cut. -/
def FixedBelow (d j δ : Ω) : Prop :=
  ∀ ⦃n i : ℕ⦄ ⦃x y : ℕ → Ω⦄, E n x y → y n < δ → j ≤ y n →
    Marked (Response n x y E E) (y n) d d → i < n → d ≤ x i → x i < j → x i = y i

include hreg in
theorem FixedBelow.flat (H : FixedBelow d j δ) (U : QuietObstruction q d t δ)
    (jt : j ≤ t) (N : ¬Step j) : FlatRoof d j := by
  intro n x y e X Y i s g
  have V := Y.trans_lt (jt.trans_lt U.base.bound)
  have it := ((e.shape.right _ _ s le_rfl).trans_eq Y).le.trans jt
  have Md : Marked (Response n x y E E) (y n) d d := by
    by_contra M
    have A := QuietObstruction.exceptional hreg U e V s g it M
    exact N ⟨_, Y ▸ U.immediate hreg A.motion⟩
  intro m h
  rcases h.eq_or_lt with rfl | h
  · exact X.trans Y.symm
  rcases le_or_gt (x m) d with dx | dx
  · have R := (U.limit.reach hreg U.lt.le).2.lower g it
    exact (RowGuard.base U e V s g it R Md).2 m h.le dx
  exact H e V Y.ge Md h dx.le (((e.shape.le _ h.le).trans_lt
    (e.shape.right _ _ h le_rfl)).trans_eq Y)

include hreg in
theorem FixedBelow.further (H : FixedBelow d j δ) (U : QuietObstruction q d t δ)
    (dj : d < j) (jt : j ≤ t) (N : ¬Step j) (K : j ⋖ v) : Reach j v :=
  (next_iff K).mpr ((H.flat hreg U jt N).recurrent_of_limit dj
    ((U.limit.reach hreg U.lt.le).2.lower dj.le jt) N)

theorem FixedBelow.row (H : FixedBelow d j δ)
    (P : ReachParent p j) (R : RowGuard d p t δ) (dp : d ≤ p) :
    RowGuard d j t δ := by
  intro n x y i e V s g v T Md
  have ji := g.trans_lt (e.shape.right _ _ s le_rfl)
  have W := R e V s (P.lt.le.trans g) v (reach_trans P.reach T) Md
  have A (m) (h : m ≤ i) (z : x m < j) : x m = y m := by
    rcases le_or_gt (x m) p with q | q
    · exact W.2 _ (h.trans s.le) q
    exact H e V ji.le Md (h.trans_lt s) (dp.trans q.le) z
  have gx : j ≤ x i := le_of_not_gt fun z => g.not_gt ((A i le_rfl z).symm.trans_lt z)
  have M := P.mark e s gx T W.1
  refine ⟨M,fun m h a => ?_⟩
  rcases a.eq_or_lt with E' | z
  · exact marked_finite e M h (E'.symm ▸ FiniteLayer.base _)
  exact A m (le_of_not_gt fun g => z.not_ge (gx.trans (e.shape.left _ _ g h).le)) z


theorem FarRoof.after_limit (B : FarRoof (o) d r a w k c l t δ)
    (U : QuietObstruction q d t δ) (J : LeastObstructionBound δ)
    (L : LayerEnd c j) (jl : j ≤ l) :
    j < l ∧ ReachParent r j ∧ FixedBelow d j δ ∧ RowGuard d j t δ ∧ ¬IncomingPin d j := by
  haveI : NoMaxOrder Ω := hreg.noMaxOrder
  have N : ¬Step j := by
    rintro ⟨b,K⟩
    obtain ⟨v,bv,vj⟩ := L.limit hreg K.lt
    exact K.2 bv vj
  have F : FixedBelow d j δ := fun _ _ _ _ => B.fixed hreg U J L jl
  have P := B.parent hreg U L jl
  have W := F.row P (B.guard hreg) B.below.low.le
  obtain ⟨v,K⟩ := exists_covBy_of_noMaxOrder j
  have R := F.further hreg U (B.below.low.trans P.lt) (jl.trans B.top.bound) N K
  refine ⟨K.lt.trans_le (B.top.top.2 (reach_trans P.reach R)),P,F,W,?_⟩
  rintro ⟨b,Q⟩
  have rb := B.below.source_above P.lt.le Q.low Q.reach
  rcases rb.eq_or_lt with rfl | rb
  · exact B.below.no_cofinal Q.cofinal
  exact P.gap _ rb Q.lt Q.reach

theorem gap_beyond_first_layer (Gap : (iterCore hreg 1).1 < coreLimit hreg) :
    ∃ q d t δ r l a w k c j,
      δ ≤ (iterCore hreg 1).1 ∧ LeastObstructionBound δ ∧ QuietObstruction q d t δ ∧
      PriorPaths (o) q d t δ ∧ ¬PathSuccess (o) q d t δ ∧ MaxCofinalCover (o) d r t δ ∧
      FarRoof (o) d r a w k c l t δ ∧ LayerEnd c j ∧ j < l ∧ ReachParent r j ∧
      FixedBelow d j δ ∧ RowGuard d j t δ ∧ ¬IncomingPin d j := by
  obtain ⟨q,d,t,δ,r,l,a,w,k,c,S,J,U,P,No,X,G,N,D,cl,M,F⟩ := gap_far_roof hreg Gap
  have B : FarRoof (o) d r a w k c l t δ :=
    ⟨X.below,X.cover,X.pin,D,G,N,cl,M⟩
  obtain ⟨j,jl,L⟩ := layer_end (show ¬NearLayer c l from
    fun H => F (H.resolve_left cl.le.not_gt))
  exact ⟨q,d,t,δ,r,l,a,w,k,c,j,S,J,U,P,No,X,B,L,B.after_limit hreg U J L jl⟩

#print axioms ProtectedBelow.test_last
#print axioms FarRoof.fixed
#print axioms FixedBelow.further
#print axioms gap_beyond_first_layer

end LogicUnity.CrossRepo.JointPinsClosure
