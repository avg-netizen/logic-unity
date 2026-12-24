import LogicUnity.CrossRepo.DotEClosurePacketGeometry
import LogicUnity.CrossRepo.JointPinsClosureHorizonLayer
namespace LogicUnity.CrossRepo.DotEClosurePacketLayer
open JointPinsClosure DotEClosureSubcapCover DotEClosurePacketGeometry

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

structure PacketFarRoof (hreg:OmegaRegular Ω) (d r a w k c l t δ : Ω) : Prop where
  below : ProtectedBelow (botElem hreg) d r t δ
  cover : PacketCover hreg d r
  pin : ∃ b, b < r ∧ PinInterval d b
  roof : InteriorRoof (botElem hreg) d r a w k c t δ
  top : SourceGeometry (botElem hreg) d d r t δ l
  noAge : ∀ z, l < z → ¬Age d r z
  past : c < l
  active : AnyMotion (botElem hreg) d r

namespace PacketFarRoof
variable (B : PacketFarRoof hreg d r a w k c l t δ)
  (U : QuietObstruction q d t δ) (J : LeastObstructionBound δ)
include B U

omit U in
theorem band (cv : c < v) (vl : v ≤ l) (F : FiniteLayer c v) :
    PacketRoofBand hreg d r a w k c v t δ :=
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

end PacketFarRoof


theorem MaxPacketCover.far (X : MaxPacketCover hreg d r t δ)
    (U : QuietObstruction q d t δ) (J : LeastObstructionBound δ)
    (D : InteriorRoof (o) d r a w k c t δ)
    (G : SourceGeometry (o) d d r t δ l) (N : ∀ z, l < z → ¬Age d r z) :
    c < l ∧ AnyMotion (o) d r ∧ ¬FiniteLayer c l := by
  haveI : NoMaxOrder Ω := hreg.noMaxOrder
  have cl : c < l := by
    by_contra! lc
    have T := blockThrough_of_protected_limit hreg X.below G.top.1 N
    exact MaxPacketCover.no_seal hreg X U J D (long_pin_block_above_of_horizon_le hreg U D.above D.active T lc
      D.rows D.longPin D.reach D.lt D.first.lt D.second.lt D.bound)
  have ra := (show Reach r l from G.top.1).lower D.above.le (D.roof_lt.trans cl).le
  have M := (ChainActive.before hreg (.inr D.active) ra X.below.low.le).resolve_left X.below.low.ne'
  refine ⟨cl,M,fun F => ?_⟩
  have B : PacketNestedRoof hreg d r a w k c l t δ :=
    ⟨⟨X.below,X.cover,X.pin,D,G.top.1,G.bound,cl,F,M⟩,G,N⟩
  obtain ⟨j,K⟩ := exists_covBy_of_noMaxOrder l
  exact (G.longer.trans K.lt).not_ge
    (X.bounds j ((B.through hreg U J).to_below K) (B.cover_next hreg U K))

theorem gap_far_roof (Gap : (iterCore hreg 1).1 < coreLimit hreg) :
    ∃ q d t δ r l a w k c,
      δ ≤ (iterCore hreg 1).1 ∧ LeastObstructionBound δ ∧ QuietObstruction q d t δ ∧
      PriorPaths (o) q d t δ ∧ ¬PathSuccess (o) q d t δ ∧
      MaxPacketCover hreg d r t δ ∧ SourceGeometry (o) d d r t δ l ∧
      (∀ z, l < z → ¬Age d r z) ∧ InteriorRoof (o) d r a w k c t δ ∧
      c < l ∧ AnyMotion (o) d r ∧ ¬FiniteLayer c l := by
  obtain ⟨q,d,t,δ,S,J,U,_,P,No⟩ := first_path_in_gap hreg Gap
  obtain ⟨r,X⟩ := MaxPacketCover.exists_of_failure hreg U J No
  obtain ⟨l,G,N⟩ := X.below.at_limit_geometry hreg U J X.limit
  obtain ⟨a,w,k,c,D⟩ := X.below.interiorRoof hreg U J No
  exact ⟨q,d,t,δ,r,l,a,w,k,c,S,J,U,P,No,X,G,N,D,MaxPacketCover.far hreg X U J D G N⟩


theorem PacketFarRoof.after_limit (B : PacketFarRoof hreg d r a w k c l t δ)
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
      PriorPaths (o) q d t δ ∧ ¬PathSuccess (o) q d t δ ∧ MaxPacketCover hreg d r t δ ∧
      PacketFarRoof hreg d r a w k c l t δ ∧ LayerEnd c j ∧ j < l ∧ ReachParent r j ∧
      FixedBelow d j δ ∧ RowGuard d j t δ ∧ ¬IncomingPin d j := by
  obtain ⟨q,d,t,δ,r,l,a,w,k,c,S,J,U,P,No,X,G,N,D,cl,M,F⟩ := gap_far_roof hreg Gap
  have B : PacketFarRoof hreg d r a w k c l t δ :=
    ⟨X.below,X.cover,X.pin,D,G,N,cl,M⟩
  obtain ⟨j,jl,L⟩ := layer_end (show ¬NearLayer c l from
    fun H => F (H.resolve_left cl.le.not_gt))
  exact ⟨q,d,t,δ,r,l,a,w,k,c,j,S,J,U,P,No,X,B,L,B.after_limit hreg U J L jl⟩


#print axioms PacketFarRoof.fixed
#print axioms MaxPacketCover.far
#print axioms gap_far_roof
#print axioms gap_beyond_first_layer
end LogicUnity.CrossRepo.DotEClosurePacketLayer
