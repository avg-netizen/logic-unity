import LogicUnity.CrossRepo.DotJointPinsAccumulationInnerAtHorizon

namespace LogicUnity.CrossRepo.DotJointPinsAccumulationHorizonRows
open JointPinsClosure DotJointPinsAccumulationInnerStops DotJointPinsAccumulationGlue DotJointPinsAccumulationInnerAtHorizon

open JointPins JointPinsCoreLocation JointPinsStageOne JointPinsStageOneBarriers
  JointPinsStageOneParamThreshold JointPinsOpusRestart JointPinsSlidingDichotomy
  JointPinsRoom JointPinsParamClosureEquiv JointPinsLaneTwoSidedPin
open JointPinsCutPrefixLowering (replacePrefix)
open JointPinsSlideDemandAndPrefixBridge (exists_covBy_of_noMaxOrder)
open SubtleOmega

universe u
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω]
variable {a b c c₀ d p q t : Ω} {n : ℕ} {x y z : ℕ → Ω}
variable (hreg : OmegaRegular Ω)
local notation "o" => botElem hreg

open JointPinsClosureStuckLimit (QuietObstruction)
variable {r r₀ δ : Ω} {i : ℕ} {F : Finset Ω} {f : Ω → Ω}
variable {u w v : Ω}
open JointPinsFiniteGapRigidity
variable {j k l : Ω}
variable {s' z' y' : Ω}
open JointPinsCoreHardWalls (reach_trans reach_le reach_refl reach_right_limit)
open JointPinsClosureClusterSite (EarlierEnds)
variable {α β χ : Ω}
open DotJointPinsReachLimitEarlyGeometry DotJointPinsReachLimitGeometryWindow
  DotJointPinsReachLimitPlan DotJointPinsReachLimitPlanLower DotJointPinsReachLimitPlanPinnedFix
  DotJointPinsReachLimitRowsOnlyRepair DotJointPinsReachLimitRowsOnlyLeastCase
  DotJointPinsReachLimitAncestralRestore DotJointPinsReachLimitMovingWindow
  DotJointPinsReachLimitPlainRows DotJointPinsReachLimitOriginOrder
  DotJointPinsReachLimitAncestorCatalog DotJointPinsReachLimitRestoreOrigin
  DotJointPinsReachLimitPlanBuild
open DotJointPinsReachLimitHighLanding DotJointPinsReachLimitInputGraphCover
  DotJointPinsReachLimitLandingPrefixRepair DotJointPinsReachLimitOutputHorizon
  DotJointPinsReachLimitCapParameter DotJointPinsReachLimitExactLandingAlternative
  DotJointPinsReachLimitHighParentCopy DotJointPinsReachLimitGeometryOriginCap
open DotJointPinsReachLimitAncestralCase DotJointPinsReachLimitPivot
  DotJointPinsReachLimitAncestorTail DotJointPinsReachLimitStopFrontier
  DotJointPinsReachLimitPlanFixed DotJointPinsReachLimitLocalOriginCap
  DotJointPinsReachLimitAnchorTools DotJointPinsReachLimitRowsOnlyWeakRepair
open DotJointPinsReachLimitNormalizeStop
open DotJointPinsReachLimitIntegratedEFrontier DotJointPinsReachLimitGeometryInterior
  DotJointPinsReachLimitCoreReduction DotJointPinsReachLimitPathTrap
  DotJointPinsReachLimitCofinalRankFrontier
open JointPinsClosureFiniteRankAdvance JointPinsClosureStuckLimit
open DotJointPinsReachLimitRowsOnlyInteriorTop DotJointPinsReachLimitSingleOrigin
  DotJointPinsReachLimitNonstepRepair DotJointPinsReachLimitMark
  DotJointPinsReachLimitOriginReset DotJointPinsReachLimitRowInduction
  DotJointPinsReachLimitPlain DotJointPinsReachLimitPlainTail
variable {κ : Ω}
open DotJointPinsReachLimitLeastCase DotJointPinsReachLimitPacketKeep
  DotJointPinsReachLimitRowsOnlyPacketKeep DotJointPinsReachLimitRowsOnlyEscape
  DotJointPinsReachLimitRowsOnlyPlanLower DotJointPinsReachLimitRowsOnlyPlanBuild
  DotJointPinsReachLimitAllOriginFloor
open JointPinsClosureClusterSite
open DotJointPinsReachLimitWeakBasePlan DotJointPinsReachLimitWeakBandLower
  DotJointPinsReachLimitWeakBandRepair
variable {a₀ : Ω}
open DotJointPinsReachLimitCofinalDirect DotJointPinsReachLimitOutgoingHorizon
  DotJointPinsReachLimitGeneralRepair DotJointPinsReachLimitRows
open DotJointPinsReachLimitOriginStopGeometry DotJointPinsReachLimitCapObstruction
  DotJointPinsReachLimitGeometryStopFrontier DotJointPinsReachLimitHeight
  DotJointPinsReachLimitParentHorizonTest DotJointPinsReachLimitLocalFixedStamp
  DotJointPinsReachLimitHighTopRespond DotJointPinsReachLimitRemoteHorizonCore


variable {h : Ω}
theorem inner_quiet (U : QuietObstruction q d t δ)
    (M : AnyMotion (o) d a) (D : InnerSeal d r₀ a w k c t) :
    QuietRoof q w :=
  U.quiet_at hreg (D.pin.active hreg M D.pinLt).choose_spec
    ((D.first.le.trans D.second.le).trans D.bound)

/-- A fixed roof forces the original pin and its successor to be
fixed as well. The image of the long pin itself proves this. -/
theorem inner_fixed_pair (D : InnerSeal d r₀ a w k c t) (Q : QuietRoof q w)
    (P : PosCopy l b F f) (A : a ∈ F) (W : w ∈ F) (K : k ∈ F) (T : c ∈ F)
    (G : q ≤ f a) (L : o < f a) (X : f c = c) : f w = w ∧ f k = k := by
  have V := D.longPin.map P A W T
  rw [X] at V
  have Y := P.mono _ A _ W D.pinLt
  have Z := P.mono _ W _ K D.first.lt
  have B := D.second.le_of_lt ((P.mono _ K _ T D.second.lt).trans_eq X)
  have R := le_of_not_gt fun h => quiet_pair_low Q D.first D.second (V.motion L Y) G h
  exact ⟨le_antisymm (D.first.le_of_lt (Z.trans_le B)) R,
    le_antisymm B (le_of_not_gt (D.first.2 (R.trans_lt Z)))⟩

include hreg in
/-- If the row admits responses fixing the endpoint on every finite
test, it admits no movement into or within the sealed interval. -/
theorem inner_hold (D : InnerSeal d r₀ a w k c t) (Q : QuietRoof q w) (qd : q < d)
    (e : E n x y) (s : i < n) (g : q < x i) (L : x i ≤ c)
    (Reply : ∀ F : Finset Ω, (∀ z ∈ F, z ≤ c) →
      ∃ f, PosCopy (x n) q (insert (y i) F) f ∧ f q = q ∧ f (y i) = x i ∧ f c = c) :
    x i = y i := by
  classical
  refine (e.shape.le _ s.le).eq_or_lt.resolve_right fun h => ?_
  have qc : q < c := g.trans_le L
  let T : Finset Ω := {q,a,w,k,c}
  have TL (z) (m : z ∈ T) : z ≤ c := by
    simp only [T,Finset.mem_insert,Finset.mem_singleton] at m
    rcases m with rfl|rfl|rfl|rfl|rfl
    exacts [qc.le,reach_le D.reach,D.first.le.trans D.second.le,D.second.le,le_rfl]
  obtain ⟨f,P,fq,fy,fc⟩ := Reply T TL
  have cF : c ∈ insert (y i) T := by simp [T]
  have yF : y i ∈ insert (y i) T := Finset.mem_insert_self _ _
  have Y : y i < c := by
    rcases lt_trichotomy (y i) c with l|l|l
    · exact l
    · exact (h.ne (fy.symm.trans ((congrArg f l).trans (fc.trans l.symm)))).elim
    exact (L.not_gt (fc.symm.trans_lt ((P.mono _ cF _ yF l).trans_eq fy))).elim
  rcases lt_or_ge (y i) w with YW|YW
  · have M : Motion q c (x i) (y i) := by
      refine ⟨h,unfold_E.mpr ⟨trip_shape g h.le Y,?_⟩⟩
      intro F low
      obtain ⟨u,Z,uq,uy,uc⟩ := Reply (insert c F) (by
        intro z m
        exact (Finset.mem_insert.mp m).elim Eq.le (fun m => (low _ m).le))
      have I : F ⊆ insert (y i) (insert c F) := fun _ m => by simp [m]
      have J : c ∈ insert (y i) (insert c F) := by simp
      have V := Z.restrict I
      refine ⟨u,V.mono,V.fix,?_,fun _ m => (Z.mono _ (I m) _ J (low _ m)).trans_eq uc,V.keep⟩
      intro r p m
      interval_cases r
      exacts [uq,uy,(lt_irrefl c (low _ m)).elim]
    exact quiet_pair_low Q D.first D.second M g.le YW
  have aF : a ∈ insert (y i) T := by simp [T]
  have qa := fq.symm.trans_lt (P.mono _ (by simp [T]) _ aF (qd.trans D.low))
  obtain ⟨fw,fk⟩ := inner_fixed_pair hreg D Q P aF (by simp [T]) (by simp [T])
    cF qa.le ((botElem_le hreg _).trans_lt qa) fc
  rcases YW.eq_or_lt with E'|L'
  · exact h.ne (fy.symm.trans ((congrArg f E'.symm).trans (fw.trans E')))
  have I := le_antisymm (D.second.le_of_lt Y) (le_of_not_gt (D.first.2 L'))
  exact h.ne (fy.symm.trans ((congrArg f I).trans (fk.trans I.symm)))

theorem inner_strict (U : QuietObstruction q d t δ)
    (M : AnyMotion (o) d a) (D : InnerSeal d r₀ a w k c t) : c < t := by
  refine D.bound.lt_of_ne fun h => ?_
  subst c
  obtain ⟨_,_,_,i,e,H,V,s,G,m,Y⟩ := QuietObstruction.high_witness U
  refine m.ne (inner_hold hreg D (inner_quiet hreg U M D) U.limit.1 e s (U.limit.1.trans G)
    (m.le.trans Y) ?_)
  intro F L
  obtain ⟨f,P,fq,fy,ft,_⟩ := U.minimal.local_copy hreg U.base e H V s
    (U.limit.1.trans G) m Y (insert _ F) (fun _ l => (Finset.mem_insert.mp l).elim
      (fun h => h.le.trans Y) (L _))
  exact ⟨f,P,fq,fy,ft⟩


/-- With the original base fixed, a marked row over the completed horizon
cannot move an input in the whole component. -/
theorem horizon_fixed_through_marked (U : QuietObstruction q d t δ)
    (PB : ThinProtectedBelow (o) d r₀ t δ) (G : SourceGeometry (o) d d r₀ t δ h)
    (L : PrefixLevel d h) (M : AnyMotion (o) d a) (D : InnerSeal d r₀ a w k h t)
    (e : E n x y) (V : y n < δ) (hY : h < y n) (s : i < n)
    (rx : r₀ ≤ x i) (xh : x i ≤ h) (Md : Marked (Response n x y E E) (y n) d d)
    (Fix : FixThrough d n x y) : x i = y i := by
  classical
  by_contra ne
  have m := (e.shape.le _ s.le).lt_of_ne ne
  have qx := U.limit.1.trans (PB.low.trans_le rx)
  obtain ⟨A, AL, AT⟩ := L
  have hy : y i ≤ h := by
    by_contra! hy
    let F := {h,y i} ∪ A
    have FL : ∀ z ∈ F, z < y n := by
      intro z zF
      simp only [F, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at zF
      rcases zF with (rfl | rfl) | zF
      exacts [hY,e.shape.right _ _ s le_rfl,(AL _ zF).trans_lt hY]
    obtain ⟨f, P, Z⟩ := Fix F FL
    have Q : PosCopy (x n) d F f := ⟨P.mono, fun _ b z => Z _ b z.le, P.bound, P.keep⟩
    have H := AT F Finset.subset_union_right _ _ _ Q Z
    exact xh.not_gt (H.trans_lt ((P.mono _ (by simp [F]) _ (by simp [F]) hy).trans_eq
      (P.pin _ s.le (by simp [F]))))
  have ry := rx.trans m.le
  obtain ⟨A', AL', AT'⟩ := ((G.row.plain hreg PB.no_incoming PB.no_cofinal) e V s ry
    (hy.trans G.bound) ((show Reach r₀ h from G.top.1).lower ry hy) Md).1
  refine ne (inner_hold hreg D (inner_quiet hreg U M D) U.limit.1 e s qx xh ?_)
  intro F FL
  let T := {q,r₀,h,y i} ∪ (A ∪ A' ∪ F)
  have TF : ∀ z ∈ T, z < y n := by
    intro z zT
    simp only [T, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at zT
    rcases zT with (rfl | rfl | rfl | rfl) | (zT | zT) | zT
    exacts [qx.trans (m.trans (e.shape.right _ _ s le_rfl)), G.longer.trans hY, hY,
      e.shape.right _ _ s le_rfl, (AL _ zT).trans_lt hY, AL' _ zT, (FL _ zT).trans_lt hY]
  obtain ⟨f, P, Z⟩ := Fix T TF
  have Q : PosCopy (x n) d T f := ⟨P.mono, fun _ b z => Z _ b z.le, P.bound, P.keep⟩
  have Hr := AT' _ _ P (fun _ b => by simp [T,b])
  have Fy := P.pin _ s.le (show y i ∈ T by simp [T])
  have RY : f r₀ ≤ h :=
    ((P.mono _ (by simp [T]) _ (by simp [T]) (rx.trans_lt m)).trans_eq Fy).le.trans xh
  have H := AT T (fun _ b => by simp [T,b]) _ _ _ Q Z
  have R := P.keep _ _ _ (show Reach r₀ h from G.top.1) (fun _ _ => ⟨by simp [T], by simp [T]⟩)
  have Fh := le_antisymm (G.top.2 (reach_trans ((show Reach r₀ h from G.top.1).lower Hr RY) R)) H
  have sub : insert (y i) F ⊆ T := by
    intro z m
    rcases Finset.mem_insert.mp m with rfl | m
    exacts [by simp [T], by simp [T,m]]
  exact ⟨f, (show PosCopy (x n) q T f from ⟨P.mono, fun _ b z => Z _ b (z.trans U.limit.1).le,
    P.bound, P.keep⟩).restrict sub, Z _ (by simp [T]) U.limit.1.le, Fy, Fh⟩

/-- Above the immediate successor roof of a completed horizon all marked
rows are fixed. At the immediate successor itself, any remaining drop
must lack a fixed-through response. -/
theorem horizon_marked_above_successor (U : QuietObstruction q d t δ)
    (PB : ThinProtectedBelow (o) d r₀ t δ) (G : SourceGeometry (o) d d r₀ t δ h)
    (L : PrefixLevel d h) (M : AnyMotion (o) d a) (D : InnerSeal d r₀ a w k h t)
    (Stops : HorizonStops d r₀ h) (K : h ⋖ j)
    (e : E n x y) (V : y n < δ) (Jy : j < y n) (s : i < n)
    (rx : r₀ ≤ x i) (xh : x i ≤ h) (Md : Marked (Response n x y E E) (y n) d d) :
    x i = y i := by
  by_contra ne
  have m := (e.shape.le _ s.le).lt_of_ne ne
  have hY := K.lt.trans Jy
  apply ne
  apply horizon_fixed_through_marked hreg U PB G L M D e V hY s rx xh Md
  by_contra N
  have dy := PB.low.trans (rx.trans_lt m)
  have yt := U.base.proper _ _ _ e V _ s (U.limit.1.le.trans (PB.low.le.trans rx)) (xh.trans G.bound)
  obtain ⟨A, AL, AT⟩ := Stops rx xh K.lt Jy
  obtain ⟨_, _, P, B, _, R, _⟩ := rising_replies hreg U e V s dy yt Md N A AL
  exact B.not_ge (AT (Finset.Subset.refl _) P R)

#print axioms inner_strict
#print axioms horizon_fixed_through_marked
#print axioms horizon_marked_above_successor
end LogicUnity.CrossRepo.DotJointPinsAccumulationHorizonRows
