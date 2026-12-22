import LogicUnity.CrossRepo.JointPinsClosureHingeLevel
import LogicUnity.CrossRepo.DotJointPinsReachLimitHighTopRespond

/-!
# Quietness and a fixed roof forbid movement throughout a sealed interval
-/

namespace LogicUnity.CrossRepo.JointPinsClosure

open JointPins JointPinsCoreLocation JointPinsStageOne JointPinsStageOneBarriers
  JointPinsStageOneParamThreshold JointPinsOpusRestart JointPinsSlidingDichotomy
  JointPinsRoom JointPinsParamClosureEquiv JointPinsLaneTwoSidedPin
open JointPinsCutPrefixLowering (replacePrefix)
open JointPinsSlideDemandAndPrefixBridge (exists_covBy_of_noMaxOrder)
open SubtleOmega

universe u
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω]
variable {a b c d p q t : Ω} {m n s : ℕ} {x y z : ℕ → Ω}
variable (hreg : OmegaRegular Ω)
local notation "S" => Subtype.val (iterCore hreg 1)
local notation "C" => coreLimit hreg
local notation "o" => botElem hreg

open JointPinsClosureStuckLimit (QuietObstruction)
variable {r δ : Ω} {i : ℕ} {F : Finset Ω} {f : Ω → Ω}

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

/-- Two successive cuts suffice to bring every proper movement
strictly below w down to the quiet roof w. -/
theorem quiet_pair_low (Q : QuietRoof q w) (K : w ⋖ k) (H : k ⋖ c)
    (N : Motion b c u v) (G : q ≤ u) (L : v < w) : False := by
  classical
  have A : Motion b w u v := by
    refine ⟨N.1,unfold_E.mpr ⟨trip_shape N.lo N.1.le L,?_⟩⟩
    intro F low
    let T := insert k (insert w F)
    have kT : k ∈ T := by simp [T]
    have wT : w ∈ T := by simp [T]
    have J : F ⊆ T := fun _ m => by simp [T,m]
    obtain ⟨f,P⟩ := N.2.respond T (by
      intro z m
      simp only [T,Finset.mem_insert] at m
      rcases m with rfl|rfl|m
      exacts [H.lt,K.lt.trans H.lt,(low _ m).trans (K.lt.trans H.lt)])
    have Z := K.le_of_lt ((P.mono _ wT _ kT K.lt).trans_le (H.le_of_lt (P.bound _ kT)))
    refine ⟨f,fun _ m _ r => P.mono _ (J m) _ (J r),fun _ m => P.fix _ (J m),
      ?_,fun _ m => (P.mono _ (J m) _ wT (low _ m)).trans_le Z,
      fun _ _ _ e m => P.keep _ _ _ e (fun _ h => ⟨J (m _ h).1,J (m _ h).2⟩)⟩
    intro i r m
    interval_cases i
    · exact P.pin 0 (by decide) (J m)
    · exact P.pin 1 (by decide) (J m)
    exact (lt_irrefl w (low _ m)).elim
  exact N.1.ne (Q _ _ _ A.2 rfl 1 (by decide) G)

theorem SealedInterior.quiet (U : QuietObstruction q d t δ)
    (M : AnyMotion (o) d a) (D : SealedInterior d a w k c t) :
    QuietRoof q w :=
  U.quiet_at hreg (D.pin.active hreg M D.pinLt).choose_spec
    ((D.first.le.trans D.second.le).trans D.bound)

/-- A fixed roof forces the original pin and its successor to be
fixed as well. The image of the long pin itself proves this. -/
theorem SealedInterior.fixed_pair (D : SealedInterior d a w k c t) (Q : QuietRoof q w)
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
theorem SealedInterior.hold (D : SealedInterior d a w k c t) (Q : QuietRoof q w) (qd : q < d)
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
  obtain ⟨fw,fk⟩ := D.fixed_pair hreg Q P aF (by simp [T]) (by simp [T])
    cF qa.le ((botElem_le hreg _).trans_lt qa) fc
  rcases YW.eq_or_lt with E'|L'
  · exact h.ne (fy.symm.trans ((congrArg f E'.symm).trans (fw.trans E')))
  have I := le_antisymm (D.second.le_of_lt Y) (le_of_not_gt (D.first.2 L'))
  exact h.ne (fy.symm.trans ((congrArg f I).trans (fk.trans I.symm)))

#print axioms quiet_pair_low
#print axioms SealedInterior.quiet
#print axioms SealedInterior.fixed_pair
#print axioms SealedInterior.hold

end LogicUnity.CrossRepo.JointPinsClosure
