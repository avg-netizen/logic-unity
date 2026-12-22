import LogicUnity.CrossRepo.JointPinsClosureHingeReflect

/-!
# Tightening a marked pair while keeping a shorter prefix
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

theorem tighten_last_pair_at (U : QuietObstruction q d t δ)
    (D : PosCopy l b F f) (ba : b ≤ a) (W : w ∈ F) (J : k ∈ F) (K : w ⋖ k)
    (L : ∀ z ∈ F, z ≤ k) (Low : ∀ z ∈ F, z < w → f z < a)
    (M : AnyMotion (o) d (f w)) (H : f w ⋖ f k) (B : f k ≤ t)
    (R : Reach a (f k)) (A : a ≤ f w) (G : a ⋖ p) (PW : p < w) :
    ∃ g, PosCopy w b F g ∧ g w = a ∧ g k = p ∧ ∀ z ∈ F, z < w → g z = f z := by
  classical
  have V (z) (m : z ∈ F) : f z ≤ f k := (L _ m).eq_or_lt.elim
    (fun h => (congrArg f h).le) (fun h => (D.mono _ m _ J h).le)
  rcases A.eq_or_lt with Z|Z
  · have I : a ⋖ f k := Z.symm ▸ H
    have E' := le_antisymm (le_of_not_gt (I.2 G.lt)) (le_of_not_gt (G.2 I.lt))
    exact ⟨f,⟨D.mono,D.fix,fun _ m => (V _ m).trans_lt (E'.trans_lt PW),D.keep⟩,Z.symm,E',fun _ _ _ => rfl⟩
  have V' (z) (m : z ∈ F.image f) : z ≤ f k := by
    obtain ⟨u,r,rfl⟩ := Finset.mem_image.mp m
    exact V _ r
  have X (z) (m : z ∈ F.image f) (g : z < f w) : z < a := by
    obtain ⟨u,r,rfl⟩ := Finset.mem_image.mp m
    apply Low _ r
    exact lt_of_not_ge fun h => g.not_ge (h.eq_or_lt.elim
      (fun h => (congrArg f h).le) (fun h => (D.mono _ W _ r h).le))
  obtain ⟨g,T⟩ := PairDrop.make H G Z V' X
  have Y (z) (m : z ∈ F) := Finset.mem_image_of_mem f m
  refine ⟨g ∘ f,⟨fun _ m _ r h => T.order _ (Y _ m) _ (Y _ r) (D.mono _ m _ r h),
    ?_,?_,?_⟩,T.one,T.two,fun _ r l => T.fix _ (Y _ r) (D.mono _ r _ W l)⟩
  · intro z m h
    have Z' := D.fix _ m h
    exact (T.fix _ (Y _ m) (Z'.trans_lt (h.trans_le ba |>.trans Z))).trans Z'
  · intro z m
    rcases (L _ m).eq_or_lt with rfl|h
    · exact T.two.trans_lt PW
    exact (T.order _ (Y _ m) _ (Y _ J) (D.mono _ m _ J h)).trans (T.two.trans_lt PW)
  intro n x y e m
  exact T.active_keep (x:=f ∘ x) (y:=f ∘ y) hreg U M B R (D.keep _ _ _ e m)
    (fun _ h => ⟨Y _ (m _ h).1,Y _ (m _ h).2⟩) (V _ (m _ le_rfl).2)


include hreg in
/-- A limit of pair replies with the bottom fixed suffices for a
motion. The lower parameter need not be the moving point. -/
theorem motion_of_tight_pairs (K : v ⋖ j) (H : j ⋖ l) (pv : p < v) (dp : o < p)
    (Q : ∀ F : Finset Ω, (∀ z ∈ F, z ≤ j) →
      ∃ f, PosCopy v (o) F f ∧ f (o) = (o) ∧ f v = p) :
    Motion (o) l p v := by
  refine ⟨pv,unfold_E.mpr ⟨trip_shape dp pv.le (K.lt.trans H.lt),?_⟩⟩
  intro F low
  obtain ⟨f,D,O,V⟩ := Q F (fun _ m => H.le_of_lt (low _ m))
  refine ⟨f,D.mono,D.fix,?_,fun _ m => (D.bound _ m).trans (K.lt.trans H.lt),D.keep⟩
  intro i h m
  interval_cases i
  exacts [O,V,(lt_irrefl l (low _ m)).elim]

/-- Lower a finite test strictly below the first marked point.
No rigidity of p, and no normalization of d, is assumed. -/
theorem MarkerSystem.compress_to {G : Finset Ω → (Ω → Ω) → Prop}
    (D : MarkerSystem G a c b p u t) (pv : p < v) (vu : v ≤ u)
    (N : ∀ z, p ≤ z → z < v → ¬Marked G a p z)
    (L : ∀ z ∈ F, z < a) :
    ∃ B f, G B f ∧ F ⊆ B ∧ ∀ z ∈ F, z < v → f z < p := by
  classical
  let A := insert p (F.filter (· < v))
  have m := Finset.insert_nonempty p (F.filter (· < v))
  let z := A.max' m
  have k : p ≤ z := A.le_max' _ (Finset.mem_insert_self _ _)
  have l : z < v := (Finset.mem_insert.mp (A.max'_mem m)).elim
    (fun e => e.trans_lt pv) (fun e => (Finset.mem_filter.mp e).2)
  have H := N _ k l
  unfold Marked at H
  push Not at H
  obtain ⟨B,f,Y,Z,U⟩ := H (insert z F) (by
    intro r h
    exact (Finset.mem_insert.mp h).elim (fun e => e.trans_lt (l.trans_le vu |>.trans D.high)) (L _))
  have V : F ⊆ B := fun _ m => Z (Finset.mem_insert_of_mem m)
  refine ⟨B,f,Y,V,?_⟩
  intro r h j
  have t : r ≤ z := A.le_max' _ (Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨h,j⟩))
  rcases t.eq_or_lt with e|e
  · exact (congrArg f e).trans_lt U
  exact ((D.copy _ _ Y).mono _ (V h) _ (Z (Finset.mem_insert_self _ _)) e).trans U

#print axioms tighten_last_pair_at
#print axioms motion_of_tight_pairs
#print axioms MarkerSystem.compress_to

end LogicUnity.CrossRepo.JointPinsClosure
