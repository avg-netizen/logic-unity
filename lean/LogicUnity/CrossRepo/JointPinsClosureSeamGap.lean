import LogicUnity.CrossRepo.JointPinsClosureSeamClose

/-!
# The sole remaining local obstruction on the first unpassed E path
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

/-- Once all earlier active rows are available, the complete moving
window closes by geometry alone, at any child and for every width. -/
theorem moving_window_of_rows (U : QuietObstruction q d t δ)
    (J : LeastObstructionBound δ) (D : ChainActive (o) d p)
    (A : ReachParent p j) (B : j ≤ t)
    (Early : EarlierSourceGeometry (o) d j t δ)
    (Rows : ∀ v < j, ¬Step v → AnyMotion (o) d v → SourceRow (o) d v t δ) :
    MovingWindow (o) d p j t δ :=
  ⟨D,A,B,Early,Rows,fun {_ _ _ _} H => no_actual_move hreg U A D B J Early Rows H⟩

theorem unpassed_path_requires_interior (U : QuietObstruction q d t δ)
    (J : LeastObstructionBound δ) (Fail : ¬PathSuccess (o) q d t δ) :
    ∃ a, a < t ∧ AnyMotion (o) d a ∧ EarlierSourceGeometry (o) d a t δ ∧
      InteriorE d a t δ ∧ (∀ b < a, ¬Step b → AnyMotion (o) d b → SourceRow (o) d b t δ) := by
  obtain ⟨p,j,D,A,B,Early,Alt⟩ := unpassed_path_requires_interior_or_actual_move hreg U J Fail
  rcases Alt with ⟨a,aj,M,I,Rows⟩|⟨Rows,_,_,_,_,H⟩
  · exact ⟨a,aj.trans_le B,M,fun _ g => Early _ (g.trans aj),I,Rows⟩
  exact (no_actual_move hreg U A D B J Early Rows H).elim

/-- One obstruction supplies both the transfinite requirements and
the cofinally pinned interior, with no alternative moving row. -/
theorem gap_requires_interior (Gap : S < C) :
    ∃ q d t δ, δ ≤ S ∧ LeastObstructionBound δ ∧ QuietObstruction q d t δ ∧
      QuietRegions q d t δ ∧ PriorPaths (o) q d t δ ∧ StuckLimit q d t δ ∧
      ¬PathSuccess (o) q d t δ ∧ (∀ k, ¬BoundedMotionDichotomy hreg k q d t δ) ∧
      (∀ z < d, ∃ b u, q ≤ b ∧ z < b ∧ b < u ∧ u < d ∧ RestartObstruction b u t δ) ∧
      ∃ a, a < t ∧ AnyMotion (o) d a ∧ EarlierSourceGeometry (o) d a t δ ∧
        ClassifiedInterior d a t δ ∧
        (∀ b < a, ¬Step b → AnyMotion (o) d b → SourceRow (o) d b t δ) := by
  obtain ⟨q,d,t,δ,L,J,U,Quiet,Prior,Fail⟩ := first_path_in_gap hreg Gap
  have I := (U.limit.rigid hreg U.lt U.base.bound).path
  obtain ⟨a,B,M,Early,Int,Rows⟩ := unpassed_path_requires_interior hreg U J Fail
  exact ⟨q,d,t,δ,L,J,U,Quiet,Prior,first_unpassed_path_is_a_stuck_limit hreg U J I Fail,Fail,
    first_unpassed_path_excludes_every_uniform_finite_rank hreg U J I Fail,
    literal_obstructions_cofinal_below_first_unpassed hreg U J I Fail Quiet Prior,
    a,B,M,Early,classify_first_interior hreg U M Int Rows,Rows⟩

#print axioms moving_window_of_rows
#print axioms unpassed_path_requires_interior
#print axioms gap_requires_interior

end LogicUnity.CrossRepo.JointPinsClosure
