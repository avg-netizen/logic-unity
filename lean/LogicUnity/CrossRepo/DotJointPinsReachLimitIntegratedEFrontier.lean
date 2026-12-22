import LogicUnity.CrossRepo.DotJointPinsReachLimitCapParameter
import LogicUnity.CrossRepo.DotJointPinsReachLimitMovingWindow
import LogicUnity.CrossRepo.DotJointPinsReachLimitCofinalRankFrontier
import LogicUnity.CrossRepo.DotJointPinsReachLimitLowForcedRise
import LogicUnity.CrossRepo.DotJointPinsReachLimitRowsOnlyHighInterior
import LogicUnity.CrossRepo.DotJointPinsReachLimitGeometryInputGraphCover
import LogicUnity.CrossRepo.DotJointPinsReachLimitHighTopRespond
import LogicUnity.CrossRepo.DotJointPinsReachLimitGeometryInterior
import LogicUnity.CrossRepo.DotJointPinsReachLimitGeometryOriginCap
namespace LogicUnity.CrossRepo.DotJointPinsReachLimitIntegratedEFrontier
open JointPins JointPinsClosure JointPinsCoreLocation SubtleOmega
open JointPinsClosureStuckLimit (QuietObstruction)
open JointPinsSlideDemandAndPrefixBridge (exists_covBy_of_noMaxOrder)
open JointPinsCoreHardWalls (reach_trans reach_le reach_refl)
open JointPinsClosureClusterSite JointPinsRoom JointPinsFiniteGapRigidity JointPinsSlidingDichotomy
open DotJointPinsReachLimitPivot DotJointPinsReachLimitClosure DotJointPinsReachLimitHeight
open DotJointPinsReachLimitWindow DotJointPinsReachLimitNonstepStopRepair DotJointPinsReachLimitCoreReduction
open DotJointPinsReachLimitLocalCover
open DotJointPinsReachLimitMarkerWindow DotJointPinsReachLimitAdaptiveCover DotJointPinsReachLimitAdaptiveWindow
open DotJointPinsReachLimitSemanticWindow DotJointPinsReachLimitFirstActualRemote
open DotJointPinsReachLimitCeilingTest DotJointPinsReachLimitPlan DotJointPinsReachLimitAncestorTail
open DotJointPinsReachLimitStopFrontier DotJointPinsReachLimitLocalOriginCap
open DotJointPinsReachLimitGeometryInputGraphCover DotJointPinsReachLimitInputGraphCover DotJointPinsReachLimitReachablePivot DotJointPinsReachLimitGeometryReachablePivot
open DotJointPinsReachLimitFirstReachableRemote DotJointPinsReachLimitHighTopRespond
universe u
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω]
variable (hreg : OmegaRegular Ω)
local notation "o" => botElem hreg
local notation "S" => Subtype.val (iterCore hreg 1)
local notation "C" => coreLimit hreg
variable {d q t δ j p v c r u a w : Ω}

open DotJointPinsReachLimitMovingWindow DotJointPinsReachLimitCofinalRankFrontier DotJointPinsReachLimitPathTrap DotJointPinsReachLimitCapObstruction DotJointPinsReachLimitCapParameter
open DotJointPinsReachLimitLowForcedRise DotJointPinsReachLimitLowRoofSeam DotJointPinsReachLimitRowsOnlyHighInterior DotJointPinsReachLimitInteriorExact
open DotJointPinsReachLimitEarlyGeometry DotJointPinsReachLimitGeometryInterior
open JointPinsClosureFiniteRankAdvance JointPinsClosureStuckLimit
include hreg in
theorem unpassed_path_requires_real_movement_or_row
    (U : QuietObstruction q d t δ) (J : LeastObstructionBound δ)
    (No : ¬PathSuccess (o) q d t δ) :
    ∃ p j,
      ChainActive (o) d p ∧ ReachParent p j ∧ j ≤ t ∧ EarlierSourceGeometry (o) d j t δ ∧
      ¬MovingControls (o) d p j t δ := by
  classical
  obtain ⟨a,w,Path,A,R⟩ := PathBlock.of_quiet hreg U
  let bad := {j | j ≤ w ∧ (j = w ∨ ¬Step j) ∧
    ∃ p, ChainActive (o) d p ∧ ReachParent p j ∧ ¬MovingControls (o) d p j t δ}
  have M : ChainActive (o) d a := Path.last.lower.eq_or_lt.elim
    (fun E => Or.inl E.symm) (fun g => Or.inr (Path.last.moves g))
  have NE : bad.Nonempty := by
    by_cases K : MovingControls (o) d a w t δ
    · by_contra F
      have E : EarlierSourceGeometry (o) d w t δ := by
        intro j H
        induction j using WellFoundedLT.induction with
        | ind j ih =>
          intro Ns p Ch A
          have K' : MovingControls (o) d p j t δ := of_not_not fun V =>
            F ⟨j,H.le,.inr Ns,p,Ch,A,V⟩
          have E' : EarlierSourceGeometry (o) d j t δ := fun _ y => ih _ y (y.trans H)
          have W : MovingWindow (o) d p j t δ := ⟨Ch,A,H.le.trans (reach_le R),E',K'⟩
          exact W.geometry hreg U J Ns
      exact No ⟨a,w,pass_without_actual_move hreg U J Path A R E K⟩
    exact ⟨w,le_rfl,.inl rfl,a,M,A,K⟩
  obtain ⟨j,⟨G,W,p,Z,Q,K⟩,T⟩ := (@wellFounded_lt Ω _ _).has_min bad NE
  have E : EarlierSourceGeometry (o) d j t δ := by
    intro v H
    induction v using WellFoundedLT.induction with
    | ind v ih =>
      intro N p F A
      have K' : MovingControls (o) d p v t δ := of_not_not fun V =>
        T v ⟨H.le.trans G,.inr N,p,F,A,V⟩ H
      have E' : EarlierSourceGeometry (o) d v t δ := fun _ L => ih _ L (L.trans H)
      have Y : MovingWindow (o) d p v t δ :=
        ⟨F,A,H.le.trans (G.trans (reach_le R)),E',K'⟩
      exact Y.geometry hreg U J N
  exact ⟨p,j,Z,Q,G.trans (reach_le R),E,K⟩

include hreg in
theorem unpassed_path_requires_interior_or_actual_move
    (U : QuietObstruction q d t δ) (J : LeastObstructionBound δ)
    (No : ¬PathSuccess (o) q d t δ) :
    ∃ p j,
      ChainActive (o) d p ∧ ReachParent p j ∧ j ≤ t ∧ EarlierSourceGeometry (o) d j t δ ∧
      ((∃ a < j, AnyMotion (o) d a ∧ InteriorE d a t δ ∧
        ∀ b < a, ¬Step b → AnyMotion (o) d b → SourceRow (o) d b t δ) ∨
       ((∀ a < j, ¬Step a → AnyMotion (o) d a → SourceRow (o) d a t δ) ∧
        ∃ n i x y, ActualMove (o) d p j t δ n i x y)) := by
  classical
  obtain ⟨p,j,M,P,B,E,F⟩ := unpassed_path_requires_real_movement_or_row hreg U J No
  refine ⟨p,j,M,P,B,E,?_⟩
  by_cases X : ∃ a < j, ¬Step a ∧ AnyMotion (o) d a ∧ ¬SourceRow (o) d a t δ
  · exact .inl (missing_row_has_first_interior_geometry hreg U B E X)
  have RS (a) (H : a < j) (N : ¬Step a) (Y : AnyMotion (o) d a) : SourceRow (o) d a t δ :=
    of_not_not fun F => X ⟨a,H,N,Y,F⟩
  right
  refine ⟨RS,?_⟩
  by_contra NoMove
  exact F ⟨RS,fun {_ _ _ _} H => NoMove ⟨_,_,_,_,H⟩⟩


structure ClassifiedInterior (d a t δ : Ω) : Prop where
  cofinal : ReachCofinal a a
  origins : ∀ b < a, ∃ z, b < z ∧ PinnedFrom d z a
  witness : ∃ n i x y w k,
    E n x y ∧ i < n ∧ Reach a (y i) ∧ y i ≤ t ∧ y n < δ ∧
    a < w ∧ w ≤ y i ∧ w ⋖ k ∧ k < y n ∧ DirectPin a w k ∧ Reach a k ∧
    Marked (Response n x y E E) (y n) d d ∧
    (∀ r, PinnedFrom d r a → Marked (Response n x y E E) (y n) r r) ∧
    Marked (Response n x y E E) (y n) a w ∧
    (∀ z, a ≤ z → z < w → ¬Marked (Response n x y E E) (y n) a z) ∧
    ((t < x n ∧ (∀ m ≤ n, x m ≤ a → x m = y m) ∧ ¬ExactDrop a w n x y) ∨
      (y n ≤ t ∧ (ExactDrop a w n x y →
        (∀ j < n, y j ≤ k) ∧ IsGreatest {z | Reach (y n) z} (y n) ∧
        (Step (y n) → k ⋖ y n))))

include hreg in
theorem classify_first_interior
    (U : QuietObstruction q d t δ) (M : AnyMotion (o) d a) (I : InteriorE d a t δ)
    (Rows : ∀ b < a, ¬Step b → AnyMotion (o) d b → SourceRow (o) d b t δ) :
    ClassifiedInterior d a t δ := by
  obtain ⟨n,x,y,i,w,k,e,s,R,Y,V,AW,WY,K,KY,P,KReach,Md,Marks,Wm,First⟩ := I.witness
  refine ⟨I.reachLimit,I.origins,n,i,x,y,w,k,e,s,R,Y,V,AW,WY,K,KY,P,KReach,Md,Marks,Wm,First,?_⟩
  rcases le_or_gt (x n) t with Low|High
  · have L := low_left_interior_has_low_right_roof hreg U M I.reachLimit Rows e V s R Y Low Md Marks
    exact .inr ⟨L,fun X => ⟨
      low_exact_every_proper_output_at_or_below_hinge_successor hreg U M I.reachLimit Rows e V s R L AW WY K P Md Marks X,
      (low_exact_roof_has_no_future_reach hreg U M I.reachLimit Rows e V s R Y Low AW WY K KY P Md Marks X).1,
      low_exact_successor_roof_is_adjacent_to_hinge hreg U M I.reachLimit Rows e V s R L AW WY K KY P Md Marks X⟩⟩
  have Room (b) (R' : Reach a b) := U.base.top.2
    (reach_trans (Reach.lower U.base.top.1 (U.limit.1.trans M.choose_spec.1).le ((reach_le R).trans Y)) R')
  obtain ⟨l,T⟩ := bounded_reach_top Room
  exact .inl ⟨High,
    high_interior_agrees_through_source_from_rows hreg U M I.reachLimit T (Room _ T.1) Rows
      e V s R Y High AW K P Md Marks Wm First,
    no_exact_drop_at_high_interior_from_rows hreg U M I.reachLimit T (Room _ T.1) Rows
      e V s R Y High AW K P Md Marks Wm⟩

include hreg in
/-- The global and local residuals are imposed on the same
first unpassed path, not on unrelated existential witnesses. -/
theorem gap_forces_cofinal_rank_failure_and_a_classified_local_obstruction (Gap : S < C) :
    ∃ q d t δ, δ ≤ S ∧ LeastObstructionBound δ ∧ QuietObstruction q d t δ ∧
      QuietRegions q d t δ ∧ PriorPaths (o) q d t δ ∧ StuckLimit q d t δ ∧
      ¬PathSuccess (o) q d t δ ∧ (∀ k, ¬BoundedMotionDichotomy hreg k q d t δ) ∧
      (∀ z < d, ∃ b u, q ≤ b ∧ z < b ∧ b < u ∧ u < d ∧ RestartObstruction b u t δ) ∧
      ∃ p j, ChainActive (o) d p ∧ ReachParent p j ∧ j ≤ t ∧ EarlierSourceGeometry (o) d j t δ ∧
        ((∃ a < j, AnyMotion (o) d a ∧ ClassifiedInterior d a t δ ∧
            ∀ b < a, ¬Step b → AnyMotion (o) d b → SourceRow (o) d b t δ) ∨
          (∃ n i x y v l k, ActualMove (o) d p j t δ n i x y ∧
            p < v ∧ ¬Step v ∧ FiniteLayer v (x i) ∧ ActualCap (o) d p v j t δ l ∧
            ¬AnchoredBefore d p l j ∧ l ⋖ k ∧ l < y i ∧ CapSeam d p v l k)) := by
  haveI : NoMaxOrder Ω := hreg.noMaxOrder
  obtain ⟨q,d,t,δ,L,J,U,Quiet,Prior,Fail⟩ := first_path_in_gap hreg Gap
  have I := (U.limit.rigid hreg U.lt U.base.bound).path
  obtain ⟨p,j,D,A,B,Early,Local⟩ := unpassed_path_requires_interior_or_actual_move hreg U J Fail
  refine ⟨q,d,t,δ,L,J,U,Quiet,Prior,first_unpassed_path_is_a_stuck_limit hreg U J I Fail,Fail,
    first_unpassed_path_excludes_every_uniform_finite_rank hreg U J I Fail,
    literal_obstructions_cofinal_below_first_unpassed hreg U J I Fail Quiet Prior,p,j,D,A,B,Early,?_⟩
  rcases Local with ⟨a,Aj,M,Int,Rows⟩|⟨Rows,n,i,x,y,H⟩
  · exact .inl ⟨a,Aj,M,classify_first_interior hreg U M Int Rows,Rows⟩
  obtain ⟨v,l,PV,N,F,Cap,No⟩ := actual_move_has_unanchored_finite_base hreg U A D B J Early Rows H
  obtain ⟨k,K⟩ := exists_covBy_of_noMaxOrder l
  obtain ⟨LY,Seam⟩ := actual_move_cap_has_parameter_seam hreg U J B A D Early Rows H PV F Cap K
  exact .inr ⟨n,i,x,y,v,l,k,H,PV,N,F,Cap,No,K,LY,Seam⟩

#print axioms unpassed_path_requires_interior_or_actual_move
#print axioms classify_first_interior
#print axioms gap_forces_cofinal_rank_failure_and_a_classified_local_obstruction
end LogicUnity.CrossRepo.DotJointPinsReachLimitIntegratedEFrontier
