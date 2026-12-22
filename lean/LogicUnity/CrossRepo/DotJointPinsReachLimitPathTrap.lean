import LogicUnity.CrossRepo.JointPinsClosureFiniteRankAdvance
import LogicUnity.CrossRepo.JointPinsClosurePathFirst
import LogicUnity.CrossRepo.DotJointPinsReachLimitLowRoofSeam

namespace LogicUnity.CrossRepo.DotJointPinsReachLimitPathTrap
open JointPins JointPinsClosure JointPinsCoreLocation SubtleOmega
open JointPinsClosureStuckLimit (QuietObstruction StuckLimit BelowStuckLimitDichotomy)
open JointPinsClosureFiniteRankAdvance
open JointPinsSlideDemandAndPrefixBridge (exists_covBy_of_noMaxOrder)
open JointPinsCoreHardWalls (reach_trans reach_le reach_refl)
open JointPinsClosureClusterSite JointPinsRoom JointPinsFiniteGapRigidity JointPinsSlidingDichotomy
open JointPinsClosureStrictDropRestart
universe u
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω]
variable (hreg : OmegaRegular Ω)
local notation "o" => botElem hreg
local notation "S" => Subtype.val (iterCore hreg 1)
local notation "C" => coreLimit hreg
variable {a b d q t δ : Ω}

include hreg in
/-- If an earlier region has a genuine restart obstruction at
this root, the established same-top advance is already an
actual path step, not merely an unspecified later region. -/
theorem first_path_cannot_be_a_restart_obstruction
    (U : QuietObstruction q d t δ) (J : LeastObstructionBound δ)
    (I : PathRigid (o) d) (Fail : ¬PathSuccess (o) q d t δ)
    (Obs : RestartObstruction b d t δ) : False := by
  obtain ⟨n,x,y,i,e,H,V,s,G,M,Y⟩ := QuietObstruction.high_witness U
  obtain ⟨a,p,w,_,B,R,N,Rw,_,Move,_,_,_,_⟩ :=
    least_obstruction_bound_advance_witness hreg J Obs e H V s G M Y
  have Dt : Reach d t := (U.limit.reach hreg U.lt.le).2
  have Block : PathBlock (o) d a t :=
    ⟨I,Dt,Move.1.le,B.top.1,fun _ => ⟨_,Move⟩,
      fun z ReachZ Act => le_of_not_gt fun L => B.no_move hreg Obs L (reach_le ReachZ) Act⟩
  have Q := U.quiet_at hreg Move B.first.bound.le
  exact Fail ⟨a,w,Block,B.step.lt.trans N.past,
    fun z AZ ZW Rz => N.net.clear hreg AZ ZW Rz,Rw,N.quiet_above hreg Q⟩

include hreg in
theorem first_unpassed_path_is_a_stuck_limit
    (U : QuietObstruction q d t δ) (J : LeastObstructionBound δ)
    (I : PathRigid (o) d) (Fail : ¬PathSuccess (o) q d t δ) :
    StuckLimit q d t δ := by
  refine ⟨U.limit,U.stuck,?_⟩
  intro b z qb BD O
  rcases lt_trichotomy z d with Z|E|Z
  · exact Z
  · subst z
    exact (first_path_cannot_be_a_restart_obstruction hreg U J I Fail O).elim
  obtain ⟨r,w,R,_,_,_,_⟩ := O.next d BD.le Z ((U.limit.reach hreg U.lt.le).2)
  exact (U.stuck r R).elim

theorem finite_layer_above_base_is_step (F : FiniteLayer a b) (A : a < b) : Step b := by
  obtain ⟨n,N⟩ := F
  cases n with
  | zero => exact (A.ne (iterSucc_zero.mp N)).elim
  | succ n =>
    obtain ⟨u,_,K⟩ := N
    exact ⟨u,K⟩

include hreg in
/-- Finite-layer extension cannot add a strictly later
t-reaching source. Thus a finite end band advances to the
very next rigid start on the t-reaching spine. -/
theorem finite_end_band_is_path_success
    (U : QuietObstruction q d t δ) (J : LeastObstructionBound δ) (I : PathRigid (o) d)
    {p r : Ω} (F : FiniteEndBand hreg q d a p t t δ b r) :
    PathSuccess (o) q d t δ := by
  obtain ⟨n,x,y,i,e,H,V,s,G,M,Y⟩ := QuietObstruction.high_witness U
  obtain ⟨w,N,Rw,_⟩ := F.advance hreg J e H V s G M Y
  have Dt : Reach d t := (U.limit.reach hreg U.lt.le).2
  have Block : PathBlock (o) d a t := by
    refine ⟨I,Dt,F.first.1.le,F.band.top.1,fun _ => ⟨_,F.first⟩,?_⟩
    intro z Rz Act
    have ZB := F.last _ Act (reach_le Rz)
    apply le_of_not_gt
    intro AZ
    have StepZ := finite_layer_above_base_is_step (F.layer.lower AZ.le ZB) AZ
    exact no_step_of_reach Rz ((ZB.trans_lt F.step.lt).trans F.below) StepZ
  have Q := U.quiet_at hreg F.first F.band.first.bound.le
  exact ⟨a,w,Block,((F.layer.le.trans F.step.le).trans_lt N.past),
    fun z AZ ZW Rz => N.net.clear hreg AZ ZW Rz,Rw,N.quiet_above hreg Q⟩

include hreg in
/-- No *uniform finite* bound of the old finite-layer
dichotomy kind can describe the first unpassed path.
Any such bound returns a genuine path step. -/
theorem first_unpassed_path_excludes_every_uniform_finite_rank
    (U : QuietObstruction q d t δ) (J : LeastObstructionBound δ)
    (I : PathRigid (o) d) (Fail : ¬PathSuccess (o) q d t δ) :
    ∀ k, ¬BoundedMotionDichotomy hreg k q d t δ := by
  intro k B
  obtain ⟨m,_,a,p,b,r,_,F,_,_⟩ := bounded_finite_end_at_stuck hreg U J B
  exact Fail (finite_end_band_is_path_success hreg U J I F)

include hreg in
theorem gap_forces_stuck_path_outside_uniform_finite_ranks (Gap : S < C) :
    ∃ q d t δ, δ ≤ S ∧ LeastObstructionBound δ ∧ QuietObstruction q d t δ ∧
      QuietRegions q d t δ ∧ PriorPaths (o) q d t δ ∧ StuckLimit q d t δ ∧
      ¬PathSuccess (o) q d t δ ∧ (∀ k, ¬BoundedMotionDichotomy hreg k q d t δ) := by
  obtain ⟨q,d,t,δ,L,J,U,R,Prior,Fail⟩ := first_path_in_gap hreg Gap
  have I := (U.limit.rigid hreg U.lt U.base.bound).path
  exact ⟨q,d,t,δ,L,J,U,R,Prior,first_unpassed_path_is_a_stuck_limit hreg U J I Fail,
    Fail,first_unpassed_path_excludes_every_uniform_finite_rank hreg U J I Fail⟩

include hreg in
/-- A finite cap on actual active roots in the proper band,
even without a uniform bound on the preceding history,
already gives the missing path passage. -/
theorem finite_cap_on_active_roots_is_path_success
    {p c : Ω} (U : QuietObstruction q d t δ) (J : LeastObstructionBound δ)
    (I : PathRigid (o) d) (P : ProperBand (o) d a p c t δ)
    (M : Motion (o) p d a) (F : FiniteLayer a b)
    (Cap : ∀ z, AnyMotion (o) d z → z ≤ c → z ≤ b) :
    PathSuccess (o) q d t δ := by
  classical
  haveI : NoMaxOrder Ω := hreg.noMaxOrder
  have BC := P.finite_below hreg U F
  obtain ⟨n,Layer⟩ := F
  let T : Finset Ω := (finite_interval Layer).toFinset.filter (AnyMotion (o) d)
  have TM (v) : v ∈ T ↔ (a ≤ v ∧ v ≤ b) ∧ AnyMotion (o) d v := by
    simp [T]
  have NE : T.Nonempty := ⟨a,(TM a).mpr ⟨⟨le_rfl,iterSucc_le Layer⟩,p,M⟩⟩
  let r := T.max' NE
  obtain ⟨⟨AR,RB⟩,RR⟩ := (TM r).mp (T.max'_mem NE)
  have LayerR := (show FiniteLayer a b from ⟨n,Layer⟩).lower AR RB
  obtain ⟨s,K⟩ := exists_covBy_of_noMaxOrder r
  have SC := P.finite_below hreg U (LayerR.next K)
  have Last (z) (Act : AnyMotion (o) d z) (ZC : z ≤ c) : z ≤ r := by
    rcases le_or_gt z a with L|L
    · exact L.trans AR
    exact T.le_max' _ ((TM z).mpr ⟨⟨L.le,Cap _ Act ZC⟩,Act⟩)
  have D : FiniteEndBand hreg q d a p c t δ r s :=
    ⟨P,U,M,LayerR,K,SC,RR.choose_spec.trim K,Last⟩
  obtain rfl := D.eq_top hreg (finite_end_bound hreg U J).1
  exact finite_end_band_is_path_success hreg U J I D

include hreg in
theorem unpassed_proper_band_outruns_every_finite_layer
    {p c : Ω} (U : QuietObstruction q d t δ) (J : LeastObstructionBound δ)
    (I : PathRigid (o) d) (Fail : ¬PathSuccess (o) q d t δ)
    (P : ProperBand (o) d a p c t δ) (M : Motion (o) p d a) (F : FiniteLayer a b) :
    ∃ z, b < z ∧ z ≤ c ∧ AnyMotion (o) d z := by
  classical
  by_contra N
  push Not at N
  exact Fail (finite_cap_on_active_roots_is_path_success hreg U J I P M F
    (fun _ Act ZC => le_of_not_gt fun BZ => N _ BZ ZC Act))

#print axioms first_unpassed_path_is_a_stuck_limit
#print axioms finite_end_band_is_path_success
#print axioms gap_forces_stuck_path_outside_uniform_finite_ranks
#print axioms unpassed_proper_band_outruns_every_finite_layer
end LogicUnity.CrossRepo.DotJointPinsReachLimitPathTrap
