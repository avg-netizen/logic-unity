import LogicUnity.CrossRepo.DotJointPinsReachLimitPathCofinal
import LogicUnity.CrossRepo.DotJointPinsReachLimitLayerEndProgress

namespace LogicUnity.CrossRepo.DotJointPinsReachLimitCofinalRankFrontier
open JointPins JointPinsClosure JointPinsCoreLocation SubtleOmega
open JointPinsClosureStuckLimit
open JointPinsClosureFiniteRankAdvance
open JointPinsCoreHardWalls (reach_trans reach_le reach_refl)
open JointPinsClosureClusterSite JointPinsRoom JointPinsFiniteGapRigidity JointPinsSlidingDichotomy
open DotJointPinsReachLimitPathTrap DotJointPinsReachLimitPathCofinal
universe u
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω]
variable (hreg : OmegaRegular Ω)
local notation "o" => botElem hreg
variable {d q t δ : Ω}

def MotionRankCase (k : ℕ) (b d t δ z : Ω) :=
  (∃ r w, RestartRegion z r t δ ∧ r < w ∧ w < d ∧
      LevelNet z w δ ∧ Region w t δ) ∨
    (∃ q' a p b' r w, b ≤ q' ∧ q' < z ∧
      FiniteEndBand hreg q' z a p t t δ b' r ∧ MotionBound hreg k z a b' ∧
      RestartRegion a r t δ ∧ RestartChild a r w t t δ ∧ Region w t δ ∧ w < d)

include hreg in
/-- The finite-rank obstruction is local arbitrarily near
the first failure. For each finite k there is a specific
t-reaching root not certified by either branch relative
to a regional base above the prescribed floor. -/
theorem rank_failure_is_cofinal_at_first_unpassed
    (U : QuietObstruction q d t δ) (J : LeastObstructionBound δ)
    (I : PathRigid (o) d) (Fail : ¬PathSuccess (o) q d t δ)
    (Quiet : QuietRegions q d t δ) :
    ∀ k z, z < d → ∃ b u, z < b ∧ q ≤ b ∧ Region b t δ ∧ b < u ∧ u < d ∧ Reach u t ∧
      ¬MotionRankCase hreg k b d t δ u := by
  classical
  intro k z Z
  obtain ⟨b,ZB,BD,QB,Rb,_⟩ := Quiet.2 _ Z
  have BLim : RegionLimit b d t δ := by
    refine ⟨BD,?_⟩
    intro u UD
    obtain ⟨v,L,VD,_,Rv,_⟩ := Quiet.2 _ (max_lt BD UD)
    exact ⟨v,(le_max_right _ _).trans_lt L,VD,(le_max_left _ _).trans L.le,Rv⟩
  have Ub : QuietObstruction b d t δ :=
    ⟨⟨Rb,BLim,U.lt,fun _ _ _ e V W i s G L => U.quiet _ _ _ e V W i s (QB.trans G) L⟩,
     U.minimal,U.moving,U.stuck,U.far⟩
  have N : ¬BoundedMotionDichotomy hreg k b d t δ := by
    intro B
    obtain ⟨m,_,a,p,b',r,_,F,_,_⟩ := bounded_finite_end_at_stuck hreg Ub J B
    exact Fail (finite_end_band_transfers_path_success hreg U J I F)
  have Bad : ∃ u, b ≤ u ∧ u < d ∧ Reach u t ∧ ¬MotionRankCase hreg k b d t δ u := by
    by_contra N'
    exact N (fun u BU UD R =>
      show MotionRankCase hreg k b d t δ u from
        of_not_not (fun No => N' ⟨u,BU,UD,R,No⟩))
  obtain ⟨u,BU,UD,R,No⟩ := Bad
  have BP := BU.lt_of_ne (fun E => by
    subst u
    obtain ⟨n,x,y,i,e,H,V,s,G,M,Y⟩ := QuietObstruction.high_witness U
    obtain ⟨w,N,Rw,Wx⟩ := U.minimal.local_restart hreg Rb.restart e H V s (BD.trans G) M Y
    have WD : w < d := lt_of_not_ge fun DW => by
      rcases DW.eq_or_lt with W|W
      · exact U.stuck _ (W.symm ▸ Rw.restart)
      exact N.net.clear hreg BD W ((U.limit.reach hreg U.lt.le).2.lower W.le N.high.le)
    exact No (.inl ⟨_,w,Rb.restart,N.past,WD,N.net,Rw⟩))
  exact ⟨b,u,ZB,QB,Rb,BP,UD,R,No⟩

include hreg in
/-- The cofinal completed stuck paths also give genuine
restart obstructions cofinally below the first unpassed
root. This is separate from a uniform dichotomy at all
lower points: both this fact and local rank failure hold. -/
theorem literal_obstructions_cofinal_below_first_unpassed
    (U : QuietObstruction q d t δ) (J : LeastObstructionBound δ)
    (I : PathRigid (o) d) (Fail : ¬PathSuccess (o) q d t δ)
    (Quiet : QuietRegions q d t δ) (Prior : PriorPaths (o) q d t δ) :
    ∀ z < d, ∃ b u, q ≤ b ∧ z < b ∧ b < u ∧ u < d ∧ RestartObstruction b u t δ := by
  intro z Z
  obtain ⟨b,m,ZB,BM,MD,QB,Reg,Stuck,Branch,_⟩ :=
    completed_first_stuck_paths_cofinal_below_unpassed hreg U J I Fail Quiet Prior _ Z
  obtain ⟨n,x,y,i,e,H,V,s,G,M,Y⟩ := QuietObstruction.high_witness U
  obtain ⟨b',u,BQ,BU,UM,Obs⟩ := stuck_limit_obstructions_cofinal hreg U.minimal e H V s M Y
    Stuck (MD.trans G) Branch b BM
  exact ⟨b',u,QB.trans BQ,ZB.trans_le BQ,Obs.limit.1,UM.trans MD,Obs⟩

#print axioms rank_failure_is_cofinal_at_first_unpassed
#print axioms literal_obstructions_cofinal_below_first_unpassed
end LogicUnity.CrossRepo.DotJointPinsReachLimitCofinalRankFrontier
