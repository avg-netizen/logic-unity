import LogicUnity.CrossRepo.DotJointPinsReachLimitStopFrontier
import LogicUnity.CrossRepo.DotJointPinsReachLimitEarlyGeometry
import LogicUnity.CrossRepo.DotJointPinsReachLimitLanding
import LogicUnity.CrossRepo.DotJointPinsReachLimitFrontier

namespace LogicUnity.CrossRepo.DotJointPinsReachLimitGeometryStopFrontier
open JointPins JointPinsClosure JointPinsCoreLocation SubtleOmega
open JointPinsClosureStuckLimit (QuietObstruction)
open JointPinsSlideDemandAndPrefixBridge (exists_covBy_of_noMaxOrder)
open JointPinsCoreHardWalls (reach_trans reach_le reach_refl)
open JointPinsClosureClusterSite JointPinsRoom JointPinsFiniteGapRigidity JointPinsSlidingDichotomy
open DotJointPinsReachLimitClasses DotJointPinsReachLimitLanding
open DotJointPinsReachLimitStopFrontier
open DotJointPinsReachLimitEarlyGeometry
universe u
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω]
variable (hreg : OmegaRegular Ω)
local notation "o" => botElem hreg
variable {d p q t δ j v c l : Ω}

/-- At a first failed stop, displacement can avoid every proper
initial interval of possible landings. This uses the smaller stop
certificates, not any bound on pin height. -/
theorem first_geometry_stop_failure_is_moving (U : QuietObstruction q d t δ)
    (A : ReachParent p j) (D : ChainActive (o) d p) (pv : p < v) (V : v < j) (B : j ≤ t)
    (C : j ≤ c) (N : j < c ∨ ¬Step j) (E : EarlierSourceGeometry (o) d j t δ)
    (Fail : ¬ChainStop d p v c) (Earlier : ∀ a < v, p ≤ a → ChainStop d p a c) :
    AnyMotion (o) d v := by
  classical
  by_contra H
  have dv := D.low.trans_lt pv
  have R := A.reach.lower pv.le V.le
  have L := (U.limit.reach hreg U.lt.le).2.lower dv.le (V.le.trans B)
  have nz : o < d := (botElem_le hreg _).trans_lt U.limit.1
  obtain ⟨u,M⟩ := moving_maximum hreg nz L
  have Y : p ≤ u := D.elim (fun e => e.le.trans M.lower) (M.greatest _ R)
  have X := (reach_le M.reaches).lt_of_ne fun e => H
    (e ▸ M.moves (dv.trans_eq e.symm))
  obtain ⟨b,G,F,T⟩ := first_reaching X
  have AU : ReachParent u b := ⟨G,M.reaches.lower G.le (reach_le T),F⟩
  have Uu : ChainActive (o) d u :=
    M.lower.eq_or_lt.elim (fun r => Or.inl r.symm) (fun r => Or.inr (M.moves r))
  have Nb : ¬AnyMotion (o) d b := fun Q => G.not_ge (M.greatest _ T Q)
  have Vb := (reach_le T).trans_lt V
  have SU := Earlier _ X Y
  by_cases Sb : Step b
  · have Bv := (reach_le T).eq_or_lt.resolve_right fun H => no_step_of_reach T H Sb
    subst v
    exact Fail (SU.step hreg U Uu.low AU Sb V B C N)
  obtain ⟨l,Child⟩ := E _ Vb Sb _ Uu AU
  have lj : l < j := lt_of_not_ge fun X => A.gap _ (Y.trans_lt AU.lt) Vb ((show Reach b l from Child.top.1).lower Vb.le X)
  have Rel := SourceGeometry.relative hreg U Child Uu.low Nb
  exact Fail (SU.branch hreg U Uu.low AU T Child.top lj B C N
    (.of_relative (Uu.low.trans_lt AU.lt) Child.longer.le Rel))

#print axioms first_geometry_stop_failure_is_moving
end LogicUnity.CrossRepo.DotJointPinsReachLimitGeometryStopFrontier
