import LogicUnity.CrossRepo.DotJointPinsReachLimitStopFrontier
import LogicUnity.CrossRepo.JointPinsClosureRootExterior

namespace LogicUnity.CrossRepo.DotJointPinsReachLimitOutgoingHorizon
open JointPins JointPinsClosure JointPinsCoreLocation SubtleOmega
open JointPinsClosureStuckLimit (QuietObstruction)
open JointPinsSlideDemandAndPrefixBridge (exists_covBy_of_noMaxOrder)
open JointPinsCoreHardWalls (reach_trans reach_le reach_refl)
open JointPinsClosureClusterSite JointPinsRoom JointPinsFiniteGapRigidity JointPinsSlidingDichotomy
open DotJointPinsReachLimitStopFrontier
universe u
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω]
variable (hreg : OmegaRegular Ω)
local notation "o" => botElem hreg
variable {d q t δ j l w k : Ω}

include hreg in
/-- A cofinal source and arbitrarily late proper predecessors share
their greatest reach. Consequently an outgoing pin cannot end at that
greatest reach: its own copy fixes an earlier prefix-level witness. -/
theorem outgoing_roof_reached_at_cofinal (Q : ReachCofinal j j)
    (D : o < d) (J : d < j) (T : IsGreatest {z | Reach j z} l)
    (Room : ∀ a, d < a → a ≤ j → ∀ w, Reach a w → w ≤ t)
    (P : DirectPin j w k) (W : j < w) (K : w ⋖ k) :
    Reach j k := by
  classical
  have WL := T.2 P.reach
  rcases WL.eq_or_lt with rfl|h
  · obtain ⟨a,da,aj,H⟩ := final_top_class hreg T Room J
    obtain ⟨v,V,Vj,R⟩ := Q _ aj
    have Vnz := D.trans (da.trans_lt V)
    have M := H _ V R
    obtain ⟨F,FL,FT⟩ := max_level hreg Vnz M
    let G := insert w F
    have HG (z) (m : z ∈ G) : z < k := (Finset.mem_insert.mp m).elim
      (fun e => e.trans_lt K.lt) (fun m => (FL _ m).trans_lt K.lt)
    obtain ⟨f,B⟩ := P.respond G HG
    have Z : w ≤ f w := FT _ (by simp [G]) _ _ _ ⟨B.mono,B.fix,B.bound,B.keep⟩
      (fun z m Zv => B.fix _ m (Zv.trans_lt Vj))
    exact (W.not_ge (Z.trans_eq (B.pin 0 (by decide) (show w ∈ G from Finset.mem_insert_self _ _)))).elim
  exact (show Reach j l from T.1).lower (W.le.trans K.le) (le_of_not_gt (K.2 h))

include hreg in
theorem quiet_outgoing_roof_reached (U : QuietObstruction q d t δ)
    (Q : ReachCofinal j j) (Act : AnyMotion (o) d j) (B : j ≤ t)
    (P : DirectPin j w k) (W : j < w) (K : w ⋖ k) : Reach j k := by
  have Room (a) (D : d < a) (V : a ≤ j) (z) (R : Reach a z) :=
    U.base.top.2 (reach_trans (Reach.lower U.base.top.1 (U.limit.1.trans D).le (V.trans B)) R)
  obtain ⟨l,L⟩ := bounded_reach_top (Room j Act.choose_spec.1 le_rfl)
  exact outgoing_roof_reached_at_cofinal hreg Q ((botElem_le hreg _).trans_lt U.limit.1) Act.choose_spec.1 L Room P W K

#print axioms outgoing_roof_reached_at_cofinal
#print axioms quiet_outgoing_roof_reached
end LogicUnity.CrossRepo.DotJointPinsReachLimitOutgoingHorizon
