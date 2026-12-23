import LogicUnity.CrossRepo.JointPinsClosureSkipExtend

namespace LogicUnity.CrossRepo.DotJointPinsAccumulationHorizon

open JointPins JointPinsCoreLocation JointPinsStageOne JointPinsClosure SubtleOmega
open JointPinsClosureStuckLimit (QuietObstruction)
open JointPinsSlideDemandAndPrefixBridge (exists_covBy_of_noMaxOrder)
open JointPinsCoreHardWalls (reach_le reach_trans)
open JointPinsRoom (Age)
open DotJointPinsReachLimitGeometryWindow


universe u
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω]
variable (hreg : OmegaRegular Ω)
local notation "o" => botElem hreg
variable {q d t δ r l : Ω}

/-- With the base held fixed, the first finite level at or above the
protected limit is exactly its greatest reach. In particular trying to
supply even a fixed-base level at the limit itself cannot work. -/
theorem first_fixed_base_level_at_horizon
    (G : SourceGeometry (o) d d r t δ l)
    (NoAge : ∀ z, l < z → ¬Age d r z) :
    IsLeast {v | r ≤ v ∧ PrefixLevel d v} l := by
  haveI : NoMaxOrder Ω := hreg.noMaxOrder
  have R : Reach r l := G.top.1
  have dl : d < l := G.parent.lt.trans G.longer
  refine ⟨⟨G.longer.le, ?_⟩, ?_⟩
  · obtain ⟨s, K⟩ := exists_covBy_of_noMaxOrder l
    apply (prefix_level_iff dl K).mpr
    intro A
    exact NoAge s K.lt (E.comp (R.param G.parent.lt) A)
  · intro v hv
    change r ≤ v ∧ PrefixLevel d v at hv
    apply le_of_not_gt
    intro vl
    obtain ⟨s, K⟩ := exists_covBy_of_noMaxOrder v
    have dv := G.parent.lt.trans_le hv.1
    have sl : s ≤ l := le_of_not_gt (K.2 vl)
    exact (prefix_level_iff dv K).mp hv.2 (age_part hreg (R.param G.parent.lt) hv.1 K.le sl)

theorem no_active_level_before_horizon
    (G : SourceGeometry (o) d d r t δ l)
    (NoAge : ∀ z, l < z → ¬Age d r z) {v : Ω} (rv : r ≤ v) (vl : v < l) :
    ¬ActiveLevel (o) d v := fun A =>
  vl.not_ge ((first_fixed_base_level_at_horizon hreg G NoAge).2
    (show v ∈ {w | r ≤ w ∧ PrefixLevel d w} from
      ⟨rv, A.to_prefixLevel (G.parent.lt.le.trans rv)⟩))

#print axioms first_fixed_base_level_at_horizon
#print axioms no_active_level_before_horizon
end LogicUnity.CrossRepo.DotJointPinsAccumulationHorizon
