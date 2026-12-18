import LogicUnity.CrossRepo.ConeBuchholzLower
import LogicUnity.CrossRepo.DotConeCompactRankEndpoint

/-! Carlson's cut is a fixed point of `x ↦ ω^(ω^x)`, so `B = O` is `Bheight = O`.

`O` is the order type of Carlson's terms below `D₀D_ω0` (A-R1524).  Its levels `D₀D_(n+1)0` have
epsilon numbers as indices (A-R1539) and are cofinal, so `O` is an epsilon number
(`O_epsilon`) and `mass O = O` (`mass_O`).  With the exact rank of `p_BO` (A-R1552) this gives
`bo_iff_height`: the rank of `p_BO` is `O` exactly when the supremum of the dialogue heights
of the fundamental floors is `O`. -/

namespace LogicUnity.CrossRepo.BOFixedPoint

open Ordinal
open LogicUnity.CrossRepo.DotBuchholzReference (level index level_sup)

local notation "OC" => LogicUnity.CrossRepo.DotBuchholzReference.O
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA2 LogicUnity.Lanes.AstraA

/-- **Carlson's cut is an epsilon number.** -/
theorem O_epsilon : (ω : Ordinal.{0}) ^ OC = OC := by
  refine le_antisymm ?_ (Ordinal.right_le_opow _ Ordinal.one_lt_omega0)
  have hsup : (ω : Ordinal.{0}) ^ OC = ⨆ n, (ω : Ordinal.{0}) ^ index (level n) := by
    rw [level_sup]
    exact (Ordinal.isNormal_opow Ordinal.one_lt_omega0).map_iSup Ordinal.bddAbove_of_small
  rw [hsup]
  refine Ordinal.iSup_le fun n => ?_
  have e : (ω : Ordinal.{0}) ^ index (level n) = index (level n) :=
    ConeBuchholzLower.E_index_level n
  rw [e]
  exact (Ordinal.typein_lt_type _ _).le

theorem mass_O : O9Gain2.mass OC = OC := by
  unfold O9Gain2.mass
  rw [O_epsilon, O_epsilon]

/-- **`B = OC` is `Bheight = OC`.** -/
theorem bo_iff_height : HasRankRaw Named.bo OC ↔ DotConeCompactRank.Bheight = OC :=
  DotConeCompactRank.calibration_fixedpoint_iff OC mass_O

end LogicUnity.CrossRepo.BOFixedPoint

#print axioms LogicUnity.CrossRepo.BOFixedPoint.O_epsilon
#print axioms LogicUnity.CrossRepo.BOFixedPoint.bo_iff_height
