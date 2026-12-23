import LogicUnity.CrossRepo.RoadCrossRootWqoGapMap
import LogicUnity.CrossRepo.RoadCrossRootOpsLiftGap
/-!
# CROSS-ROOT: a structural well-quasi-order on all names below `C`

The gap theorem removes the hypothesis of `lift_wqo` and `lift_names`.
* **`cone_wqo`**: `LiftEmb` is a well-quasi-order on the tapes of the chain cones with rank below `C` and without a row `V`.
* **`names_wqo`**: `liftC` is a well-quasi-order on the names below `C`. With `liftC_refl`, `liftC_trans`, `liftC_antisymm`, `liftC_ord` it is a partial order there that the order of the ordinals extends.
-/
namespace LogicUnity.CrossRepo.RoadCrossRoot.WqoGap
open LogicUnity.TrackA.Raw LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.Shape
open Alexander313.Carlson (coreBound)
theorem cone_wqo (P : ℕ → LogicUnity.TrackA.Raw.Pat) (hP : ∀ i, InCh (P i)) (r : ∀ i, ∃ x < coreBound, HasRankRaw (P i) x) (v : ∀ i, NoV (P i)) : ∃ i j, i < j ∧ LiftEmb (P i) (P j) :=
  lift_wqo gap_law_holds P hP r v
theorem names_wqo : WellQuasiOrdered fun u v : {u : CNam // u.ord < coreBound} => liftC u.1 v.1 := lift_names gap_law_holds
end LogicUnity.CrossRepo.RoadCrossRoot.WqoGap

#print axioms LogicUnity.CrossRepo.RoadCrossRoot.WqoGap.cone_wqo
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.WqoGap.names_wqo
