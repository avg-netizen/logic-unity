import LogicUnity.CrossRepo.RoadCrossRootWqoFive
import LogicUnity.CrossRepo.JointPinsRankMeasure

/-!
# The least root at which the comparison by rows fails, under a rank-into-rank embedding

* **`least_five_rank`**: if some rank `V_o`, `o` zero or a limit, has a nontrivial elementary map to itself (the hypothesis of `Hierarchy.rank_all`), five is the least number of rows of a valid ranked root at which the comparison by rows fails.
-/

namespace LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.Unst
open LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages Hierarchy

universe u

theorem least_five_rank {o : Ordinal.{u}} (ho : Order.IsSuccPrelimit o) (e : RankEmbedding o) (h : MovesObject e) : IsLeast failRows 5 :=
  least_five fun P v => rank_all (ho:=ho) e h P v

end LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.Unst
