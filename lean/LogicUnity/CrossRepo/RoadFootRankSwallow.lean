import LogicUnity.CrossRepo.RoadFootSwallow
import LogicUnity.CrossRepo.RoadFootRankLow

/-!
# One bound of at least 2 on the top kind, bounds 0 and 1 below it: the size is that of F nested twice

`RoadFootSwallow.swallow_all` (the bounds 0 and 1 below do not count) and `RoadFootRankLow.start_eq` (the word 0 3) together.
-/

namespace LogicUnity.CrossRepo.RoadFootRankSwallow
open RoadFootReachMono RoadFootReachEnds Ordinal LogicUnity.FoothillSystems
open RoadFootTwoAll (start)
open RoadFootRankNest (FF)

/-- If the kinds 1, …, t − 1 have bounds 0 or 1, in any order, and kind `t` one of at least 2, or none, then the word 0 (t + 2) has
exactly the size of F nested twice, over two points. -/
theorem swallow_eq {m : ℕ → ℕ∞} {t : ℕ} (ht : 0 < t) (hm : ∀ i, 0 < i → i < t → m i ≤ 1) (h2 : 2 ≤ m t) {E : Type} [LinearOrder E]
    [WellFoundedLT E] (Q : Col FF (Fin 2) E) : (ends_bd m (start t)).rank = typeLT E :=
  (RoadFootSwallow.swallow_all ht hm h2).trans (RoadFootRankLow.start_eq Q)
end LogicUnity.CrossRepo.RoadFootRankSwallow
