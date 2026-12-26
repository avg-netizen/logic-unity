import LogicUnity.CrossRepo.RoadFootRankAll
import LogicUnity.CrossRepo.RoadFootBetween

/-!
# Sizes for lists of bounds

`RoadFootRankAll.start_eq` (without bounds, 0 (n + 2) has the size of F nested n times more) together with the theorems that compare lists of
bounds with the system without bounds.

* `words_eq`: `start_eq` for plain words, with the definitions of `RoadFootWords`.
* `below`: from below, for all lists. Each kind with a bound of at least 2 gives one nesting; the other bounds are arbitrary.
* `between_eq`: one kind with bound 1 between kinds without a bound does not count.

One bound of at least 2 with bounds 0 and 1 below it: `RoadFootRankSwallow.swallow_eq`.
-/

namespace LogicUnity.CrossRepo.RoadFootRankTable
open RoadFootReachMono RoadFootReachEnds RoadFootReachCount Ordinal LogicUnity.FoothillSystems
open RoadFootTwoAll (start)
variable {E : Type} [LinearOrder E] [WellFoundedLT E]

/-- **For plain words**, without a bound: the word 0 (n + 2) has exactly the size of F nested n times more. -/
theorem words_eq (n : ℕ) (Q : Col (Fn n).D (Fin 2) E) : (RoadFootWords.ends (fun _ => none) (N := n + 2) (by omega)).rank = typeLT E := by
  rw [RoadFootWords.rank_start _ n, RoadFootOne.no_bound (m := RoadFootWords.bound fun _ => none) (fun i => rfl)]
  exact RoadFootRankAll.start_eq n Q
/-- **From below only the number K of kinds with a bound of at least 2 counts**, and each of them gives one nesting. -/
theorem below {I : Set ℕ} {m : ℕ → ℕ∞} (hI : ∀ i ∈ I, 2 ≤ m i) {t K : ℕ} (hK : lv I t = K) (Q : Col (Fn K).D (Fin 2) E) :
    typeLT E ≤ (ends_bd m (start t)).rank := by
  subst hK; rw [← RoadFootRankAll.start_eq _ Q]; exact RoadFootBetween.lower hI t
/-- One kind with bound 1, no bounds below it, bounds of at least 2 or none above it: it does not count. -/
theorem between_eq {m : ℕ → ℕ∞} {l t : ℕ} (ht : l + 2 ≤ t) (h1 : m (l + 1) = 1) (h2 : ∀ i, 0 < i → i ≤ l → m i = ⊤)
    (h3 : ∀ i, l + 1 < i → i ≤ t → 2 ≤ m i) (Q : Col (Fn (t - 1)).D (Fin 2) E) : (ends_bd m (start t)).rank = typeLT E :=
  (RoadFootBetween.between ht h1 h2 h3).trans (RoadFootRankAll.start_eq _ Q)
end LogicUnity.CrossRepo.RoadFootRankTable
