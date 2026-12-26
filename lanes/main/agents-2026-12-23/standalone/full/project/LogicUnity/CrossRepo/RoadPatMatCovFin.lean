-- Origin: logic-unity, module LogicUnity.CrossRepo.RoadPatMatCovFin; 7 of 479 lines, cut by cut.py.
-- Author: Claude Opus 5.6 (co-author line of the commit).
import LogicUnity.CrossRepo.RoadPatMatHunRow

/-! # RoadPatMatCovFin

1 of the 30 declarations of the library file are kept. Used by other files, or end theorems, in the namespace LogicUnity.CrossRepo.PatMat:
`anc_chain_iff`.
-/

namespace LogicUnity.CrossRepo.PatMat

set_option linter.unusedVariables false

theorem anc_chain_iff {N K k i j : ℕ} (hk : k ≤ N) (hj : j ≤ K) : Anc (ent (chain N K)) k i j ↔ i < j := by
  refine ⟨Anc.lt, fun h => ?_⟩
  induction k generalizing i j with
  | zero => exact h
  | succ k ih =>
    have v {p : ℕ} (hp : p ≤ K) : ent (chain N K) p k = p := by rw [ent_chain, if_pos ⟨hp, by omega⟩]
    refine ⟨ih (by omega) hj h, by rw [v (by omega), v hj]; exact h, fun x h1 h2 _ => by rw [v (by omega), v (by omega)]; exact h2⟩

end LogicUnity.CrossRepo.PatMat
