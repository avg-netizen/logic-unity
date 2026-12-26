-- Origin: logic-unity, module LogicUnity.CrossRepo.RoadWallsAddUniqueCore; 15 of 47 lines, cut by cut.py.
-- Author: Claude Opus 5.6 (co-author line of the commit).
import LogicUnity.CrossRepo.RoadWallsAddCore
import LogicUnity.CrossRepo.RoadWallsAddUnique

/-! # RoadWallsAddUniqueCore

3 of the 4 declarations of the library file are kept. Used by other files, or end theorems, in the namespace LogicUnity.CrossRepo.RoadWallsAddUnique:
`isoCopy_add`.
-/

namespace LogicUnity.CrossRepo.RoadWallsAddUnique

open Classical Ordinal OriginalProblems.Patterns Proofs.N61 RoadWallsAddDef RoadWallsAddHat RoadWallsAddThree RoadWallsAddCore

private abbrev O := Ordinal.{0}

variable {R : Rows} {n : ℕ} {U : Finset O}

lemma exact_add (hR : presents (· ≤ n) true R) (n2 : 2 ≤ n) (n3 : n ≤ 3) : Exact R n := fun U f hU m => by
  rcases (show n = 2 ∨ n = 3 by omega) with rfl | rfl
  · exact minimal_exact_add_two hR hU m
  · exact minimal_exact_add hR hU m

/-- **With addition, orders 2 and 3: every finite closed set has an isomorphic copy in the core that lies below all its coverings.** -/
theorem isoCopy_add (hR : presents (· ≤ n) true R) (n2 : 2 ≤ n) (n3 : n ≤ 3) (hU : AddClosed (U : Set O)) :
    ∃ u, ACov R n U u ∧ (∀ g, ACov R n U g → ∀ x ∈ U, u x ≤ g x) ∧ (∀ x ∈ U, u x ∈ sourceCore n true R) ∧
      (∀ x ∈ U, ∀ y ∈ U, ∀ k, 1 ≤ k → k ≤ n → (R k (u x) (u y) ↔ R k x y)) ∧
      ∀ x ∈ U, ∀ y ∈ U, ∀ z ∈ U, u x + u y = u z ↔ x + y = z := by
  obtain ⟨u, hu, le⟩ := least_add hR n2 n3 hU
  have m : AMin R n U u := ⟨hu, fun g hg _ => le g hg⟩
  have E := exact_add hR n2 n3
  exact ⟨u, hu, le, fun x hx => (core_eq_of_exact hR E _).1 ⟨_, image_minSet hU m, Finset.mem_image_of_mem u hx⟩, E U u hU m,
    fun x hx y hy z hz => add_iff hU hu hx hy hz⟩

end LogicUnity.CrossRepo.RoadWallsAddUnique
