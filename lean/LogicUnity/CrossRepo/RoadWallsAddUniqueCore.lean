import LogicUnity.CrossRepo.RoadWallsAddUnique
import LogicUnity.CrossRepo.RoadWallsAddCore

/-!
# Isominimal copies with addition, orders 2 and 3

`U` is a finite set of ordinals, closed under summands.
* `isoCopy_add`: `U` has an isomorphic copy (rows and sums) inside the core that lies pointwise below all coverings of `U`. This is Carlson's
  theorem on isominimal copies; for order 2 it is Carlson 2009, section 14 (for his variant of the relations), for order 3 it is new here.
* `minSet_iff`: no covering makes `U` smaller at any point if and only if every covering lies above `U`.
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

/-- The least sets are the isominimal sets: every covering lies above them. -/
theorem minSet_iff (hR : presents (· ≤ n) true R) (n2 : 2 ≤ n) (n3 : n ≤ 3) :
    MinSet R n U ↔ AddClosed (U : Set O) ∧ ∀ g, ACov R n U g → ∀ x ∈ U, x ≤ g x := by
  refine ⟨fun h => ⟨h.1, fun g hg x hx => ?_⟩, fun h => ⟨h.1, cov_id U, fun g hg _ => h.2 g hg⟩⟩
  obtain ⟨u, hu, le⟩ := least_add hR n2 n3 h.1
  exact (h.2.2 u hu (le id (cov_id U)) x hx).trans (le g hg x hx)

#print axioms isoCopy_add
#print axioms minSet_iff

end LogicUnity.CrossRepo.RoadWallsAddUnique
