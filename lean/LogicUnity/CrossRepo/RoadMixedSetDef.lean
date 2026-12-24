import LogicUnity.CrossRepo.RoadMixedSetLink
import LogicUnity.CrossRepo.RoadCrossRootMainBenchOcc

/-!
# Mixed sets, part 2: the definition, and what it depends on

`MixedSet xs`: the list xs of critical names is a chart of some Mixed tape over the base ε. No hypothesis on F.

* **`mixedSet_same`**: for increasing lists it depends only on the answers to all rows (`SameRows`).
* **`mixedSetB_iff`**: the program `mixedSetB` decides it. It goes through all tables of the right length and asks the parser; it is no description on points.
* `MixedSet.clo`: a Mixed set is a closed set.
-/

namespace LogicUnity.CrossRepo.MainBench
open LogicUnity.TrackA LogicUnity.TrackA.Raw RawBLPWellFormed LogicUnity.CrossRepo.RealizeTapeRecognition
open LogicUnity.CrossRepo.PointerCover.Stack LogicUnity.CrossRepo.PointerCover.Stack.Mixed.Parse
open BOPath.Above.Product (epsStep epsilon_jump)

set_option autoImplicit false

namespace Dse

/-- A chart of a tape is a chart for every increasing list with the same rows. -/
theorem admitted_same {P : Pat} {xs ys : List ℕ} (h : Admitted P xs) (so : ys.Pairwise (· < ·)) (r : SameRows xs ys) : Admitted P ys := by
  refine ⟨h.valid, r.1 ▸ h.length, so, fun q m => ?_⟩
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp m
  have := h.length
  exact (r.2 _ _ (asked_of (h.valid.rows i hi) (by omega))).symm.trans (h.rows _ m)

/-- **The list xs is a chart of some Mixed tape.** -/
def MixedSet (xs : List ℕ) : Prop := ∃ U, InLanguage epsStep U ∧ Admitted U xs

theorem MixedSet.clo {xs : List ℕ} : MixedSet xs → Clo xs := fun ⟨U, _, h⟩ => (closed_iff xs).mp ⟨U, h⟩

/-- **Being a Mixed set depends only on the rows that hold.** -/
theorem mixedSet_same {xs ys : List ℕ} (sx : xs.Pairwise (· < ·)) (sy : ys.Pairwise (· < ·)) (r : SameRows xs ys) : MixedSet xs ↔ MixedSet ys :=
  ⟨fun ⟨U, l, h⟩ => ⟨U, l, admitted_same h sy r⟩, fun ⟨U, l, h⟩ => ⟨U, l, admitted_same h sx r.symm⟩⟩

/-! ### A program -/

/-- All lists of length n with entries from S. -/
def lists {α : Type} (S : List α) : ℕ → List (List α)
  | 0 => [[]]
  | n + 1 => S.flatMap fun a => (lists S n).map (a :: ·)
theorem mem_lists {α : Type} {S : List α} : ∀ {P : List α}, (∀ a ∈ P, a ∈ S) → P ∈ lists S P.length
  | [], _ => by simp [lists]
  | a :: P, h => by
    simp only [lists, List.length_cons, List.mem_flatMap, List.mem_map]
    exact ⟨a, h a (by simp), P, mem_lists fun b m => h b (by simp [m]), rfl⟩

/-- All rows with places below n and a step at most n. -/
def allRows (n : ℕ) : Pat := (List.range n).sublists ×ˢ List.range (n + 1)

theorem mem_allRows {P : Pat} (v : Valid P) : ∀ r ∈ P, r ∈ allRows (P.length + 2) := by
  intro r hr
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hr
  have q := v.rows i hi
  have a := asked_of q (show i + 1 + 1 < P.length + 2 by omega)
  have sub : P[i].1.Sublist (List.range (P.length + 2)) := sub_range q.increasing a.2.1
  have u := (step_le q.step).trans (by simpa using sub.length_le)
  exact List.mem_product.mpr ⟨List.mem_sublists.mpr sub, List.mem_range.mpr (Nat.lt_succ_of_le u)⟩

/-- Tries all tables. -/
def mixedSetB (xs : List ℕ) : Bool :=
  (lists (allRows xs.length) (xs.length - 2)).any fun U => (decode (epsStep 5) U).isSome && check U xs

/-- **The program decides whether xs is a Mixed set.** -/
theorem mixedSetB_iff (xs : List ℕ) : mixedSetB xs = true ↔ MixedSet xs := by
  simp only [mixedSetB, List.any_eq_true, Bool.and_eq_true, check_iff, decode_spec epsilon_jump.toSegment]
  refine ⟨fun ⟨U, _, h⟩ => ⟨U, h⟩, fun ⟨U, h⟩ => ⟨U, ?_, h⟩⟩
  have e := h.2.length
  have := mem_lists (mem_allRows h.2.valid)
  rwa [← e, show U.length = xs.length - 2 by omega] at this

end Dse
end LogicUnity.CrossRepo.MainBench
