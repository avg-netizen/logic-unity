import LogicUnity.CrossRepo.RoadMixedSetFit

/-!
# Mixed sets, part 4: beginnings, and why no condition place by place describes the Mixed sets

* `mixed_length`: a Mixed tape over the base ε has 8 rows, or at least 24. No hypothesis on F.
* **`beginning`**: if F is total, some Mixed set has a beginning with 11 points that is a closed set and no Mixed set.
* **`no_local`**: if F is total, the Mixed sets are not the lists that begin with four points and of which all beginnings have a property Q, whatever Q is. The closed sets are of this kind (`clo_local`).
-/

namespace LogicUnity.CrossRepo.MainBench
open LogicUnity.TrackA LogicUnity.TrackA.Raw RawBLPWellFormed LogicUnity.CrossRepo.RealizeTapeRecognition
open LogicUnity.CrossRepo.PointerCover.Stack LogicUnity.CrossRepo.PointerCover.Stack.Mixed.Parse
open BOPath.Above BOPath.Above.Product
open AppDyadicCritical (Leveled)

set_option autoImplicit false

namespace Dse

theorem mixed_length {U : Pat} (h : InLanguage epsStep U) : U.length = 8 ∨ 24 ≤ U.length := by
  obtain ⟨p, -, rfl⟩ := h
  rw [Mixed.tape, List.length_append, show stem.length = 3 by decide]
  by_cases e : p.rows epsStep = factorRows
  · left; rw [e]; decide
  · right
    have := beyond epsilon_jump.toSegment p e
    rw [show (epsStep 5).length = 2 by decide] at this
    omega

/-- The rows of a beginning are rows of the list. -/
theorem test_take {xs : List ℕ} {m i : ℕ} {r : Row × ℕ} (q : RowAt i r) (hi : i + 1 < m) : RealizeTapeRecognition.test (xs.take m) r = RealizeTapeRecognition.test xs r := by
  unfold RealizeTapeRecognition.test
  congr 1
  refine List.map_congr_left fun a ha => ?_
  have := (asked_of q hi).2.1 a ha
  simp only [RealizeTapeRecognition.read, List.getD_eq_getElem?_getD, List.getElem?_take, if_pos this]

/-- The closed sets are described place by place. -/
theorem Clo.take {xs : List ℕ} (h : Clo xs) {m : ℕ} (m4 : 4 ≤ m) : Clo (xs.take m) := by
  obtain ⟨so, l, b, H⟩ := h
  have bv := (valid_iff_syntax (P := base)).mpr (by decide)
  refine ⟨so.sublist (List.take_sublist _ _), by simp; omega, fun r q => ?_, fun i i3 il => ?_⟩
  · obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp q
    have k2 : k < 2 := hk
    rw [test_take (bv.rows k hk) (by omega)]; exact b _ q
  · have il : i + 1 < m ∧ i + 1 < xs.length := by simpa using il
    obtain ⟨r, q, t⟩ := H i i3 il.2
    exact ⟨r, q, by rw [test_take q il.1]; exact t⟩

theorem clo_local (xs : List ℕ) : Clo xs ↔ 4 ≤ xs.length ∧ ∀ m, 4 ≤ m → m ≤ xs.length → Clo (xs.take m) :=
  ⟨fun h => ⟨h.2.1, fun _ a _ => h.take a⟩, fun h => by simpa using h.2 _ h.1 le_rfl⟩

/-- **A Mixed set with a beginning that is closed and not Mixed.** -/
theorem beginning (H : Leveled) : ∃ xs, MixedSet xs ∧ Clo (xs.take 11) ∧ (xs.take 11).length = 11 ∧ ¬ MixedSet (xs.take 11) := by
  obtain ⟨xs, h⟩ := fit_chart H
  have l : xs.length = 49 := by have := h.length; rw [fit_rank.2.2.1] at this; exact this
  have s : MixedSet xs := ⟨_, M_in legal2.1, h⟩
  have t : (xs.take 11).length = 11 := by simp [l]
  refine ⟨xs, s, s.clo.take (by omega), t, ?_⟩
  rintro ⟨U, m, a⟩
  have := a.length
  rcases mixed_length m with e | e <;> omega

/-- **No condition on the beginnings describes the Mixed sets.** -/
theorem no_local (H : Leveled) (Q : List ℕ → Prop) : ¬ ∀ xs, MixedSet xs ↔ 4 ≤ xs.length ∧ ∀ m, 4 ≤ m → m ≤ xs.length → Q (xs.take m) := by
  intro h
  obtain ⟨xs, s, -, t, n⟩ := beginning H
  refine n ((h _).mpr ⟨by omega, fun m a b => ?_⟩)
  have q := ((h xs).mp s).2 m a (b.trans (by simp))
  rwa [List.take_take, min_eq_left (by omega)]

end Dse
end LogicUnity.CrossRepo.MainBench
