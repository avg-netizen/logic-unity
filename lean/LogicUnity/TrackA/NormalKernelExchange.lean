import Mathlib.Order.Filter.Basic

/-! The large outer filter can decide all small inner columns at once.
This gives the adjacent exchange used to sort ordinary normal kernels. -/
namespace LogicUnity.TrackA.NormalKernelExchange

open Filter

variable {A B : Type*} (U : Filter A) [U.NeBot]

/-- A complete filter with a decision for every fiber selects one value
from a small indexed family. -/
theorem small_label_constant
    (f : A → B)
    (all : ∀ P : B → A → Prop, (∀ j, ∀ᶠ a in U, P j a) → ∀ᶠ a in U, ∀ j, P j a)
    (decides : ∀ j, (∀ᶠ a in U, f a = j) ∨ (∀ᶠ a in U, f a ≠ j)) :
    ∃ j, ∀ᶠ a in U, f a = j := by
  by_contra none
  have bad := all (fun j a => f a ≠ j) (fun j => (decides j).resolve_left (not_exists.mp none j))
  obtain ⟨a,h⟩ := bad.exists
  exact h (f a) rfl

/-- With simultaneous decisions of all small columns, the two Fubini
orders give exactly the same truth value. -/
theorem exchange (V : Filter B) (P : A → B → Prop)
    (all : ∀ Q : B → A → Prop, (∀ j, ∀ᶠ a in U, Q j a) → ∀ᶠ a in U, ∀ j, Q j a)
    (decides : ∀ j, (∀ᶠ a in U, P a j) ∨ (∀ᶠ a in U, ¬ P a j)) :
    (∀ᶠ a in U, ∀ᶠ j in V, P a j) ↔ ∀ᶠ j in V, ∀ᶠ a in U, P a j := by
  have uniform : ∀ᶠ a in U, ∀ j, P a j ↔ ∀ᶠ b in U, P b j := by
    apply all
    intro j
    rcases decides j with yes | no
    · exact yes.mono (fun _ h => iff_of_true h yes)
    · have n : ¬ (∀ᶠ a in U, P a j) := by
        intro h
        obtain ⟨_,e,z⟩ := (h.and no).exists
        exact z e
      exact no.mono (fun _ h => iff_of_false h n)
  constructor
  · intro left
    obtain ⟨a,p,u⟩ := (left.and uniform).exists
    exact p.mono (fun j h => (u j).mp h)
  · intro right
    exact uniform.mono (fun _ u => right.mono (fun j h => (u j).mpr h))

end LogicUnity.TrackA.NormalKernelExchange
