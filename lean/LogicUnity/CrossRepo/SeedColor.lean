import LogicUnity.CrossRepo.SeedSplit
import Mathlib.Data.Fintype.Prod

/-! A finite code for seed pairs and a sharp bound on how many codes are needed. -/

namespace LogicUnity.CrossRepo.Seed

abbrev Color (k : ℕ) := Fin k × Fin (2*k+1)

/-- The second coordinate uses 0 for equality, 1 through k for increasing
pairs and k+1 through 2k for decreasing pairs. -/
def color (k : ℕ) (hk : 0 < k) (a b : ℕ) : Color k :=
  (⟨min (k-1) (min a b), by omega⟩,
   ⟨if a ≤ b then min k (b-a) else k + min k (a-b), by split <;> omega⟩)

theorem color_eq_iff {k a b c d : ℕ} (hk : 0 < k) :
    color k hk a b = color k hk c d ↔ Same k a b c d := by
  simp only [color, Prod.mk.injEq, Fin.mk.injEq, Same]
  by_cases ab : a ≤ b
  case' pos => rw [if_pos ab, min_eq_left ab, max_eq_right ab]
  case' neg => rw [if_neg ab, min_eq_right (le_of_not_ge ab), max_eq_left (le_of_not_ge ab)]
  all_goals
    by_cases cd : c ≤ d
    · rw [if_pos cd, min_eq_left cd, max_eq_right cd]
      omega
    · rw [if_neg cd, min_eq_right (le_of_not_ge cd), max_eq_left (le_of_not_ge cd)]
      omega

/-- Realize both truncated lengths by their least possible values. -/
def reprPair (k : ℕ) (C : Color k) : ℕ × ℕ :=
  if C.2.val ≤ k then (C.1.val, C.1.val + C.2.val)
  else (C.1.val + (C.2.val - k), C.1.val)

theorem color_repr {k : ℕ} (hk : 0 < k) (C : Color k) :
    color k hk (reprPair k C).1 (reprPair k C).2 = C := by
  rcases C with ⟨⟨x, hx⟩, ⟨y, hy⟩⟩
  by_cases h : y ≤ k <;>
    simp only [reprPair, h, ↓reduceIte, color, Prod.mk.injEq, Fin.mk.injEq] <;>
    split <;> omega

/-- Any finite encoding whose equality guarantees agreement must have at
least one distinct value for each canonical pair. -/
theorem color_minimal {k : ℕ} (hk : 0 < k) {α : Type} [Fintype α] (f : ℕ → ℕ → α)
    (sound : ∀ a b c d, f a b = f c d → Same k a b c d) :
    k*(2*k+1) ≤ Fintype.card α := by
  let encode (C : Color k) := f (reprPair k C).1 (reprPair k C).2
  have inj : Function.Injective encode := by
    intro C D h
    have equal := (color_eq_iff hk).mpr (sound _ _ _ _ h)
    rwa [color_repr hk C, color_repr hk D] at equal
  simpa only [Color, Fintype.card_prod, Fintype.card_fin] using
    Fintype.card_le_of_injective encode inj

end LogicUnity.CrossRepo.Seed
