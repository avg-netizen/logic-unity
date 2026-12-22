import LogicUnity.CrossRepo.DotRankNCTIterate

namespace LogicUnity.CrossRepo.DotRankNCTCofinal

open Ordinal Order
open LogicUnity.CrossRepo.BOPath.Above.Product
open LogicUnity.CrossRepo.RoadRankA LogicUnity.CrossRepo.RoadRankC
open LogicUnity.CrossRepo.DotRankNCTIterate

private abbrev O := Ordinal.{0}
variable {G : O → O} {α β γ z : O}

theorem next_iter_mono (N : IsNormal G) (L : β ≤ γ) :
    nextOf (iter β G) z ≤ nextOf (iter γ G) z := by
  rcases L.eq_or_lt with E | B
  · rw [E]
  · have s := next_spec (iter_normal_any γ G) z
    obtain ⟨y,E⟩ := s.1.2
    have h := iter_fixed_of_lt N B y
    have P : nextOf (iter γ G) z ∈ Set.range (iter β G) := ⟨_,E ▸ h⟩
    exact (next_spec (iter_normal_any β G) z).2 ⟨s.1.1,P⟩

/-- A strict chain of values selected from an arbitrary cofinal family.
The selection is by value, not by the order of its presentation. -/
theorem strict_values {b : ℕ → O} (L : ∀ n, b n < α)
    (C : ∀ β < α, ∃ n, β < b n) :
    ∃ j : ℕ → ℕ, (∀ n, b (j n) < b (j (n+1))) ∧ (∀ n, b n < b (j (n+1))) := by
  classical
  have A (i n : ℕ) : ∃ k, max (b i) (b n) < b k :=
    C _ (max_lt (L i) (L n))
  choose next H using A
  let j : ℕ → ℕ := Nat.rec 0 (fun n i => next i n)
  exact ⟨j, fun n => (le_max_left _ _).trans_lt (H (j n) n),
    fun n => (le_max_right _ _).trans_lt (H (j n) n)⟩

/-- The rank of a true cofinal limit is the supremum of the ranks of its
actual approximants. No literal copy-chain theorem on sample counts is
needed and no monotonicity assumption is imposed on the approximants. -/
theorem next_iter_lim_general (N : IsNormal G) {b : ℕ → O}
    (L : ∀ n, b n < α) (C : ∀ β < α, ∃ n, β < b n) :
    nextOf (iter α G) z = ⨆ n : ℕ, nextOf (iter (b n) G) z := by
  obtain ⟨j,Inc,Bound⟩ := strict_values L C
  have Cof (β : O) (B : β < α) : ∃ n, β < b (j n) := by
    obtain ⟨n,H⟩ := C β B
    exact ⟨n+1,H.trans (Bound n)⟩
  rw [iter_lim_general N (fun n => L (j n)) Cof,
    family_next (fun n => iter_normal_any (b (j n)) G)
      (fun n y => iter_fixed_of_lt N (Inc n) y) z]
  apply le_antisymm
  · exact Ordinal.iSup_le fun n => Ordinal.le_iSup _ (j n)
  · exact Ordinal.iSup_le fun n => (next_iter_mono N (Bound n).le).trans
      (Ordinal.le_iSup _ (n+1))

theorem iter_keeps_base {T : ℕ → LogicUnity.TrackA.Raw.Pat} (J : Jumps T G)
    (α : O) (y : O) : G (iter α G y) = iter α G y := by
  by_cases Z : α = 0
  · subst α
    rw [iter_zero]
    exact large_sound.fixes J y
  · exact (mem_iter_positive J.normal Z).mp ⟨y,rfl⟩ 0 (pos_iff_ne_zero.mpr Z) 0

#print axioms next_iter_mono
#print axioms next_iter_lim_general
#print axioms iter_keeps_base
end LogicUnity.CrossRepo.DotRankNCTCofinal
