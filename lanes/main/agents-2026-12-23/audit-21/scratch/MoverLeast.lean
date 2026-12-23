import LogicUnity.CrossRepo.RoadCrossRootMainMeasCalcMove

/-! A pattern with a mover that has a pointwise least copy along ω: two seeds, the mover takes the first to the second.
So `no_least_copy` is about its own pattern, not about all patterns with movers. -/
namespace Audit21
open Cardinal LogicUnity.CrossRepo.MainMeasCalc
universe u
variable {θ : Cardinal.{u}}

def one (_ : Unit) (x y : Fin 2) : Prop := x = 0 ∧ y = 1

theorem mover_least : ∃ p : Fin 2 → Pos θ ℕ, (Copy (seeds θ 2) p ∧ Moves p one) ∧
    ∀ q : Fin 2 → Pos θ ℕ, Copy (seeds θ 2) q ∧ Moves q one → ∀ x, p x ≤ q x := by
  refine ⟨move (fun i : Fin 2 => (i : ℕ)) ∘ seeds θ 2, ⟨⟨_, fun _ _ h => h, rfl⟩, (moves_seeds _ one).mpr fun _ =>
    ⟨fun i => i + 1, fun _ _ h => Nat.add_lt_add_right h 1, ?_⟩⟩, ?_⟩
  · rintro x y ⟨rfl, rfl⟩; rfl
  · rintro _ ⟨⟨ρ, hρ, rfl⟩, -⟩ x
    have le : (x : ℕ) ≤ ρ x := by
      have h : ρ 0 < ρ 1 := hρ (by decide)
      fin_cases x <;> simp <;> omega
    rcases le.lt_or_eq with l | e
    · exact le_of_lt (Sum.Lex.inr_lt_inr_iff.mpr (Prod.Lex.toLex_lt_toLex.mpr (.inl l)))
    · exact le_of_eq (congrArg (fun i => Pos.at i _) e)
end Audit21
#print axioms Audit21.mover_least
