import LogicUnity.CrossRepo.RoadCrossRootFoothillBare

/-!
# Two laws of `FoothillBare.Bare` that cannot be left out

Without "`a` fixes the points below `crit a`" there is a model with four elements and a chain that
alternates between two nontrivial elements (`fix_needed`). For left distributivity see
`FoothillChain.exists_periodic_chain`.
-/

namespace LogicUnity.FoothillSharp

/-- The operation; the element `2` is trivial. -/
def op : Fin 4 → Fin 4 → Fin 4 := ![![2, 2, 2, 1], ![2, 2, 2, 0], ![2, 2, 2, 2], ![2, 2, 2, 1]]
/-- The action on the points `0 < 1 < 2 = ⊤`. -/
def act : Fin 4 → Fin 3 → Fin 3 := ![![1, 2, 2], ![1, 2, 2], ![2, 2, 2], ![1, 2, 2]]
/-- The critical points. -/
def crit : Fin 4 → Fin 3 := ![1, 1, 2, 0]

theorem fix_needed :
    (∀ a b c, op a (op b c) = op (op a b) (op a c)) ∧
    (∀ a γ, crit a ≤ γ → γ < ⊤ → γ < act a γ) ∧ (∀ a, act a ⊤ = ⊤) ∧
    (∀ a b, crit (op a b) = act a (crit b)) ∧
    op 0 3 = 1 ∧ op 1 3 = 0 ∧ crit 0 < ⊤ ∧ crit 1 < ⊤ := by decide

end LogicUnity.FoothillSharp
