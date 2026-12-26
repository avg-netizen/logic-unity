import Mathlib.Order.WellFounded
import Mathlib.Order.BoundedOrder.Basic
import Mathlib.Tactic

/-!
# Termination from one reflected statement

Setting: a set `A` with an operation, acting on a linear order `K` by monotone maps, and a point
`crit a` with `γ < act a γ` for `crit a ≤ γ < ⊤`. No distributivity, no agreement relation.
`Bounded a δ` says that some infinite chain `a, a * b₀, (a * b₀) * b₁, …` has all its points
`crit` below `δ`.

`no_bounded_chain_iff`: if `K` is well-ordered, then there are no bounded chains if and only if
`Bounded` is reflected by the operation: a bound `δ` for `a * b` gives a bound `ε` for `b` with
`act a ε ≤ δ`. For embeddings of a limit rank `V_λ` a chain is no element of `V_λ`, so the condition
is not an instance of elementarity on `V_λ`; it is one for embeddings that also respect `Σ¹₁`
statements over `V_λ`. The known proof from the weaker hypothesis (R. Dougherty, in P. Dehornoy's
chapter of the Handbook of Set Theory, Lemma 1.30) uses a local measure instead.
-/

namespace LogicUnity.FoothillOneFunction

/-- Monotone maps with a point from which on they move everything up. -/
structure Moves (A K : Type*) [LinearOrder K] [OrderTop K] where
  op : A → A → A
  act : A → K → K
  crit : A → K
  act_mono : ∀ a, Monotone (act a)
  lt_act : ∀ a γ, crit a ≤ γ → γ < ⊤ → γ < act a γ

namespace Moves

variable {A K : Type*} [LinearOrder K] [OrderTop K] (M : Moves A K)

/-- Some infinite chain from `a` has all its points below `δ`. -/
def Bounded (a : A) (δ : K) : Prop :=
  ∃ c b : ℕ → A, c 0 = a ∧ (∀ n, c (n + 1) = M.op (c n) (b n)) ∧ ∀ n, M.crit (c n) < δ

/-- A bound for `a * b` comes from a bound for `b`. -/
def Reflects : Prop :=
  ∀ a b δ, δ < ⊤ → M.Bounded (M.op a b) δ → ∃ ε, M.Bounded b ε ∧ M.act a ε ≤ δ

theorem not_bounded [WellFoundedLT K] (h : M.Reflects) (a : A) (δ : K) (hδ : δ < ⊤) :
    ¬ M.Bounded a δ := by
  induction δ using WellFoundedLT.induction generalizing a with
  | ind δ ih =>
    rintro ⟨c, b, rfl, hc, hb⟩
    obtain ⟨ε, hε, hle⟩ := h (c 0) (b 0) δ hδ
      ⟨fun n => c (n + 1), fun n => b (n + 1), hc 0, fun n => hc (n + 1), fun n => hb (n + 1)⟩
    have hδε : δ ≤ ε := by
      by_contra hlt
      exact ih ε (not_le.mp hlt) (b 0) ((not_le.mp hlt).trans hδ) hε
    exact absurd ((M.lt_act (c 0) δ (hb 0).le hδ).trans_le ((M.act_mono _ hδε).trans hle))
      (lt_irrefl _)

/-- On a well-order: no bounded chains if and only if `Bounded` is reflected. -/
theorem no_bounded_chain_iff [WellFoundedLT K] :
    (∀ a δ, δ < ⊤ → ¬ M.Bounded a δ) ↔ M.Reflects :=
  ⟨fun h _ _ δ hδ hB => absurd hB (h _ δ hδ), fun h a δ hδ => M.not_bounded h a δ hδ⟩

end Moves

end LogicUnity.FoothillOneFunction
