import Mathlib.Order.Filter.Basic

/-! A uniform limit of disjoint deterministic graph types lies on no
single functional graph. -/
namespace LogicUnity.TrackA.GraphNeutralLimit

open Filter

variable {I X Y : Type*} (U : Filter I) (V : Filter X) [V.NeBot]

theorem no_graph_in_limit
    (f : I → X → Y) (mask : I → X → Prop)
    (large : ∀ i, ∀ᶠ x in V, mask i x)
    (separated : ∀ i j, i ≠ j → ∀ x, mask i x → mask j x → f i x ≠ f j x)
    (two : ∀ p : I → Prop, (∀ᶠ i in U, p i) → ∃ i j, p i ∧ p j ∧ i ≠ j)
    (g : X → Y) :
    ¬ (∀ᶠ i in U, ∀ᶠ x in V, f i x = g x) := by
  intro h
  obtain ⟨i,j,hi,hj,hij⟩ := two _ h
  obtain ⟨x,hx,hy,hm,hn⟩ := (hi.and (hj.and ((large i).and (large j)))).exists
  exact separated i j hij x hm hn (hx.trans hy.symm)

end LogicUnity.TrackA.GraphNeutralLimit
