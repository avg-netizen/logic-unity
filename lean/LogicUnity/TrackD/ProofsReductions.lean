import LogicUnity.TrackD.ProofsStratified

/-!
# LogicUnity.TrackD.ProofsReductions

Track D, round 4 (notes D-R04): the last test for D-I.  Two neighbours of left
self-distributivity that could have carried a second tower are, as laws, left
self-distributivity again.

* `ternary_iff_pairs` — a ternary operation is left self-distributive iff the binary
  operation `(a, b) ▷ (c, d) = (f a b c, f a b d)` on pairs is.
* `ternary_of_binary_left`, `ternary_of_binary_right`, `ternary_of_binary_comp` — from a
  binary left self-distributive `*`: `f a b c = a * c`, `b * c`, `a * (b * c)`.
* `twisted_iff_ld` — if `σ` is a bijective endomorphism of `*`, the twisted law
  `a * (b * c) = (a * b) * (σ a * c)` holds iff `a ▷ b = a * σ b` is left self-distributive.
* `twisted_id` — with `σ = id` the twisted law is the left law.
-/

namespace LogicUnity.TrackD

variable {α : Type}

/-- Ternary left self-distributivity. -/
def IsTernaryLD (f : α → α → α → α) : Prop :=
  ∀ a b c d e, f a b (f c d e) = f (f a b c) (f a b d) (f a b e)

/-- The binary operation on pairs attached to a ternary operation. -/
def pairOp (f : α → α → α → α) (p q : α × α) : α × α := (f p.1 p.2 q.1, f p.1 p.2 q.2)

/-- **Ternary left self-distributivity is binary left self-distributivity on pairs.** -/
theorem ternary_iff_pairs (f : α → α → α → α) :
    IsTernaryLD f ↔ IsLeftDistributive (pairOp f) := by
  constructor
  · intro h p q r
    exact Prod.ext (h p.1 p.2 q.1 q.2 r.1) (h p.1 p.2 q.1 q.2 r.2)
  · intro h a b c d e
    have := congrArg Prod.fst (h (a, b) (c, d) (e, e))
    exact this

theorem ternary_of_binary_left (op : α → α → α) (h : IsLeftDistributive op) :
    IsTernaryLD (fun a _ c => op a c) := fun a _ c _ e => h a c e

theorem ternary_of_binary_right (op : α → α → α) (h : IsLeftDistributive op) :
    IsTernaryLD (fun _ b c => op b c) := fun _ b _ d e => h b d e

theorem ternary_of_binary_comp (op : α → α → α) (h : IsLeftDistributive op) :
    IsTernaryLD (fun a b c => op a (op b c)) := by
  intro a b c d e
  show op a (op b (op c (op d e))) =
    op (op a (op b c)) (op (op a (op b d)) (op a (op b e)))
  rw [h b c (op d e), h b d e, h a (op b c) (op (op b d) (op b e)), h a (op b d) (op b e)]

/-- The twisted law. -/
def IsTwistedLD (op : α → α → α) (σ : α → α) : Prop :=
  ∀ a b c, op a (op b c) = op (op a b) (op (σ a) c)

theorem twisted_id (op : α → α → α) : IsTwistedLD op id ↔ IsLeftDistributive op := Iff.rfl

/-- **The twisted law is the left law for `a ▷ b = a * σ b`**, when `σ` is a bijective
endomorphism of `*`. -/
theorem twisted_iff_ld (op : α → α → α) (σ : α → α) (hσ : ∀ a b, σ (op a b) = op (σ a) (σ b))
    (hsurj : Function.Surjective σ) :
    IsTwistedLD op σ ↔ IsLeftDistributive (fun a b => op a (σ b)) := by
  constructor
  · intro h a b c
    show op a (σ (op b (σ c))) = op (op a (σ b)) (σ (op a (σ c)))
    rw [hσ, hσ]
    exact h a (σ b) (σ (σ c))
  · intro h a b c
    obtain ⟨b', rfl⟩ := hsurj b
    obtain ⟨c₁, rfl⟩ := hsurj c
    obtain ⟨c', rfl⟩ := hsurj c₁
    have := h a b' c'
    simp only [hσ] at this
    exact this

end LogicUnity.TrackD

#print axioms LogicUnity.TrackD.ternary_iff_pairs
#print axioms LogicUnity.TrackD.ternary_of_binary_comp
#print axioms LogicUnity.TrackD.twisted_iff_ld
