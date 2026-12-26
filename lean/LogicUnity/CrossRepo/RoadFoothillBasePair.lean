import LogicUnity.CrossRepo.RoadFoothillBaseJump
import Mathlib.SetTheory.Ordinal.Arithmetic

/-!
# When does a binary function in the base give the collapse?

A foothill (region L, lane E, 26 December 2026), companion of `RoadFoothillBaseJump`.

`mono_or_forget`: if the comparison of `p x y` and `p x' y` for `x < x' < y` always comes out the same, then in a
well-order (with a point that has infinitely many points below it) `p` grows strictly with `x`, or it does not depend on
`x`. In the first case `collapse` applies; `collapse_fun` is the statement for functions. `forget`: for `p x y = y` the
relation `≤₁` is the one of the order alone. `add_ok`: `y + x`, only for `y` in a given set and `x < y`, is of the first kind.
-/

namespace LogicUnity.CrossRepo.RoadFoothillBase.Jump

variable {M : Type*} [LinearOrder M]

/-- The graph of `p` for `x < y`, `y ∈ E`. -/
def Gr (E : Set M) (p : M → M → M) (x y z : M) : Prop := x < y ∧ y ∈ E ∧ z = p x y

theorem mono_or_forget [WellFoundedLT M] {E : Set M} {p : M → M → M}
    (same : ∀ x x' y u u' v, x < x' → x' < y → y ∈ E → u < u' → u' < v → v ∈ E →
      (p x y < p x' y ↔ p u v < p u' v) ∧ (p x' y < p x y ↔ p u' v < p u v))
    {y₀ : M} (hy : y₀ ∈ E) (s : ℕ → M) (hs : StrictMono s) (hs' : ∀ n, s n < y₀) :
    (∀ x x' y, x < x' → x' < y → y ∈ E → p x y < p x' y) ∨ ∀ x x' y, x < x' → x' < y → y ∈ E → p x y = p x' y := by
  rcases lt_trichotomy (p (s 0) y₀) (p (s 1) y₀) with h | h | h
  · exact .inl fun x x' y h1 h2 h3 => ((same _ _ _ _ _ _ h1 h2 h3 (hs zero_lt_one) (hs' 1) hy).1).2 h
  · refine .inr fun x x' y h1 h2 h3 => ?_
    have k := same _ _ _ _ _ _ h1 h2 h3 (hs zero_lt_one) (hs' 1) hy
    exact le_antisymm (not_lt.1 fun l => (k.2.1 l).ne h.symm) (not_lt.1 fun l => (k.1.1 l).ne h)
  · exfalso
    have d : ∀ n, p (s (n + 1)) y₀ < p (s n) y₀ := fun n =>
      ((same _ _ _ _ _ _ (hs n.lt_succ_self) (hs' (n + 1)) hy (hs zero_lt_one) (hs' 1) hy).2).2 h
    exact (RelEmbedding.natGT (fun n => p (s n) y₀) d).not_wellFounded wellFounded_lt

/-- `collapse` for a function that grows strictly with its small argument. -/
theorem collapse_fun [WellFoundedLT M] {E : Set M} {p : M → M → M} {R : M → M → Prop} (h : ResP (Gr E p) R)
    (up : ∀ x y, x < y → y ∈ E → y ≤ p x y) (mono : ∀ x x' y, x < x' → x' < y → y ∈ E → p x y < p x' y)
    (big : ∀ m : M, ∃ μ > m, μ ∈ E ∧ ∀ β, μ ≤ β → R μ β) {α : M} (hα : ∀ β, α ≤ β → R α β) :
    ∃ ϑ : Tm M → M, (∀ b, Good α false b → ϑ b < α ∧ Good (ϑ b) false b) ∧
      ∀ a b, Good α false a → Good α false b → Lt a b → Good (ϑ b) false a → ϑ a < ϑ b :=
  collapse (P := Gr E p) (fun x y z hz => hz.2.2 ▸ up x y hz.1 hz.2.1) h
    (fun x x' y z z' l h1 h2 => by rw [h1.2.2, h2.2.2]; exact mono x x' y l h2.1 h2.2.1)
    (fun x x' y z h1 h2 => ⟨_, h2, h1.2.1, rfl⟩)
    (fun m => by
      obtain ⟨μ, h1, h2, h3⟩ := big m
      exact ⟨μ, h1, ⟨m, _, h1, h2, rfl⟩, h3⟩) hα

/-- The control: `p x y = y` crosses every cut, and shows nothing but the order. -/
theorem forget {R : M → M → Prop} : ResP (Gr Set.univ fun _ y => y) R ↔ Res (fun _ => ()) R := by
  have key : ∀ (A : Type) (z w : A → M), Cp (Gr Set.univ fun _ y => y) R z w ↔ Sim (fun _ => ()) R z w := by
    intro A z w
    constructor
    · exact fun k => ⟨k.1, fun _ => rfl, k.2.2⟩
    · refine fun k => ⟨k.1, fun a b d => ?_, k.2.2⟩
      have e : z d = z b ↔ w d = w b := by
        rw [le_antisymm_iff, le_antisymm_iff, ← not_lt, ← not_lt, ← not_lt, ← not_lt, k.1, k.1]
      simp only [Gr, k.1 a b, e, Set.mem_univ, true_and]
  simp only [ResP, Res, key]

/-- Addition, only for `y ∈ E` and `x < y`, has the two properties that `collapse_fun` asks of `p`. -/
theorem add_ok (E : Set Ordinal.{0}) : (∀ x y : Ordinal.{0}, x < y → y ∈ E → y ≤ y + x) ∧
    ∀ x x' y : Ordinal.{0}, x < x' → x' < y → y ∈ E → y + x < y + x' :=
  ⟨fun _ _ _ _ => le_self_add, fun _ _ _ h _ _ => by gcongr⟩

end LogicUnity.CrossRepo.RoadFoothillBase.Jump
#print axioms LogicUnity.CrossRepo.RoadFoothillBase.Jump.mono_or_forget
#print axioms LogicUnity.CrossRepo.RoadFoothillBase.Jump.collapse_fun
#print axioms LogicUnity.CrossRepo.RoadFoothillBase.Jump.forget
#print axioms LogicUnity.CrossRepo.RoadFoothillBase.Jump.add_ok
