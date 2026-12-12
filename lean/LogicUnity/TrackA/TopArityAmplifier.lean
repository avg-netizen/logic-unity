import LogicUnity.TrackA.PairMarginalConflict

/-! Filter calculations for raising the arity of a marginal obstruction.
A hidden index selects a section; all sections have the same image filter
but are distinct modulo the inner filter and do not admit large inverses. -/
namespace LogicUnity.TrackA.TopArityAmplifier

open Filter

variable {X I Z Y A C : Type*}
variable (T : Filter (X × I)) (V : Filter Z)
variable (f : I → Z → Y)

/-- Forgetting the new output only uses the old visible marginal. -/
theorem drop_output
    (p : X → Z → Prop) :
    (∀ᶠ t in T, ∀ᶠ z in V, p t.1 z) ↔
      (∀ᶠ x in T.map Prod.fst, ∀ᶠ z in V, p x z) := Iff.rfl

/-- Forgetting the new input removes every dependence on the hidden index. -/
theorem drop_input
    (D : Filter Y) (image : ∀ i, V.map (f i) = D) (p : X → Y → Prop) :
    (∀ᶠ t in T, ∀ᶠ z in V, p t.1 (f t.2 z)) ↔
      (∀ᶠ x in T.map Prod.fst, ∀ᶠ y in D, p x y) := by
  change (∀ᶠ t in T, ∀ᶠ y in V.map (f t.2), p t.1 y) ↔
    (∀ᶠ t in T, ∀ᶠ y in D, p t.1 y)
  simp only [image]

/-- Forgetting one old coordinate uses only the corresponding old marginal. -/
theorem drop_old (cut : X → C) (p : C → Z → Y → Prop) :
    (∀ᶠ t in T, ∀ᶠ z in V, p (cut t.1) z (f t.2 z)) ↔
      (∀ᶠ t in T.map (fun t => (cut t.1,t.2)), ∀ᶠ z in V, p t.1 z (f t.2 z)) :=
  Iff.rfl

/-- If the source index cannot be recovered from its old inputs, no
amplified output can be recovered from the new visible inputs. -/
theorem output_not_function [V.NeBot] [Nonempty I]
    (distinct : ∀ i j, i ≠ j → ∀ᶠ z in V, f i z ≠ f j z)
    (old : ∀ q : X → I, ¬ (∀ᶠ t in T, t.2 = q t.1))
    (g : X → Z → Y) :
    ¬ (∀ᶠ t in T, ∀ᶠ z in V, f t.2 z = g t.1 z) := by
  classical
  let fits (x : X) (i : I) := ∀ᶠ z in V, f i z = g x z
  let q (x : X) : I := if h : ∃ i, fits x i then Classical.choose h else Classical.arbitrary I
  have unique {x : X} {i j : I} (hi : fits x i) (hj : fits x j) : i = j := by
    by_contra h
    obtain ⟨z,ez,fz,nz⟩ := (hi.and (hj.and (distinct i j h))).exists
    exact nz (ez.trans fz.symm)
  intro h
  apply old q
  apply h.mono
  intro t ht
  have e : ∃ j, fits t.1 j := ⟨t.2,ht⟩
  have hq : fits t.1 (q t.1) := by
    rw [show q t.1 = Classical.choose e from dif_pos e]
    exact Classical.choose_spec e
  exact unique ht hq

/-- No visible input can invert the selected section almost everywhere. -/
theorem input_not_function [T.NeBot]
    (not_invert : ∀ i (q : Y → Z), ¬ (∀ᶠ z in V, q (f i z) = z))
    (g : X → Y → Z) :
    ¬ (∀ᶠ t in T, ∀ᶠ z in V, g t.1 (f t.2 z) = z) := by
  intro h
  obtain ⟨t,ht⟩ := h.exists
  exact not_invert t.2 (g t.1) ht

/-- A new dependency of an old coordinate would select a unique old
value already from its previous set of allowed arguments. -/
theorem old_not_function [V.NeBot] [Nonempty A]
    (cut : X → C) (coord : X → A)
    (old : ∀ q : C → I → A, ¬ (∀ᶠ t in T, coord t.1 = q (cut t.1) t.2))
    (g : C → Z → Y → A) :
    ¬ (∀ᶠ t in T, ∀ᶠ z in V, g (cut t.1) z (f t.2 z) = coord t.1) := by
  classical
  let fits (c : C) (i : I) (a : A) := ∀ᶠ z in V, g c z (f i z) = a
  let q (c : C) (i : I) : A :=
    if h : ∃ a, fits c i a then Classical.choose h else Classical.arbitrary A
  have unique {c : C} {i : I} {a b : A} (ha : fits c i a) (hb : fits c i b) : a = b := by
    obtain ⟨z,ez,fz⟩ := (ha.and hb).exists
    exact ez.symm.trans fz
  intro h
  apply old q
  apply h.mono
  intro t ht
  have e : ∃ a, fits (cut t.1) t.2 a := ⟨coord t.1,ht⟩
  have hq : fits (cut t.1) t.2 (q (cut t.1) t.2) := by
    rw [show q (cut t.1) t.2 = Classical.choose e from dif_pos e]
    exact Classical.choose_spec e
  exact unique ht hq

end LogicUnity.TrackA.TopArityAmplifier
