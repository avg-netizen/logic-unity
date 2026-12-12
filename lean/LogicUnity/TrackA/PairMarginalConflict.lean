import Mathlib.Order.Filter.Basic

/-!
# A common image and distinct sections give a pair-cylinder conflict

An inner sample under a different good row passes the same row-output
marginal and the column-output marginal, but fails the original graph.
The measurable construction supplies the hypotheses of this lemma.
-/
namespace LogicUnity.TrackA.PairMarginalConflict

open Filter

variable {I Z Y : Type*} (U : Filter I) (V : Filter Z) (D : Filter Y)
variable [V.NeBot]

theorem pair_tests_do_not_force_graph
    (f : I → Z → Y) (image : ∀ i, V.map (f i) = D)
    (distinct : ∀ i j, i ≠ j → ∀ᶠ z in V, f i z ≠ f j z)
    (two : ∀ p : I → Prop, (∀ᶠ i in U, p i) → ∃ i j, p i ∧ p j ∧ i ≠ j)
    (iz : I → Z → Prop) (iy : I → Y → Prop) (zy : Z → Y → Prop)
    (hiz : ∀ᶠ i in U, ∀ᶠ z in V, iz i z)
    (hiy : ∀ᶠ i in U, ∀ᶠ y in D, iy i y)
    (hzy : ∀ᶠ i in U, ∀ᶠ z in V, zy z (f i z)) :
    ∃ i z y, iz i z ∧ iy i y ∧ zy z y ∧ y ≠ f i z := by
  have good : ∀ᶠ i in U, (∀ᶠ z in V, iz i z) ∧
      (∀ᶠ y in D, iy i y) ∧ (∀ᶠ z in V, zy z (f i z)) :=
    hiz.and (hiy.and hzy)
  obtain ⟨i,j,hi,hj,hij⟩ := two _ good
  have row : ∀ᶠ z in V, iy i (f j z) := by
    change ∀ᶠ y in V.map (f j), iy i y
    rw [image j]
    exact hi.2.1
  obtain ⟨z,hz,hy,hc,hd⟩ := (hi.1.and (row.and (hj.2.2.and (distinct i j hij)))).exists
  exact ⟨i,z,f j z,hz,hy,hc,Ne.symm hd⟩


variable [U.NeBot]

/-- A hidden, independently selected section prevents recovery of the output
from the visible index and the inner input. -/
theorem right_not_function
    (f : I → Z → Y)
    (distinct : ∀ i j, i ≠ j → ∀ᶠ z in V, f i z ≠ f j z)
    (two : ∀ p : I → Prop, (∀ᶠ i in U, p i) → ∃ i j, p i ∧ p j ∧ i ≠ j)
    (g : I → Z → Y) :
    ¬ (∀ᶠ i in U, ∀ᶠ j in U, ∀ᶠ z in V, f j z = g i z) := by
  intro h
  obtain ⟨i,hi⟩ := h.exists
  obtain ⟨j,k,hj,hk,ne⟩ := two _ hi
  obtain ⟨z,ez,fz,nz⟩ := (hj.and (hk.and (distinct j k ne))).exists
  exact nz (ez.trans fz.symm)

omit [V.NeBot] in
/-- If no section can be inverted on a large set, the middle coordinate
cannot be recovered from the visible index and output. -/
theorem middle_not_function
    (f : I → Z → Y)
    (not_invert : ∀ j (q : Y → Z), ¬ (∀ᶠ z in V, q (f j z) = z))
    (g : I → Y → Z) :
    ¬ (∀ᶠ i in U, ∀ᶠ j in U, ∀ᶠ z in V, g i (f j z) = z) := by
  intro h
  obtain ⟨i,hi⟩ := h.exists
  obtain ⟨j,hj⟩ := hi.exists
  exact not_invert j (g i) hj

/-- The visible index cannot be recovered from the last two coordinates,
whose distribution does not use that index. -/
theorem left_not_function
    (f : I → Z → Y)
    (two : ∀ p : I → Prop, (∀ᶠ i in U, p i) → ∃ i j, p i ∧ p j ∧ i ≠ j)
    (g : Z → Y → I) :
    ¬ (∀ᶠ i in U, ∀ᶠ j in U, ∀ᶠ z in V, g z (f j z) = i) := by
  intro h
  obtain ⟨i,k,hi,hk,ne⟩ := two _ h
  obtain ⟨j,hj,hj'⟩ := (hi.and hk).exists
  obtain ⟨z,ez,fz⟩ := (hj.and hj').exists
  exact ne (ez.symm.trans fz)

omit [V.NeBot] in
/-- The visible-selector and hidden-selector constructions have the same
three two-coordinate tests. No ultrafilter extension is used here. -/
theorem same_pair_tests
    (f : I → Z → Y) (image : ∀ i, V.map (f i) = D)
    (iz : I → Z → Prop) (iy : I → Y → Prop) (zy : Z → Y → Prop) :
    ((∀ᶠ i in U, ∀ᶠ z in V, iz i z) ↔
      ∀ᶠ i in U, ∀ᶠ _ in U, ∀ᶠ z in V, iz i z) ∧
    ((∀ᶠ i in U, ∀ᶠ z in V, iy i (f i z)) ↔
      ∀ᶠ i in U, ∀ᶠ j in U, ∀ᶠ z in V, iy i (f j z)) ∧
    ((∀ᶠ i in U, ∀ᶠ z in V, zy z (f i z)) ↔
      ∀ᶠ _ in U, ∀ᶠ j in U, ∀ᶠ z in V, zy z (f j z)) := by
  have row (i j : I) : (∀ᶠ z in V, iy i (f j z)) ↔ ∀ᶠ y in D, iy i y := by
    change (∀ᶠ y in V.map (f j), iy i y) ↔ _
    rw [image j]
  simp only [row,Filter.eventually_const, and_self_iff]

end LogicUnity.TrackA.PairMarginalConflict
