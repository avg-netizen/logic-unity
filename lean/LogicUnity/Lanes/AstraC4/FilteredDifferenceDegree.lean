import LogicUnity.Lanes.AstraC4.DifferenceSpace

/-!
# Difference words along a submodule filtration

If every word with at least `k` differences sends the seed into a submodule
and every word with at least `l` differences annihilates that submodule, then
every word with at least `k + l` differences annihilates the seed.
-/

namespace LogicUnity.Lanes.AstraC4.DifferenceSpace

variable {K V W : Type*} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup W] [Module K W]

/-- A map intertwining the letters intertwines every difference word. -/
theorem word_intertwines (F E : Module.End K V) (F' E' : Module.End K W)
    (J : V →ₗ[K] W)
    (hF : ∀ x, J (F x) = F' (J x)) (hE : ∀ x, J (E x) = E' (J x))
    (w : List Bool) (x : V) : J (word F E w x) = word F' E' w (J x) := by
  induction w with
  | nil => simp
  | cons b w ih =>
    cases b <;> simp [word_cons, Module.End.mul_apply, hF, hE, ih]

/-- An intermediate submodule splits a difference-count threshold additively. -/
theorem wordSpace_le_of_filtration (F E : Module.End K V) (r : V)
    {S P : Submodule K V} {k l : ℕ}
    (enters : wordSpace F E r k ≤ S)
    (stays : ∀ x ∈ S, wordSpace F E x l ≤ P) :
    wordSpace F E r (k + l) ≤ P := by
  induction l generalizing P with
  | zero =>
    intro x hx
    exact stays x (enters hx) (by simpa using word_mem F E x 0 [] (by simp))
  | succ l ih =>
    rw [Nat.add_succ, wordSpace_succ]
    apply Submodule.span_le.mpr
    rintro _ ⟨a, x, hx, rfl⟩
    have h : wordSpace F E r (k + l) ≤ P.comap ((F ^ a) * E) :=
      ih (fun y hy z hz => by
        apply stays y hy
        rw [wordSpace_succ]
        exact next_mem F E _ a z hz)
    exact h hx

/-- Add the threshold for entry into a submodule to the threshold for annihilation there. -/
theorem word_mem_then_zero (F E : Module.End K V) (r : V) (S : Submodule K V)
    (k l : ℕ)
    (enters : ∀ w : List Bool, k ≤ w.count true → word F E w r ∈ S)
    (kills : ∀ (x : V), x ∈ S → ∀ w : List Bool, l ≤ w.count true → word F E w x = 0)
    (w : List Bool) (hw : k + l ≤ w.count true) : word F E w r = 0 := by
  have hS : wordSpace F E r k ≤ S := by
    apply Submodule.span_le.mpr
    rintro _ ⟨u, hu, rfl⟩
    exact enters u hu
  have hbot (x : V) (hx : x ∈ S) : wordSpace F E x l ≤ ⊥ := by
    apply Submodule.span_le.mpr
    rintro _ ⟨u, hu, rfl⟩
    simpa using kills x hx u hu
  have hz : word F E w r ∈ (⊥ : Submodule K V) :=
    wordSpace_le_of_filtration F E r hS hbot (word_mem F E r (k + l) w hw)
  simpa using hz

/-- If the restricted and quotient words vanish above depths `a` and `b`,
then ambient words vanish above depth `a + b + 1`. -/
theorem word_eq_zero_of_invariant_submodule (F E : Module.End K V) (S : Submodule K V)
    (hF : ∀ x ∈ S, F x ∈ S) (hE : ∀ x ∈ S, E x ∈ S)
    (r : V) (a b : ℕ)
    (lower : ∀ (x : S) (w : List Bool), a < w.count true →
      word (F.restrict hF) (E.restrict hE) w x = 0)
    (upper : ∀ w : List Bool, b < w.count true →
      word (S.mapQ S F hF) (S.mapQ S E hE) w (S.mkQ r) = 0)
    (w : List Bool) (hw : a + b + 1 < w.count true) : word F E w r = 0 := by
  apply word_mem_then_zero F E r S (b + 1) (a + 1) _ _ w (by omega)
  · intro u hu
    have h := word_intertwines F E (S.mapQ S F hF) (S.mapQ S E hE) S.mkQ
      (fun _ => rfl) (fun _ => rfl) u r
    rw [upper u (by omega)] at h
    simpa only [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] using h
  · intro x hx u hu
    have h := word_intertwines (F.restrict hF) (E.restrict hE) F E S.subtype
      (fun _ => rfl) (fun _ => rfl) u ⟨x, hx⟩
    rw [lower _ u (by omega), map_zero] at h
    exact h.symm

end LogicUnity.Lanes.AstraC4.DifferenceSpace
