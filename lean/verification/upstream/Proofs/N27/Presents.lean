import OriginalProblems.Patterns

/-!
# N27: the prefix relations of `OriginalProblems.Patterns.presents` exist and are unique

`presents allowed additive R` defines `R k a b` by Σₖ-elementarity of the structure below `a`
in the structure below `b`. Every atom of the defining formulas is evaluated at ordinals
`< b` (quantified values are `< a` or `< b`, parameters are `< a`), so the definition is a
well-founded recursion on `b`. Consequently, for every `allowed` and `additive`:

* `presents_unique`: two presenting row systems agree on row `0` and on every allowed row;
* `presents_canon`: the recursion has a solution `canon allowed additive`.
-/

namespace Proofs.N27
open OriginalProblems.Patterns

/-- `R` and `R'` agree on every allowed row, at pairs below `b`. -/
def AgreeBelow (allowed : ℕ → Prop) (R R' : Rows) (b : Ord) : Prop :=
  ∀ k, allowed k → ∀ x y, x < b → y < b → (R k x y ↔ R' k x y)

theorem eval_congr {allowed : ℕ → Prop} {additive : Bool} {R R' : Rows} {b : Ord}
    (h : AgreeBelow allowed R R' b) :
    ∀ (p : Matrix) (m : ℕ) (v : ℕ → Ord), p.inScope m → (∀ i < m, v i < b) →
      (p.eval R allowed additive v ↔ p.eval R' allowed additive v)
  | .eqn _ _, _, _, _, _ => Iff.rfl
  | .le _ _, _, _, _, _ => Iff.rfl
  | .row k i j, m, v, hs, hv => by
      simp only [Matrix.inScope] at hs
      simp only [Matrix.eval]
      constructor
      · rintro ⟨ha, hr⟩; exact ⟨ha, (h k ha _ _ (hv i hs.1) (hv j hs.2)).1 hr⟩
      · rintro ⟨ha, hr⟩; exact ⟨ha, (h k ha _ _ (hv i hs.1) (hv j hs.2)).2 hr⟩
  | .add _ _ _, _, _, _, _ => Iff.rfl
  | .neg p, m, v, hs, hv => by
      simp only [Matrix.inScope] at hs
      simp only [Matrix.eval]
      exact not_congr (eval_congr h p m v hs hv)
  | .conj p q, m, v, hs, hv => by
      simp only [Matrix.inScope] at hs
      simp only [Matrix.eval]
      exact and_congr (eval_congr h p m v hs.1 hv) (eval_congr h q m v hs.2 hv)

theorem sigma_congr {allowed : ℕ → Prop} {additive : Bool} {R R' : Rows} {b : Ord}
    (h : AgreeBelow allowed R R' b) (p : Matrix) :
    ∀ (blocks : List ℕ) (bound : Ord) (n : ℕ) (v : ℕ → Ord), bound ≤ b →
      p.inScope (blocks.sum + n) → (∀ i < n, v i < b) →
      (sigma R allowed additive bound p blocks v ↔ sigma R' allowed additive bound p blocks v)
  | [], bound, n, v, _, hs, hv => by
      simp only [sigma]
      exact eval_congr h p n v (by simpa using hs) hv
  | k :: ks, bound, n, v, hb, hs, hv => by
      simp only [sigma]
      refine exists_congr fun a => and_congr_right fun ha => not_congr ?_
      have hsum : ks.sum + (k + n) = (k :: ks).sum + n := by
        simp only [List.sum_cons]; omega
      refine sigma_congr h p ks bound (k + n) _ hb (hsum ▸ hs) ?_
      intro i hi
      by_cases hik : i < k
      · simp only [hik, dite_true]
        exact lt_of_lt_of_le (ha _) hb
      · simp only [hik, dite_false]
        exact hv _ (by omega)

/-- Uniqueness: two presenting row systems agree on row 0 and on every allowed row. -/
theorem presents_unique {allowed : ℕ → Prop} {additive : Bool} {R R' : Rows}
    (hR : presents allowed additive R) (hR' : presents allowed additive R') :
    ∀ b : Ord, ∀ k, (k = 0 ∨ allowed k) → ∀ a, (R k a b ↔ R' k a b) := by
  intro b
  refine WellFoundedLT.induction (motive := fun b => ∀ k, (k = 0 ∨ allowed k) → ∀ a, (R k a b ↔ R' k a b)) b ?_
  intro b ih
  · intro k hk a
    have hA : AgreeBelow allowed R R' b := fun k' hk' x y _ hy => ih y hy k' (Or.inr hk') x
    rcases Nat.eq_zero_or_pos k with rfl | hpos
    · rw [hR.1, hR'.1]
    · have hal : allowed k := hk.resolve_left (Nat.pos_iff_ne_zero.mp hpos)
      rw [hR.2 k hpos hal, hR'.2 k hpos hal]
      refine and_congr_right fun hab => ?_
      refine forall_congr' fun blocks => forall_congr' fun _ => forall_congr' fun n =>
        forall_congr' fun p => forall_congr' fun hs => forall_congr' fun v =>
          forall_congr' fun hv => ?_
      exact iff_congr
        (sigma_congr hA p blocks a n v hab hs fun i hi => lt_of_lt_of_le (hv i hi) hab)
        (sigma_congr hA p blocks b n v le_rfl hs fun i hi => lt_of_lt_of_le (hv i hi) hab)

theorem presents_unique_fun {allowed : ℕ → Prop} {additive : Bool} {R R' : Rows}
    (hR : presents allowed additive R) (hR' : presents allowed additive R') :
    ∀ k, (k = 0 ∨ allowed k) → R k = R' k := fun k hk =>
  funext fun a => funext fun b => propext (presents_unique hR hR' b k hk a)

/-- The rows below `b`, read off a recursion hypothesis. -/
def below {b : Ord} (G : ∀ y : Ord, y < b → ℕ → Ord → Prop) : Rows :=
  fun k x y => ∃ h : y < b, G y h k x

/-- One recursion step: the rows `(· , b)` from the rows below `b`. -/
def step (allowed : ℕ → Prop) (additive : Bool) (b : Ord)
    (G : ∀ y : Ord, y < b → ℕ → Ord → Prop) : ℕ → Ord → Prop :=
  fun k a => if k = 0 then a ≤ b else a ≤ b ∧ ∀ (blocks : List ℕ), blocks.length ≤ k →
      ∀ (n : ℕ) (p : Matrix), p.inScope (blocks.sum + n) → ∀ v : ℕ → Ord,
      (∀ i < n, v i < a) →
      (sigma (below G) allowed additive a p blocks v ↔ sigma (below G) allowed additive b p blocks v)

noncomputable def canonG (allowed : ℕ → Prop) (additive : Bool) : Ord → ℕ → Ord → Prop :=
  (wellFounded_lt (α := Ord)).fix (step allowed additive)

/-- The canonical presenting rows. -/
noncomputable def canon (allowed : ℕ → Prop) (additive : Bool) : Rows :=
  fun k a b => canonG allowed additive b k a

theorem canon_eq (allowed : ℕ → Prop) (additive : Bool) (k : ℕ) (a b : Ord) :
    canon allowed additive k a b ↔
      step allowed additive b (fun y _ => canonG allowed additive y) k a := by
  unfold canon canonG
  rw [WellFounded.fix_eq]

theorem presents_canon (allowed : ℕ → Prop) (additive : Bool) :
    presents allowed additive (canon allowed additive) := by
  refine ⟨fun a b => ?_, fun k hk _ a b => ?_⟩
  · rw [canon_eq]; simp [step]
  · rw [canon_eq]
    simp only [step, if_neg (Nat.pos_iff_ne_zero.mp hk)]
    have hA : AgreeBelow allowed (below (b := b) fun y _ => canonG allowed additive y)
        (canon allowed additive) b := by
      intro k' _ x y _ hy
      exact ⟨fun ⟨_, h⟩ => h, fun h => ⟨hy, h⟩⟩
    refine and_congr_right fun hab => ?_
    refine forall_congr' fun blocks => forall_congr' fun _ => forall_congr' fun n =>
      forall_congr' fun p => forall_congr' fun hs => forall_congr' fun v =>
        forall_congr' fun hv => ?_
    exact iff_congr
      (sigma_congr hA p blocks a n v hab hs fun i hi => lt_of_lt_of_le (hv i hi) hab)
      (sigma_congr hA p blocks b n v le_rfl hs fun i hi => lt_of_lt_of_le (hv i hi) hab)

theorem exists_presents (allowed : ℕ → Prop) (additive : Bool) :
    ∃ R, presents allowed additive R := ⟨_, presents_canon allowed additive⟩

end Proofs.N27
