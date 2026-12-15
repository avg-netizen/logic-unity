import LogicUnity.CrossRepo.RnFirstPairWitnessBlocks

/-!
# The actual pure-R₂ first pair: `ε₀·ω <₂ ε₀·(ω+1)`

Under `presents (· ≤ 2) false rows` alone,

  `rows 2 (ε₀·ω) (ε₀·ω + ε₀)`.

Below `ε₀·(ω+1)` row two is diagonal (sharp target bound), so the defining
Σ₂-equivalence reduces to the pure-R₁ language. There, Σ₀ and Σ₁ follow from
`ε₀·ω ≤₁ ε₀·ω+ε₀`, and Σ₂ is a two-sided back-and-forth: the top block
`[ε₀·ω, ε₀·ω+ε₀)` is exchanged with a finite block `[ε₀·M, ε₀·(M+1))` above
all relevant lower points, and conversely arbitrary universal witnesses in
`[ε₀·N, ε₀·ω)` are folded into the top block by ε₀-universality.
Crossing edges are controlled by the epsilon-block periodicity laws.

Corollaries: a proper pair exists, the canonical first coordinates are
exactly `ε₀·ω` and `ε₀·(ω+1)`, and every finite ordinary Candidate A
wrapper is calibrated, with no remaining numerical premise.
-/

namespace LogicUnity.CrossRepo.RnFirstPairWitness

open Classical Ordinal OriginalProblems.Patterns R1Calculator
open LogicUnity.CrossRepo.RnFirstPairMinima
open scoped Ordinal

/-- The canonical pure-R₁ presentation. -/
noncomputable abbrev S1 : Rows := Proofs.N27.canon (· ≤ 1) false

theorem S1_presents : presents (· ≤ 1) false S1 := Proofs.N27.presents_canon _ _

theorem S1_one (x y : Ord) : S1 1 x y ↔ PureR1.R1 x y :=
  RnSemanticPresentation.canonical_first_iff x y

/-- Matrices of the pure-R₁ language are transported by any assignment
change preserving order and the first row on the scoped variables. -/
theorem eval_transfer : ∀ (p : OriginalProblems.Patterns.Matrix) (m : ℕ) (v w : ℕ → Ord),
    p.inScope m →
    (∀ i < m, ∀ j < m, (v i ≤ v j ↔ w i ≤ w j) ∧
      (PureR1.R1 (v i) (v j) ↔ PureR1.R1 (w i) (w j))) →
    (p.eval S1 (· ≤ 1) false v ↔ p.eval S1 (· ≤ 1) false w)
  | .eqn i j, _, v, w, hs, h => by
      simp only [OriginalProblems.Patterns.Matrix.eval]
      rw [le_antisymm_iff, le_antisymm_iff, (h i hs.1 j hs.2).1, (h j hs.2 i hs.1).1]
  | .le i j, _, _, _, hs, h => (h i hs.1 j hs.2).1
  | .row k i j, _, v, w, hs, h => by
      simp only [OriginalProblems.Patterns.Matrix.eval]
      rcases Nat.lt_trichotomy k 1 with hk | rfl | hk
      · have hk0 : k = 0 := by omega
        subst hk0
        rw [S1_presents.1, S1_presents.1]
        exact and_congr_right fun _ => (h i hs.1 j hs.2).1
      · rw [S1_one, S1_one]
        exact and_congr_right fun _ => (h i hs.1 j hs.2).2
      · exact iff_of_false (fun h' => by have := h'.1; omega)
          (fun h' => by have := h'.1; omega)
  | .add _ _ _, _, _, _, _, _ => by
      simp only [OriginalProblems.Patterns.Matrix.eval]
      exact iff_of_false (fun h' => Bool.false_ne_true h'.1)
        (fun h' => Bool.false_ne_true h'.1)
  | .neg p, m, v, w, hs, h => not_congr (eval_transfer p m v w hs h)
  | .conj p q, m, v, w, hs, h =>
      and_congr (eval_transfer p m v w hs.1 h) (eval_transfer q m v w hs.2 h)

/-- The de Bruijn environment extension used by `sigma`. -/
def push (k : ℕ) (x : Fin k → Ord) (v : ℕ → Ord) : ℕ → Ord :=
  fun i => if h : i < k then x ⟨i, h⟩ else v (i - k)

theorem sigma_two (R : Rows) (A : ℕ → Prop) (ad : Bool) (bound : Ord)
    (p : OriginalProblems.Patterns.Matrix) (k1 k2 : ℕ) (v : ℕ → Ord) :
    sigma R A ad bound p [k1, k2] v ↔
      ∃ x : Fin k1 → Ord, (∀ t, x t < bound) ∧
        ∀ y : Fin k2 → Ord, (∀ t, y t < bound) → p.eval R A ad (push k2 y (push k1 x v)) := by
  simp only [sigma]
  constructor
  · rintro ⟨x, hx, h⟩
    exact ⟨x, hx, fun y hy => by_contra fun hn => h ⟨y, hy, hn⟩⟩
  · rintro ⟨x, hx, h⟩
    exact ⟨x, hx, fun ⟨y, hy, hn⟩ => hn (h y hy)⟩

theorem push_y {k2 : ℕ} (y : Fin k2 → Ord) (w : ℕ → Ord) (t : Fin k2) :
    push k2 y w t.val = y t := by
  simp [push]

theorem push_x {k1 k2 : ℕ} (y : Fin k2 → Ord) (x : Fin k1 → Ord) (v : ℕ → Ord) (t : Fin k1) :
    push k2 y (push k1 x v) (k2 + t.val) = x t := by
  simp [push]

theorem push_v {k1 k2 : ℕ} (y : Fin k2 → Ord) (x : Fin k1 → Ord) (v : ℕ → Ord) (t : ℕ) :
    push k2 y (push k1 x v) (k2 + (k1 + t)) = v t := by
  simp [push]

theorem push_inner_x {k1 : ℕ} (x : Fin k1 → Ord) (v : ℕ → Ord) (t : Fin k1) :
    push k1 x v t.val = x t := by
  simp [push]

theorem push_inner_v {k1 : ℕ} (x : Fin k1 → Ord) (v : ℕ → Ord) (t : ℕ) :
    push k1 x v (k1 + t) = v t := by
  simp [push]

/-- Mapping the newest block while the map fixes older parameters. -/
theorem push_map (Φ : Ord → Ord) {k1 k2 n : ℕ} (x x' : Fin k1 → Ord)
    (y : Fin k2 → Ord) (v : ℕ → Ord)
    (hx : ∀ t, Φ (x t) = x' t) (hv : ∀ t < n, Φ (v t) = v t) :
    ∀ i < k2 + (k1 + n),
      push k2 (fun t => Φ (y t)) (push k1 x' v) i = Φ (push k2 y (push k1 x v) i) := by
  intro i hi
  unfold push
  by_cases h2 : i < k2
  · simp only [h2, dite_true]
  · by_cases h1 : i - k2 < k1
    · simp only [h2, h1, dite_false, dite_true, hx]
    · simp only [h2, h1, dite_false]
      rw [hv _ (by omega)]

/-- Identity below a cut; a shifted offset map from one tail root to another. -/
noncomputable def tailMap (c L1 L2 : Ord) (ρ : Ord → Ord) (z : Ord) : Ord :=
  if z < c then z else L2 + ρ (z - L1)

/-- **Block exchange.** Values split into a common low part below `c` and a
tail above the reaching root `L1`. Moving the tail to the reaching root `L2`
through an offset map `ρ` preserves order and the first row, given equal
crossing behaviour and a pattern-preserving `ρ` fixing the zero offset. -/
theorem block_transfer {c L1 L2 : Ord} (ρ : Ord → Ord) (E : ℕ → Ord) (m : ℕ)
    (hcL1 : c ≤ L1) (hcL2 : c ≤ L2)
    (hsplit : ∀ i < m, E i < c ∨ L1 ≤ E i)
    (hroot1 : ∀ i < m, L1 ≤ E i → PureR1.R1 L1 (E i))
    (hroot2 : ∀ i < m, L1 ≤ E i → PureR1.R1 L2 (L2 + ρ (E i - L1)))
    (hcross : ∀ i < m, ∀ j < m, E i < c → L1 ≤ E j →
      (PureR1.R1 (E i) (E j) ↔ PureR1.R1 (E i) (L2 + ρ (E j - L1))))
    (hρle : ∀ i < m, ∀ j < m, L1 ≤ E i → L1 ≤ E j →
      (E i - L1 ≤ E j - L1 ↔ ρ (E i - L1) ≤ ρ (E j - L1)))
    (hρR : ∀ i < m, ∀ j < m, L1 ≤ E i → L1 ≤ E j →
      (PureR1.R1 (E i - L1) (E j - L1) ↔ PureR1.R1 (ρ (E i - L1)) (ρ (E j - L1))))
    (hρ0 : ∀ i < m, L1 ≤ E i → (ρ (E i - L1) = 0 ↔ E i - L1 = 0)) :
    ∀ i < m, ∀ j < m,
      (E i ≤ E j ↔ tailMap c L1 L2 ρ (E i) ≤ tailMap c L1 L2 ρ (E j)) ∧
      (PureR1.R1 (E i) (E j) ↔
        PureR1.R1 (tailMap c L1 L2 ρ (E i)) (tailMap c L1 L2 ρ (E j))) := by
  intro i hi j hj
  have low {l : ℕ} (h : E l < c) : tailMap c L1 L2 ρ (E l) = E l := if_pos h
  have high {l : ℕ} (h : L1 ≤ E l) : tailMap c L1 L2 ρ (E l) = L2 + ρ (E l - L1) :=
    if_neg (not_lt.mpr (hcL1.trans h))
  rcases hsplit i hi with hil | hih <;> rcases hsplit j hj with hjl | hjh
  · rw [low hil, low hjl]
    exact ⟨Iff.rfl, Iff.rfl⟩
  · rw [low hil, high hjh]
    exact ⟨iff_of_true (hil.le.trans (hcL1.trans hjh)) (hil.le.trans (hcL2.trans le_self_add)),
      hcross i hi j hj hil hjh⟩
  · rw [high hih, low hjl]
    have h1 : ¬ E i ≤ E j := not_le.mpr (hjl.trans_le (hcL1.trans hih))
    have h2 : ¬ L2 + ρ (E i - L1) ≤ E j := not_le.mpr (hjl.trans_le (hcL2.trans le_self_add))
    exact ⟨iff_of_false h1 h2, iff_of_false (fun h => h1 (PureR1.R1_le h))
      (fun h => h2 (PureR1.R1_le h))⟩
  · rw [high hih, high hjh]
    have si : L1 + (E i - L1) = E i := Ordinal.add_sub_cancel_of_le hih
    have sj : L1 + (E j - L1) = E j := Ordinal.add_sub_cancel_of_le hjh
    refine ⟨?_, ?_⟩
    · conv_lhs => rw [← si, ← sj]
      rw [add_le_add_iff_left, add_le_add_iff_left]
      exact hρle i hi j hj hih hjh
    · by_cases hα : E i - L1 = 0
      · have hρα : ρ (E i - L1) = 0 := (hρ0 i hi hih).2 hα
        have hEi : E i = L1 := by rw [← si, hα, add_zero]
        rw [hρα, add_zero, hEi]
        exact iff_of_true (hroot1 j hj hjh) (hroot2 j hj hjh)
      · have hρα : ρ (E i - L1) ≠ 0 := fun h => hα ((hρ0 i hi hih).1 h)
        have hroot : PureR1.R1 L1 (L1 + (E j - L1)) := by rw [sj]; exact hroot1 j hj hjh
        have loc1 := pure_locality hroot (E j - L1) le_rfl (E i - L1) (pos_of_ne_zero hα)
        have loc2 := pure_locality (hroot2 j hj hjh) (ρ (E j - L1)) le_rfl
          (ρ (E i - L1)) (pos_of_ne_zero hρα)
        rw [si, sj] at loc1
        exact loc1.trans ((hρR i hi j hj hih hjh).trans loc2.symm)

/-- Forward Σ₂ direction: a universal witness block valid below ε₀·ω stays
valid below ε₀·ω+ε₀. Top-block witnesses are moved to a finite block. -/
theorem pure_sigma2_fwd {k1 k2 n : ℕ} (q : OriginalProblems.Patterns.Matrix)
    (hs : q.inScope (k2 + (k1 + n))) (v : ℕ → Ord)
    (hv : ∀ i < n, v i < ε₀ * ω) (x : Fin k1 → Ord) (hx : ∀ t, x t < ε₀ * ω)
    (hA : ∀ y : Fin k2 → Ord, (∀ t, y t < ε₀ * ω) →
      q.eval S1 (· ≤ 1) false (push k2 y (push k1 x v))) :
    ∀ y : Fin k2 → Ord, (∀ t, y t < ε₀ * ω + ε₀) →
      q.eval S1 (· ≤ 1) false (push k2 y (push k1 x v)) := by
  intro y hy
  set a : Ord := ε₀ * ω with ha
  set m := k2 + (k1 + n) with hm
  set E := push k2 y (push k1 x v) with hE
  let s := ((Finset.range m).filter (fun i => E i < a)).sup E
  have hslt : s < a := by
    apply (Finset.sup_lt_iff (show (⊥ : Ord) < a from eps_mul_omega_pos)).2
    intro i hi
    exact (Finset.mem_filter.mp hi).2
  have hlow : ∀ i < m, E i < a → E i ≤ s := fun i hi h =>
    Finset.le_sup (f := E) (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hi, h⟩)
  obtain ⟨k, hk⟩ := exists_block_above hslt
  set c : Ord := ε₀ * ((k : Ord) + 1) with hc
  have hca : c < a := eps_mul_nat_lt_omega k
  have hsplit : ∀ i < m, E i < c ∨ a ≤ E i := by
    intro i hi
    by_cases h : E i < a
    · exact Or.inl ((hlow i hi h).trans_lt hk)
    · exact Or.inr (not_lt.mp h)
  have hoff : ∀ i < m, a ≤ E i → E i < a + ε₀ → E i - a < ε₀ := by
    intro i _ h1 h2
    apply (add_lt_add_iff_left a).1
    rwa [Ordinal.add_sub_cancel_of_le h1]
  have hyE (t : Fin k2) : E t.val = y t := push_y y _ t
  have htm (t : Fin k2) : t.val < m := by have := t.isLt; omega
  let Φ := tailMap c a c id
  have hy' : ∀ t, Φ (y t) < a := by
    intro t
    rcases hsplit t.val (htm t) with h | h
    · rw [hyE] at h
      change (if y t < c then y t else c + id (y t - a)) < a
      rw [if_pos h]
      exact h.trans hca
    · rw [hyE] at h
      change (if y t < c then y t else c + id (y t - a)) < a
      rw [if_neg (not_lt.mpr (hca.le.trans h))]
      have ho := hoff t.val (htm t) (by rw [hyE]; exact h) (by rw [hyE]; exact hy t)
      rw [hyE] at ho
      exact ((add_lt_add_iff_left c).2 ho).trans (eps_mul_nat_succ_lt_omega k)
  have hfix : ∀ i < m, E i < a → Φ (E i) = E i := fun i hi h =>
    if_pos ((hlow i hi h).trans_lt hk)
  have hxfix : ∀ t, Φ (x t) = x t := by
    intro t
    have hi : k2 + t.val < m := by have := t.isLt; omega
    have h := hfix (k2 + t.val) hi (by rw [hE, push_x]; exact hx t)
    rwa [hE, push_x] at h
  have hvfix : ∀ t < n, Φ (v t) = v t := by
    intro t ht
    have hi : k2 + (k1 + t) < m := by omega
    have h := hfix (k2 + (k1 + t)) hi (by rw [hE, push_v]; exact hv t ht)
    rwa [hE, push_v] at h
  have hmap := push_map Φ x x y v hxfix hvfix
  have hblock := block_transfer (c := c) (L1 := a) (L2 := c) id E m hca.le le_rfl hsplit
    (fun i _ h => reach_omega h)
    (fun i _ _ => reach_mul k _ le_self_add)
    (fun i _ j _ hl hh => (cross_omega (hl.trans hca) hh).trans
      (cross_mul k (E i) hl _ le_self_add).symm)
    (fun _ _ _ _ _ _ => Iff.rfl) (fun _ _ _ _ _ _ => Iff.rfl) (fun _ _ _ => Iff.rfl)
  have htr := eval_transfer q m E (push k2 (fun t => Φ (y t)) (push k1 x v)) hs (by
    intro i hi j hj
    rw [hmap i hi, hmap j hj]
    exact hblock i hi j hj)
  exact htr.2 (hA _ hy')

/-- Backward Σ₂ direction: an existential witness block in the top block is
moved to a finite block; universal witnesses there fold back into the top
block through ε₀-universality. -/
theorem pure_sigma2_bwd {k1 k2 n : ℕ} (q : OriginalProblems.Patterns.Matrix)
    (hs : q.inScope (k2 + (k1 + n))) (v : ℕ → Ord)
    (hv : ∀ i < n, v i < ε₀ * ω) (x : Fin k1 → Ord) (hx : ∀ t, x t < ε₀ * ω + ε₀)
    (hB : ∀ y : Fin k2 → Ord, (∀ t, y t < ε₀ * ω + ε₀) →
      q.eval S1 (· ≤ 1) false (push k2 y (push k1 x v))) :
    ∃ x' : Fin k1 → Ord, (∀ t, x' t < ε₀ * ω) ∧
      ∀ y' : Fin k2 → Ord, (∀ t, y' t < ε₀ * ω) →
        q.eval S1 (· ≤ 1) false (push k2 y' (push k1 x' v)) := by
  set a : Ord := ε₀ * ω with ha
  set W := push k1 x v with hW
  let s := ((Finset.range (k1 + n)).filter (fun i => W i < a)).sup W
  have hslt : s < a := by
    apply (Finset.sup_lt_iff (show (⊥ : Ord) < a from eps_mul_omega_pos)).2
    intro i hi
    exact (Finset.mem_filter.mp hi).2
  have hlow : ∀ i < k1 + n, W i < a → W i ≤ s := fun i hi h =>
    Finset.le_sup (f := W) (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hi, h⟩)
  obtain ⟨k, hk⟩ := exists_block_above hslt
  set c : Ord := ε₀ * ((k : Ord) + 1) with hc
  have hca : c < a := eps_mul_nat_lt_omega k
  have hxlow : ∀ t, x t < a → x t < c := by
    intro t h
    have hi : t.val < k1 + n := by have := t.isLt; omega
    have h' := hlow t.val hi (by rw [hW, push_inner_x]; exact h)
    rw [hW, push_inner_x] at h'
    exact h'.trans_lt hk
  have hvlow : ∀ t < n, v t < c := by
    intro t ht
    have h' := hlow (k1 + t) (by omega) (by rw [hW, push_inner_v]; exact hv t ht)
    rw [hW, push_inner_v] at h'
    exact h'.trans_lt hk
  have hxoff : ∀ t, a ≤ x t → x t - a < ε₀ := by
    intro t h
    apply (add_lt_add_iff_left a).1
    rw [Ordinal.add_sub_cancel_of_le h]
    exact hx t
  let x' : Fin k1 → Ord := fun t => if x t < a then x t else c + (x t - a)
  have hx' : ∀ t, x' t < a := by
    intro t
    by_cases h : x t < a
    · simp only [x', if_pos h]
      exact h
    · simp only [x', if_neg h]
      exact ((add_lt_add_iff_left c).2 (hxoff t (not_lt.mp h))).trans
        (eps_mul_nat_succ_lt_omega k)
  refine ⟨x', hx', ?_⟩
  intro y' hy'
  set m := k2 + (k1 + n) with hm
  set E := push k2 y' (push k1 x' v) with hE
  let O : Finset Ord := insert 0
    (((Finset.range m).filter (fun i => c ≤ E i)).image (fun i => E i - c))
  have hOmem : ∀ i < m, c ≤ E i → E i - c ∈ O := fun i hi h =>
    Finset.mem_insert_of_mem (Finset.mem_image.mpr
      ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hi, h⟩, rfl⟩)
  have h0O : (0 : Ord) ∈ O := Finset.mem_insert_self _ _
  let γ : Ord := max ε₀ (Order.succ (O.sup id))
  have hOγ : ∀ o ∈ O, o < γ := fun o ho =>
    (Order.lt_succ_iff.2 (Finset.le_sup (f := id) ho)).trans_le (le_max_right _ _)
  obtain ⟨ρ, hρlow, hρfix, hρpat⟩ :=
    PureR1.finiteReflection_of_R1 (epsilon_reaches (le_max_left ε₀ (Order.succ (O.sup id)))) O hOγ
  have hρ0 : ρ 0 = 0 := hρfix 0 h0O eps_pos
  let χ := tailMap c c a ρ
  have hyE (t : Fin k2) : E t.val = y' t := push_y y' _ t
  have htm (t : Fin k2) : t.val < m := by have := t.isLt; omega
  have hy : ∀ t, χ (y' t) < ε₀ * ω + ε₀ := by
    intro t
    change (if y' t < c then y' t else a + ρ (y' t - c)) < a + ε₀
    by_cases h : y' t < c
    · rw [if_pos h]
      exact (h.trans hca).trans_le le_self_add
    · rw [if_neg h]
      have hm' := hOmem t.val (htm t) (by rw [hyE]; exact not_lt.mp h)
      rw [hyE] at hm'
      exact (add_lt_add_iff_left a).2 (hρlow _ hm')
  have hxmap : ∀ t, χ (x' t) = x t := by
    intro t
    by_cases h : x t < a
    · have hx't : x' t = x t := if_pos h
      rw [hx't]
      exact if_pos (hxlow t h)
    · have hx't : x' t = c + (x t - a) := if_neg h
      have hi : k2 + t.val < m := by have := t.isLt; omega
      have hEi : E (k2 + t.val) = x' t := by rw [hE, push_x]
      have hcle : c ≤ E (k2 + t.val) := by rw [hEi, hx't]; exact le_self_add
      have hmem := hOmem _ hi hcle
      rw [hEi, hx't, Ordinal.add_sub_cancel] at hmem
      have hfx : ρ (x t - a) = x t - a := hρfix _ hmem (hxoff t (not_lt.mp h))
      change (if x' t < c then x' t else a + ρ (x' t - c)) = x t
      rw [hx't, if_neg (not_lt.mpr le_self_add), Ordinal.add_sub_cancel, hfx,
        Ordinal.add_sub_cancel_of_le (not_lt.mp h)]
  have hvmap : ∀ t < n, χ (v t) = v t := fun t ht => if_pos (hvlow t ht)
  have hmap := push_map χ x' x y' v hxmap hvmap
  have hpat_le : ∀ o ∈ O, ∀ o' ∈ O, (o ≤ o' ↔ ρ o ≤ ρ o') := by
    intro o ho o' ho'
    rw [← not_lt, ← not_lt]
    exact not_congr (hρpat.2.1 o' ho' o ho).symm
  have hblock := block_transfer (c := c) (L1 := c) (L2 := a) ρ E m le_rfl hca.le
    (fun i _ => lt_or_ge (E i) c)
    (fun i _ h => reach_mul k _ h)
    (fun i _ _ => reach_omega le_self_add)
    (fun i _ j _ hl hh => (cross_mul k (E i) hl (E j) hh).trans
      (cross_omega (hl.trans hca) le_self_add).symm)
    (fun i hi j hj hih hjh => hpat_le _ (hOmem i hi hih) _ (hOmem j hj hjh))
    (fun i hi j hj hih hjh => (hρpat.2.2 _ (hOmem i hi hih) _ (hOmem j hj hjh)).symm)
    (fun i hi hih => by
      have h := hρpat.1 _ (hOmem i hi hih) 0 h0O
      rwa [hρ0] at h)
  have htr := eval_transfer q m E (push k2 (fun t => χ (y' t)) (push k1 x v)) hs (by
    intro i hi j hj
    rw [hmap i hi, hmap j hj]
    exact hblock i hi j hj)
  exact htr.2 (hB _ hy)

/-- **Σ₂ elementarity in the pure-R₁ language** of ε₀·ω in ε₀·ω+ε₀. -/
theorem pure_sigma2 (k1 k2 n : ℕ) (q : OriginalProblems.Patterns.Matrix)
    (hs : q.inScope ([k1, k2].sum + n)) (v : ℕ → Ord)
    (hv : ∀ i < n, v i < ε₀ * ω) :
    sigma S1 (· ≤ 1) false (ε₀ * ω) q [k1, k2] v ↔
      sigma S1 (· ≤ 1) false (ε₀ * ω + ε₀) q [k1, k2] v := by
  have hs' : q.inScope (k2 + (k1 + n)) := by
    have e : [k1, k2].sum + n = k2 + (k1 + n) := by simp; omega
    rwa [e] at hs
  rw [sigma_two, sigma_two]
  constructor
  · rintro ⟨x, hx, hA⟩
    exact ⟨x, fun t => (hx t).trans_le le_self_add, pure_sigma2_fwd q hs' v hv x hx hA⟩
  · rintro ⟨x, hx, hB⟩
    exact pure_sigma2_bwd q hs' v hv x hx hB

/-- All prefixes of length at most two. Lengths zero and one come from
`ε₀·ω ≤₁ ε₀·ω+ε₀`. -/
theorem pure_sigma_le2 : ∀ (blocks : List ℕ), blocks.length ≤ 2 →
    ∀ (n : ℕ) (q : OriginalProblems.Patterns.Matrix), q.inScope (blocks.sum + n) →
    ∀ v : ℕ → Ord, (∀ i < n, v i < ε₀ * ω) →
      (sigma S1 (· ≤ 1) false (ε₀ * ω) q blocks v ↔
        sigma S1 (· ≤ 1) false (ε₀ * ω + ε₀) q blocks v) := by
  intro blocks hlen n q hs v hv
  have hone : S1 1 (ε₀ * ω) (ε₀ * ω + ε₀) := (S1_one _ _).2 (reach_omega le_self_add)
  have hsig := ((S1_presents.2 1 Nat.one_pos le_rfl _ _).1 hone).2
  match blocks, hlen with
  | [], _ => exact hsig [] (by simp) n q hs v hv
  | [k1], _ => exact hsig [k1] (by simp) n q hs v hv
  | [k1, k2], _ => exact pure_sigma2 k1 k2 n q hs v hv
  | _ :: _ :: _ :: _, h => exact absurd h (by simp)

/-- **The actual pure-R₂ first pair.** Only the presentation hypothesis is
used. -/
theorem firstPair_witness_of_presents {rows : Rows}
    (hR : presents (· ≤ 2) false rows) :
    rows 2 RnTopPoint.w (RnTopPoint.w + RnTopPoint.e) := by
  change rows 2 (ε₀ * ω) (ε₀ * ω + ε₀)
  have hT : RnCorrespondenceCap.PairTargetsAbove rows (ε₀ * ω + ε₀) := by
    have h := RnSharpTargetBound.pairTargets_epsilon_mul_omega_succ hR
    rwa [mul_add_one] at h
  have hagree := RnInitialReduct.first_agreement_canon hR hT
  have hdiag : ∀ x y, x < ε₀ * ω + ε₀ → y < ε₀ * ω + ε₀ → (rows 2 x y ↔ x = y) :=
    RnInitialReduct.second_diagonal_of_pairTargets hR hT
  have hA : Proofs.N27.AgreeBelow (· ≤ 1) rows S1 (ε₀ * ω + ε₀) := by
    intro k hk x y _ hy
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hk with rfl | rfl
    · exact (hR.1 x y).trans (S1_presents.1 x y).symm
    · exact hagree y hy.le x
  rw [hR.2 2 (by decide) (by decide)]
  refine ⟨le_self_add, ?_⟩
  intro blocks hlen n p hs v hv
  have hvb : ∀ i < n, v i < ε₀ * ω + ε₀ := fun i hi => (hv i hi).trans_le le_self_add
  have e := RnInitialReduct.sigma_translate (RnInitialReduct.eraseSecond_eval hA hdiag p) blocks
  rw [e (ε₀ * ω) n v le_self_add hs hvb, e (ε₀ * ω + ε₀) n v le_rfl hs hvb]
  exact pure_sigma_le2 blocks hlen n (RnInitialReduct.eraseSecond p)
    (RnInitialReduct.eraseSecond_scope p _ hs) v hv

/-- The same statement with the coordinates written out. -/
theorem firstPair_witness_of_presents' {rows : Rows}
    (hR : presents (· ≤ 2) false rows) :
    rows 2 (ε₀ * ω) (ε₀ * ω + ε₀) :=
  firstPair_witness_of_presents hR

/-- A proper pure-R₂ pair exists. -/
theorem hasStrictSecond_of_presents {rows : Rows}
    (hR : presents (· ≤ 2) false rows) : HasStrictSecond rows :=
  ⟨_, _, RnTopPoint.w_lt_we, firstPair_witness_of_presents hR⟩

/-- The canonical first coordinates are exactly ε₀·ω and ε₀·(ω+1). -/
theorem firstPair_eq_of_presents {rows : Rows}
    (hR : presents (· ≤ 2) false rows) :
    firstSource rows = ε₀ * ω ∧ firstTarget rows = ε₀ * (ω + 1) := by
  have h := RnSharpTargetBound.firstPair_eq_of_numerical_witness hR
    (firstPair_witness_of_presents hR)
  refine ⟨h.1, ?_⟩
  rw [h.2, mul_add_one]

theorem firstSource_eq_epsilon_mul_omega {rows : Rows}
    (hR : presents (· ≤ 2) false rows) : firstSource rows = ε₀ * ω :=
  (firstPair_eq_of_presents hR).1

theorem firstTarget_eq_epsilon_mul_omega_succ {rows : Rows}
    (hR : presents (· ≤ 2) false rows) : firstTarget rows = ε₀ * (ω + 1) :=
  (firstPair_eq_of_presents hR).2

/-- **Unconditional calibration** of every finite ordinary Candidate A
wrapper: rank ε₀ source, no empty unit, and least top ε₀·ω+ε₀. -/
theorem unit_wrapping_calibration_unconditional {rows : Rows}
    (hR : presents (· ≤ 2) false rows) (n : ℕ) :
    LogicUnity.TrackA.HasRankU (RnUnitWrapping.wrap n LogicUnity.TrackA.pEp) ε₀ ∧
      RnUnitWrapping.NoEmptyUnit (RnUnitWrapping.wrap n LogicUnity.TrackA.pEp) ∧
      RnCorrespondenceCap.leastVal rows (RnUnitWrapping.pairWithRoots (n + 1))
        (RnUnitWrapping.pairTop (n + 1)) = ε₀ * ω + ε₀ :=
  RnSharpTargetBound.unit_wrapping_calibration_of_numerical_witness hR
    (firstPair_witness_of_presents hR) n

end LogicUnity.CrossRepo.RnFirstPairWitness

#print axioms LogicUnity.CrossRepo.RnFirstPairWitness.firstPair_witness_of_presents
#print axioms LogicUnity.CrossRepo.RnFirstPairWitness.hasStrictSecond_of_presents
#print axioms LogicUnity.CrossRepo.RnFirstPairWitness.firstPair_eq_of_presents
#print axioms LogicUnity.CrossRepo.RnFirstPairWitness.unit_wrapping_calibration_unconditional
