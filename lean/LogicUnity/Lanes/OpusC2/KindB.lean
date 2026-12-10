import LogicUnity.Lanes.OpusC.Normalize
import LogicUnity.TrackC.ProofsAlternation

/-!
# LogicUnity.Lanes.OpusC2.KindB

States of kind (B) (`t_i = 1_i = 2_i = 0 < f_i`) in an upper triangular weakly orienting
interpretation.

* `kindB_lmark_diag` — at a state with `1_i = 0 < f_i` the left marker has diagonal 0
  (diagonal of `◁1 → ◁ff`).
* `entry_first_mid` — the entry `(0, i)` of a product whose left factor vanishes on the
  first row strictly between `0` and `i` has only the two terms through `0` and `i`.
* `kindB_unreachable` — **a kind-(B) state with `f_i > 1` cannot be entered** (after
  normalizing the markers) when no state strictly between `0` and `i` can. The rules
  `f2`, `t1` at `(0, i)` give `a₂ ≥ a_f + φ a₁` and `a₁ ≥ a_f + φ a₂` for the entering
  weights `a_σ = σ(0,i)`, impossible with `φ > 1` unless `a₁ = a₂ = a_f = 0`; then `f1`,
  `f0`, `◁1 → ◁ff` kill `a_t`, `a₀`, `a_◁`.
* `kindB_first_unreachable` — the case `i = 1`, every dimension: state 1 of kind (B)
  with `f₁ > 1` is dead.
-/

namespace LogicUnity.Lanes.OpusC2

open LogicUnity.TrackC LogicUnity.Lanes.OpusC Matrix

variable {d : ℕ}

/-- The diagonal of a product of upper triangular matrices. -/
theorem diag_mul_ut {n : ℕ} {A B : Matrix (Fin n) (Fin n) ℝ}
    (hA : ∀ i j, j < i → A i j = 0) (hB : ∀ i j, j < i → B i j = 0) (i : Fin n) :
    (A * B) i i = A i i * B i i := by
  rw [Matrix.mul_apply]
  apply Finset.sum_eq_single i
  · intro k _ hk
    rcases lt_or_gt_of_ne hk with h | h
    · rw [hA i k h, zero_mul]
    · rw [hB k i h, mul_zero]
  · intro h; exact absurd (Finset.mem_univ i) h

/-- **The left marker vanishes on the diagonal at a state with `1_i = 0 < f_i`.** -/
theorem kindB_lmark_diag (I : MatrixInterp d) (hT : I.IsUpperTriangular)
    (hw : I.WeaklyOrients) (i : Fin (d + 1)) (hf : 0 < I.mat .f i i)
    (h1 : I.mat .d1 i i = 0) : I.mat .lmark i i = 0 := by
  have h := hw .l1 i i
  have el : I.eval Rule.l1.lhs = I.mat .lmark * I.mat .d1 := by
    simp [Rule.lhs, MatrixInterp.eval]
  have er : I.eval Rule.l1.rhs = I.mat .lmark * (I.mat .f * I.mat .f) := by
    simp [Rule.rhs, MatrixInterp.eval]
  have hTm : ∀ σ, ∀ a b : Fin (d + 1), b < a → I.mat σ a b = 0 := fun σ a b h => hT σ a b h
  have hff : ∀ a b : Fin (d + 1), b < a → (I.mat .f * I.mat .f) a b = 0 := by
    intro a b hab
    rw [Matrix.mul_apply]
    apply Finset.sum_eq_zero
    intro k _
    rcases lt_or_ge k a with hk | hk
    · rw [hTm .f a k hk, zero_mul]
    · rw [hTm .f k b (lt_of_lt_of_le hab hk), mul_zero]
  rw [el, er, diag_mul_ut (hTm _) (hTm _), diag_mul_ut (hTm _) hff,
    diag_mul_ut (hTm _) (hTm _), h1] at h
  have hL := I.nonneg .lmark i i
  have : I.mat .lmark i i * (I.mat .f i i * I.mat .f i i) ≤ 0 := by linarith
  have hpos : 0 < I.mat .f i i * I.mat .f i i := mul_pos hf hf
  nlinarith

/-- The entry `(0, i)` of a product `A * B` with `A` vanishing on the first row strictly
between `0` and `i` and `B` upper triangular. -/
theorem entry_first_mid {n : ℕ} {A B : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    (i : Fin (n + 1)) (hi0 : i ≠ 0)
    (hA : ∀ k : Fin (n + 1), 0 < k → k < i → A 0 k = 0)
    (hB : ∀ k : Fin (n + 1), i < k → B k i = 0) :
    (A * B) 0 i = A 0 0 * B 0 i + A 0 i * B i i := by
  rw [Matrix.mul_apply]
  apply Finset.sum_eq_add (0 : Fin (n + 1)) i (Ne.symm hi0)
  · intro k _ hk
    rcases lt_trichotomy k i with h | h | h
    · rw [hA k (Fin.pos_of_ne_zero hk.1) h, zero_mul]
    · exact absurd h hk.2
    · rw [hB k h, mul_zero]
  · intro h; exact absurd (Finset.mem_univ _) h
  · intro h; exact absurd (Finset.mem_univ _) h

/-- **A kind-(B) state with `f_i > 1` cannot be entered** when no state strictly between
the first state and it can (reachability after normalizing the markers). -/
theorem kindB_unreachable (I : MatrixInterp d) (hT : I.IsUpperTriangular)
    (h00 : ∀ σ, 1 ≤ I.mat σ 0 0) (hw : I.WeaklyOrients) (i : Fin (d + 1)) (hi0 : i ≠ 0)
    (hil : i ≠ Fin.last d)
    (ht : I.mat .t i i = 0) (h1 : I.mat .d1 i i = 0) (h2 : I.mat .d2 i i = 0)
    (hf : 1 < I.mat .f i i)
    (hbelow : ∀ k : Fin (d + 1), 0 < k → k < i → ¬ Reach (normMarkers I) k) :
    ¬ Reach (normMarkers I) i := by
  set J := normMarkers I with hJ
  have hJT : J.IsUpperTriangular := normMarkers_triangular I hT
  have hJw : J.WeaklyOrients := normMarkers_weak I hw
  have hJ00 : ∀ σ, 1 ≤ J.mat σ 0 0 := normMarkers_first I h00
  obtain ⟨ef, et, e0, e1, e2⟩ := triangular_first_entries_one J hJT hJ00 hJw
  -- words vanish on the first row strictly between 0 and i
  have hrow : ∀ (w : List Sym) (k : Fin (d + 1)), 0 < k → k < i → J.eval w 0 k = 0 := by
    intro w k hk0 hki
    have hn := J.eval_nonneg w 0 k
    by_contra hne
    exact hbelow k hk0 hki ⟨w, lt_of_le_of_ne hn (Ne.symm hne)⟩
  have hmrow : ∀ σ (k : Fin (d + 1)), 0 < k → k < i → J.mat σ 0 k = 0 := by
    intro σ k hk0 hki
    have := hrow [σ] k hk0 hki
    rwa [eval_single] at this
  have hcol : ∀ σ (k : Fin (d + 1)), i < k → J.mat σ k i = 0 := fun σ k h => hJT σ k i h
  -- diagonal at i
  have dig : ∀ σ : Sym, σ ≠ .lmark ∧ σ ≠ .rmark → J.mat σ i i = I.mat σ i i := by
    intro σ hσ; rw [normMarkers_digit I σ hσ]
  have Jt : J.mat .t i i = 0 := by rw [dig .t (by simp)]; exact ht
  have J1 : J.mat .d1 i i = 0 := by rw [dig .d1 (by simp)]; exact h1
  have J2 : J.mat .d2 i i = 0 := by rw [dig .d2 (by simp)]; exact h2
  have Jf : J.mat .f i i = I.mat .f i i := dig .f (by simp)
  set φ := I.mat .f i i with hφ
  set z := J.mat .d0 i i
  -- entering weights
  set af := J.mat .f 0 i
  set at' := J.mat .t 0 i
  set a0 := J.mat .d0 0 i
  set a1 := J.mat .d1 0 i
  set a2 := J.mat .d2 0 i
  set aL := J.mat .lmark 0 i
  have nf : 0 ≤ af := J.nonneg _ _ _
  have nt : 0 ≤ at' := J.nonneg _ _ _
  have n0 : 0 ≤ a0 := J.nonneg _ _ _
  have n1 : 0 ≤ a1 := J.nonneg _ _ _
  have n2 : 0 ≤ a2 := J.nonneg _ _ _
  have nL : 0 ≤ aL := J.nonneg _ _ _
  -- the product formula for two letters
  have two : ∀ a b : Sym, (J.mat a * J.mat b) 0 i = J.mat a 0 0 * J.mat b 0 i + J.mat a 0 i * J.mat b i i :=
    fun a b => entry_first_mid i hi0 (hmrow a) (hcol b)
  have rule2 : ∀ (r : Rule) (a b c e : Sym), r.lhs = [a, b] → r.rhs = [c, e] →
      (J.mat c * J.mat e) 0 i ≤ (J.mat a * J.mat b) 0 i := by
    intro r a b c e hl hr
    have h := hJw r 0 i
    rw [hl, hr, eval_cons_cons, eval_cons_cons] at h
    exact h
  have rf2 := rule2 .f2 .f .d2 .d1 .f rfl rfl
  have rt1 := rule2 .t1 .t .d1 .d2 .f rfl rfl
  have rf1 := rule2 .f1 .f .d1 .d0 .t rfl rfl
  have rf0 := rule2 .f0 .f .d0 .d0 .f rfl rfl
  rw [two, two, ef, e1, J2, Jf] at rf2
  rw [two, two, et, e2, J1, Jf] at rt1
  rw [two, two, ef, e0, J1, Jt] at rf1
  rw [two, two, ef, e0, Jf] at rf0
  -- rf2 : af + a1 φ ≤ a2 ; rt1 : af + a2 φ ≤ a1
  have ha2 : a2 = 0 := by nlinarith
  have ha1 : a1 = 0 := by nlinarith
  have haf : af = 0 := by nlinarith
  have hat : at' = 0 := by nlinarith
  have ha0 : a0 = 0 := by
    rw [show J.mat .f 0 i = 0 from haf] at rf0
    nlinarith
  -- the left marker: ◁1 → ◁ff at (0, i)
  have hL : aL = 0 := by
    have h := hJw .l1 0 i
    have el : J.eval Rule.l1.lhs = J.mat .lmark * J.mat .d1 := by
      simp [Rule.lhs, MatrixInterp.eval]
    have er : J.eval Rule.l1.rhs = (J.mat .lmark * J.mat .f) * J.mat .f := by
      simp [Rule.rhs, MatrixInterp.eval, Matrix.mul_assoc]
    have hLf_row : ∀ k : Fin (d + 1), 0 < k → k < i → (J.mat .lmark * J.mat .f) 0 k = 0 := by
      intro k hk0 hki
      have := hrow [.lmark, .f] k hk0 hki
      rwa [eval_cons_cons] at this
    rw [el, er, two, entry_first_mid i hi0 hLf_row (hcol .f), two, J1, Jf] at h
    -- h : (◁f)00 * af + (◁00 * af + aL * φ) * φ ≤ ◁00 * a1 + aL * 0
    rw [show J.mat .f 0 i = 0 from haf, show J.mat .d1 0 i = 0 from ha1] at h
    have hφ0 : 0 < φ := by linarith
    simp only [mul_zero, zero_add, add_zero] at h
    by_contra hne
    have hpos : 0 < J.mat .lmark 0 i := lt_of_le_of_ne nL (Ne.symm hne)
    have := mul_pos (mul_pos hpos hφ0) hφ0
    linarith
  have hR : J.mat .rmark 0 i = 0 := by
    have hk : ¬ Kept i := by
      rintro (h | h)
      · exact hi0 h
      · exact hil h
    simp only [hJ, normMarkers, normMat, if_neg hk]
  have hall : ∀ σ, J.mat σ 0 i = 0 := by
    intro σ
    cases σ
    · exact ha0
    · exact ha1
    · exact ha2
    · exact haf
    · exact hat
    · exact hL
    · exact hR
  -- hence every word vanishes at (0, i)
  have hwords : ∀ w : List Sym, J.eval w 0 i = 0 := by
    intro w
    induction w with
    | nil => simp [MatrixInterp.eval, Ne.symm hi0]
    | cons σ w ih =>
      show (J.mat σ * J.eval w) 0 i = 0
      rw [entry_first_mid i hi0 (hmrow σ) (fun k hk => J.eval_upper hJT w k i hk), ih, hall σ]
      ring
  rintro ⟨w, hw'⟩
  rw [hwords w] at hw'
  exact lt_irrefl 0 hw'

/-- **State 1 of kind (B) with `f₁ > 1` is dead**, every dimension `d ≥ 2`. -/
theorem kindB_first_unreachable (I : MatrixInterp d) (hT : I.IsUpperTriangular)
    (h00 : ∀ σ, 1 ≤ I.mat σ 0 0) (hw : I.WeaklyOrients) (i : Fin (d + 1))
    (hi1 : (i : ℕ) = 1) (hil : i ≠ Fin.last d)
    (ht : I.mat .t i i = 0) (h1 : I.mat .d1 i i = 0) (h2 : I.mat .d2 i i = 0)
    (hf : 1 < I.mat .f i i) :
    ¬ Reach (normMarkers I) i := by
  refine kindB_unreachable I hT h00 hw i (fun h => by rw [h] at hi1; simp at hi1) hil ht h1 h2 hf ?_
  intro k hk0 hki
  exfalso
  have a : 0 < (k : ℕ) := hk0
  have b : (k : ℕ) < (i : ℕ) := hki
  omega

end LogicUnity.Lanes.OpusC2

#print axioms LogicUnity.Lanes.OpusC2.kindB_lmark_diag
#print axioms LogicUnity.Lanes.OpusC2.entry_first_mid
#print axioms LogicUnity.Lanes.OpusC2.kindB_unreachable
#print axioms LogicUnity.Lanes.OpusC2.kindB_first_unreachable
