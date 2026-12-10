import LogicUnity.Lanes.OpusA9.BlockTransfer
import LogicUnity.Lanes.OpusA8.ReachEpsBelow
import LogicUnity.Lanes.OpusA3.UpperOmegaOmega

/-!
# OpusA10 / A-c5: the small-point cleanliness hypothesis below φ(ω·2,0)

`OpusA9.bmap_row_iff_gen` (one-block atom preservation for `a + δ ↦ Q + δ`) takes the hypothesis
`hsm : ∀ x < Q, ¬ R 1 x Q ∧ ¬ R 1 x a`.  Here it is discharged outright for every ε-number
`Q ≤ a < φ(ω·2,0)`, using `OpusA8.veblen_omega_two_le_of_reach_eps` and `OpusA3.not_reach_zero`.
This is the atom-at-risk half of the two-level move needed for conjecture C5.
-/

namespace LogicUnity.Lanes.OpusA10

open OriginalProblems.Patterns Ordinal Order LogicUnity.Lanes.OpusA LogicUnity.Lanes.OpusA3

variable {allowed : ℕ → Prop} {R : Rows}

/-- Below `φ(ω·2,0)`, no point below an ε-number `Q` reaches `Q`, or any `x ≥ Q`. -/
theorem small_not_reach_ge (hR : presents allowed true R) (h1 : allowed 1) {Q a x : Ordinal.{0}}
    (hQ : ω ^ Q = Q) (hQa : Q ≤ a) (ha : a < veblen (ω * 2) 0) (hx : x < Q) :
    ¬ R 1 x a := by
  intro h
  have hQpos : 0 < Q := by
    rcases eq_or_ne Q 0 with h0 | h0
    · rw [h0, opow_zero] at hQ; exact absurd hQ one_ne_zero
    · exact pos_iff_ne_zero.2 h0
  have hxQ : R 1 x Q := row1_mono hR h1 h hx.le hQa
  rcases eq_or_ne x 0 with rfl | hx0
  · exact not_reach_zero hR h1 hQpos hxQ
  · have := OpusA8.veblen_omega_two_le_of_reach_eps hR h1 (pos_iff_ne_zero.2 hx0) hx hQ hxQ
    exact absurd (this.trans_lt (hx.trans (hQa.trans_lt ha))) (lt_irrefl _)

/-- The `hsm` hypothesis of `bmap_row_iff_gen`, for every ε-number `Q ≤ a < φ(ω·2,0)`. -/
theorem small_clean (hR : presents allowed true R) (h1 : allowed 1) {Q a : Ordinal.{0}}
    (hQ : ω ^ Q = Q) (hQa : Q ≤ a) (ha : a < veblen (ω * 2) 0) :
    ∀ x < Q, ¬ R 1 x Q ∧ ¬ R 1 x a := fun _ hx =>
  ⟨small_not_reach_ge hR h1 hQ le_rfl (hQa.trans_lt ha) hx,
   small_not_reach_ge hR h1 hQ hQa ha hx⟩

/-- One-block atom preservation `a + δ ↦ Q + δ` with `Q < a < φ(ω·2,0)`, `Q` an ε-number:
`bmap_row_iff_gen` with the cleanliness hypothesis discharged. -/
theorem bmap_row_iff_below_veblen_omega_two (hR : presents allowed true R) (h1 : allowed 1)
    {a Q D : Ordinal.{0}} (hQa : Q < a) (ha : a < veblen (ω * 2) 0) (hQ : ω ^ Q = Q)
    (hDQ : D ≤ Q) (hP : IsPrincipal (· + ·) a)
    (hA : ∀ δ < D, R 1 a (a + δ)) (hB : ∀ δ < D, R 1 Q (Q + δ))
    {x y : Ordinal.{0}} (hx : BDom a Q D x) (hy : BDom a Q D y) :
    R 1 x y ↔ R 1 (bmap a Q x) (bmap a Q y) := by
  have hQP : IsPrincipal (· + ·) Q := by rw [← hQ]; exact isPrincipal_add_omega0_opow _
  exact OpusA9.bmap_row_iff_gen hR h1 hQa hDQ hP hQP (small_clean hR h1 hQ hQa.le ha) hA hB hx hy

/-- `φ(ω+m+1,0) < φ(ω·2,0)`: the C5 points lie in the range of `small_clean`. -/
theorem veblen_omega_add_lt_omega_two (m : ℕ) :
    veblen (ω + ((m + 1 : ℕ) : Ordinal.{0})) 0 < veblen (ω * 2) 0 := by
  rw [veblen_zero_lt_veblen_zero]
  have hlt : ω + ((m + 1 : ℕ) : Ordinal.{0}) < ω + ω :=
    (add_lt_add_iff_left ω).2 (by exact_mod_cast natCast_lt_omega0 (m + 1))
  refine hlt.trans_le (le_of_eq ?_)
  rw [← one_add_one_eq_two, mul_add, mul_one]

/-- C5 setting: every ε-number `Q ≤ φ(ω+m+1,0)` is clean. -/
theorem small_clean_c5 (hR : presents allowed true R) (h1 : allowed 1) (m : ℕ) {Q : Ordinal.{0}}
    (hQ : ω ^ Q = Q) (hQa : Q ≤ veblen (ω + ((m + 1 : ℕ) : Ordinal.{0})) 0) :
    ∀ x < Q, ¬ R 1 x Q ∧ ¬ R 1 x (veblen (ω + ((m + 1 : ℕ) : Ordinal.{0})) 0) :=
  small_clean hR h1 hQ hQa (veblen_omega_add_lt_omega_two m)

end LogicUnity.Lanes.OpusA10

#print axioms LogicUnity.Lanes.OpusA10.small_not_reach_ge
#print axioms LogicUnity.Lanes.OpusA10.small_clean
#print axioms LogicUnity.Lanes.OpusA10.bmap_row_iff_below_veblen_omega_two
#print axioms LogicUnity.Lanes.OpusA10.veblen_omega_add_lt_omega_two
#print axioms LogicUnity.Lanes.OpusA10.small_clean_c5
