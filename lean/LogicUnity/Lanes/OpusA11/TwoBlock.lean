import LogicUnity.Lanes.OpusA11.CleanOmegaOmega

/-!
# LogicUnity.Lanes.OpusA11.TwoBlock

Row-1 atom preservation for the **two-block move** of conjecture C-A9-2 (rows `0, 1`):
small points `x < Q` fixed, `a + δ ↦ a' + δ`, `b + δ ↦ b' + δ` (`δ < D`).  The only hypotheses
beyond the one-block ones are the small-point bound (`x < Q` reaches neither `a` nor `a'`) and
the **gadget atom** `a ≤₁ b + ε ↔ a' ≤₁ b' + ε` for `ε < D`.  Every other cross atom
`a + δ ≤₁ b + ε` (`δ > 0`) is false on both sides (`not_reach_block`).  The small-point bound
is discharged below `φ(ω^ω,0)` when `Q` is an ε-number (`two_block_row_iff_eps`).
-/

namespace LogicUnity.Lanes.OpusA11

open OriginalProblems.Patterns Ordinal Order LogicUnity.Lanes.OpusA LogicUnity.Lanes.OpusA3

variable {allowed : ℕ → Prop} {R : Rows}

/-- The two-block correspondence. -/
def TB (Q a a' b b' D x x' : Ordinal.{0}) : Prop :=
  (x < Q ∧ x' = x) ∨ (∃ δ < D, x = a + δ ∧ x' = a' + δ) ∨ (∃ δ < D, x = b + δ ∧ x' = b' + δ)

/-- Inside one principal block, `c + δ ≤₁ c + ε` depends only on `δ, ε` and the reach of `c`. -/
theorem block_row_iff (hR : presents allowed true R) (h1 : allowed 1) {c c' D δ ε : Ordinal.{0}}
    (hc : IsPrincipal (· + ·) c) (hc' : IsPrincipal (· + ·) c') (hDc : D ≤ c) (hDc' : D ≤ c')
    (hA : ∀ ε < D, R 1 c (c + ε)) (hA' : ∀ ε < D, R 1 c' (c' + ε)) (hδ : δ < D) (hε : ε < D) :
    R 1 (c + δ) (c + ε) ↔ R 1 (c' + δ) (c' + ε) := by
  rcases eq_or_ne δ 0 with rfl | hδ0
  · simp only [add_zero]; exact ⟨fun _ => hA' ε hε, fun _ => hA ε hε⟩
  have hδ0' : 0 < δ := pos_iff_ne_zero.2 hδ0
  rcases lt_trichotomy δ ε with hlt | rfl | hgt
  · exact ⟨fun h => (not_reach_block hR h1 hc hδ0' (hδ.trans_le hDc)
        ((add_lt_add_iff_left c).2 hlt) h).elim,
      fun h => (not_reach_block hR h1 hc' hδ0' (hδ.trans_le hDc')
        ((add_lt_add_iff_left c').2 hlt) h).elim⟩
  · exact ⟨fun _ => row_refl hR one_pos h1 _, fun _ => row_refl hR one_pos h1 _⟩
  · exact ⟨fun h => absurd (row_le hR one_pos h1 h) (not_le.2 ((add_lt_add_iff_left c).2 hgt)),
      fun h => absurd (row_le hR one_pos h1 h) (not_le.2 ((add_lt_add_iff_left c').2 hgt))⟩

/-- Cross atom `c + δ ≤₁ d + ε` with `c + D ≤ d`: for `δ > 0` it is false. -/
theorem cross_false (hR : presents allowed true R) (h1 : allowed 1) {c d D δ ε : Ordinal.{0}}
    (hc : IsPrincipal (· + ·) c) (hDc : D ≤ c) (hcd : c + D ≤ d) (hδ0 : 0 < δ) (hδ : δ < D) :
    ¬ R 1 (c + δ) (d + ε) :=
  not_reach_block hR h1 hc hδ0 (hδ.trans_le hDc)
    ((((add_lt_add_iff_left c).2 hδ).trans_le hcd).trans_le le_self_add)

/-- **Two-block atom preservation (row 1).** -/
theorem two_block_row_iff (hR : presents allowed true R) (h1 : allowed 1)
    {Q a a' b b' D : Ordinal.{0}}
    (hQa : Q ≤ a) (hQa' : Q ≤ a') (hDa : D ≤ a) (hDa' : D ≤ a') (hDb : D ≤ b) (hDb' : D ≤ b')
    (hab : a + D ≤ b) (hab' : a' + D ≤ b')
    (hPa : IsPrincipal (· + ·) a) (hPa' : IsPrincipal (· + ·) a')
    (hPb : IsPrincipal (· + ·) b) (hPb' : IsPrincipal (· + ·) b')
    (hsm : ∀ x < Q, ¬ R 1 x a ∧ ¬ R 1 x a')
    (hA : ∀ ε < D, R 1 a (a + ε)) (hA' : ∀ ε < D, R 1 a' (a' + ε))
    (hB : ∀ ε < D, R 1 b (b + ε)) (hB' : ∀ ε < D, R 1 b' (b' + ε))
    (hAB : ∀ ε < D, (R 1 a (b + ε) ↔ R 1 a' (b' + ε)))
    {x x' y y' : Ordinal.{0}} (hx : TB Q a a' b b' D x x') (hy : TB Q a a' b b' D y y') :
    R 1 x y ↔ R 1 x' y' := by
  -- small `x` reaches no point `≥ a` (resp. `≥ a'`)
  have smA : ∀ x < Q, ∀ z, a ≤ z → ¬ R 1 x z := fun x hx z hz h =>
    (hsm x hx).1 (row1_mono hR h1 h (hx.trans_le hQa).le hz)
  have smA' : ∀ x < Q, ∀ z, a' ≤ z → ¬ R 1 x z := fun x hx z hz h =>
    (hsm x hx).2 (row1_mono hR h1 h (hx.trans_le hQa').le hz)
  have down : ∀ u v : Ordinal.{0}, v < u → ¬ R 1 u v := fun u v hvu h =>
    absurd (row_le hR one_pos h1 h) (not_le.2 hvu)
  have hAb : ∀ δ < D, a + δ < b := fun δ hδ => ((add_lt_add_iff_left a).2 hδ).trans_le hab
  have hAb' : ∀ δ < D, a' + δ < b' := fun δ hδ => ((add_lt_add_iff_left a').2 hδ).trans_le hab'
  rcases hx with ⟨hx, rfl⟩ | ⟨δ, hδ, rfl, rfl⟩ | ⟨δ, hδ, rfl, rfl⟩ <;>
    rcases hy with ⟨hy, rfl⟩ | ⟨ε, hε, rfl, rfl⟩ | ⟨ε, hε, rfl, rfl⟩
  · exact Iff.rfl
  · exact ⟨fun h => (smA _ hx _ le_self_add h).elim, fun h => (smA' _ hx _ le_self_add h).elim⟩
  · exact ⟨fun h => (smA _ hx _ (hab.trans' le_self_add |>.trans le_self_add) h).elim,
      fun h => (smA' _ hx _ (hab'.trans' le_self_add |>.trans le_self_add) h).elim⟩
  · exact ⟨fun h => (down _ _ ((hy.trans_le hQa).trans_le le_self_add) h).elim,
      fun h => (down _ _ ((hy.trans_le hQa').trans_le le_self_add) h).elim⟩
  · exact block_row_iff hR h1 hPa hPa' hDa hDa' hA hA' hδ hε
  · rcases eq_or_ne δ 0 with rfl | hδ0
    · simp only [add_zero]; exact hAB ε hε
    · have hδ0' := pos_iff_ne_zero.2 hδ0
      exact ⟨fun h => (cross_false hR h1 hPa hDa hab hδ0' hδ h).elim,
        fun h => (cross_false hR h1 hPa' hDa' hab' hδ0' hδ h).elim⟩
  · exact ⟨fun h => (down _ _ (((hy.trans_le hQa).trans_le (le_self_add.trans hab)).trans_le
        le_self_add) h).elim,
      fun h => (down _ _ (((hy.trans_le hQa').trans_le (le_self_add.trans hab')).trans_le
        le_self_add) h).elim⟩
  · exact ⟨fun h => (down _ _ ((hAb ε hε).trans_le le_self_add) h).elim,
      fun h => (down _ _ ((hAb' ε hε).trans_le le_self_add) h).elim⟩
  · exact block_row_iff hR h1 hPb hPb' hDb hDb' hB hB' hδ hε

/-- The two-block move with the small-point hypothesis discharged: `Q` an ε-number and
`a, a' < φ(ω^ω, 0)` (lemma `small_not_reach_ge`). -/
theorem two_block_row_iff_eps (hR : presents allowed true R) (h1 : allowed 1)
    {Q a a' b b' D : Ordinal.{0}} (hQ : ω ^ Q = Q)
    (hQa : Q ≤ a) (hQa' : Q ≤ a') (ha : a < veblen (ω ^ ω) 0) (ha' : a' < veblen (ω ^ ω) 0)
    (hDa : D ≤ a) (hDa' : D ≤ a') (hDb : D ≤ b) (hDb' : D ≤ b')
    (hab : a + D ≤ b) (hab' : a' + D ≤ b')
    (hPa : IsPrincipal (· + ·) a) (hPa' : IsPrincipal (· + ·) a')
    (hPb : IsPrincipal (· + ·) b) (hPb' : IsPrincipal (· + ·) b')
    (hA : ∀ ε < D, R 1 a (a + ε)) (hA' : ∀ ε < D, R 1 a' (a' + ε))
    (hB : ∀ ε < D, R 1 b (b + ε)) (hB' : ∀ ε < D, R 1 b' (b' + ε))
    (hAB : ∀ ε < D, (R 1 a (b + ε) ↔ R 1 a' (b' + ε)))
    {x x' y y' : Ordinal.{0}} (hx : TB Q a a' b b' D x x') (hy : TB Q a a' b b' D y y') :
    R 1 x y ↔ R 1 x' y' :=
  two_block_row_iff hR h1 hQa hQa' hDa hDa' hDb hDb' hab hab' hPa hPa' hPb hPb'
    (fun _ hx => ⟨small_not_reach_ge hR h1 hQ hQa ha hx, small_not_reach_ge hR h1 hQ hQa' ha' hx⟩)
    hA hA' hB hB' hAB hx hy

end LogicUnity.Lanes.OpusA11

#print axioms LogicUnity.Lanes.OpusA11.block_row_iff
#print axioms LogicUnity.Lanes.OpusA11.cross_false
#print axioms LogicUnity.Lanes.OpusA11.two_block_row_iff
#print axioms LogicUnity.Lanes.OpusA11.two_block_row_iff_eps
