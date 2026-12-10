import LogicUnity.Lanes.OpusA.ReachShape
import LogicUnity.Lanes.OpusA9.BlockTransfer
import LogicUnity.Lanes.OpusA3.UpperOmegaOmega

/-!
# LogicUnity.Lanes.OpusA11.ReachOmegaOmega

`OpusA8.veblen_omega_two_le_of_reach_eps` raised from `φ(ω·2,0)` to `φ(ω^ω,0)` (rows `0, 1`,
any `allowed`), via lane OpusA's level theorem `levelG` (all `1 ≤ ξ < ω^ω`):

* `veblen_omega_opow_omega_le_of_reach` — `0 < r`, `r ≤₁ c`, `r·(1+ξ) ≤ c` for all `ξ < ω^ω`
  ⇒ `φ(ω^ω, 0) ≤ r`;
* `reach_lt_mul` — **bounded reach**: `0 < x < φ(ω^ω,0)`, `x ≤₁ c` ⇒ `c < x·ω^ω`;
* `veblen_omega_opow_omega_le_of_reach_eps` — `0 < r < Q`, `ω^Q = Q`, `r ≤₁ Q` ⇒ `φ(ω^ω,0) ≤ r`:
  below `φ(ω^ω,0)` no point reaches an ε-number above it;
* `small_clean'`, `bmap_row_iff_below_veblen_omega_opow_omega` — lane OpusA10's one-block atom
  preservation lifted from the ceiling `φ(ω·2,0)` to `φ(ω^ω,0)`.
-/

namespace LogicUnity.Lanes.OpusA11

open OriginalProblems.Patterns Ordinal Order LogicUnity.Lanes.OpusA LogicUnity.Lanes.OpusA3

variable {allowed : ℕ → Prop} {R : Rows}

theorem one_add_lt_omega_opow_omega {ξ : Ordinal.{0}} (hξ : ξ < ω ^ ω) : 1 + ξ < ω ^ ω :=
  isPrincipal_add_omega0_opow ω (lt_of_lt_of_le one_lt_omega0
    (by simpa using right_le_opow (ω : Ordinal.{0}) one_lt_omega0)) hξ

/-- **Level `ω^ω`**: a point `r > 0` that `≤₁`-reaches some `c ≥ r·(1+ξ)` for every `ξ < ω^ω`
is `≥ φ(ω^ω, 0)`. -/
theorem veblen_omega_opow_omega_le_of_reach (hR : presents allowed true R) (h1 : allowed 1)
    {r c : Ordinal.{0}} (hr : 0 < r) (h : R 1 r c)
    (hc : ∀ ξ < ω ^ ω, r * (1 + ξ) ≤ c) : veblen (ω ^ ω) 0 ≤ r := by
  have hall : ∀ ξ, ξ ≠ 0 → ξ < ω ^ ω → veblen ξ 0 ≤ r := fun ξ hξ0 hξ => by
    obtain ⟨ζ, hζ⟩ := levelG hR h1 ξ hξ0 hξ r c hr (hc ξ hξ) h
    rw [← hζ]; exact veblen_le_veblen_iff_right.2 (by simp)
  have hlim : IsSuccLimit (ω ^ ω : Ordinal.{0}) := isSuccLimit_opow one_lt_omega0 isSuccLimit_omega0
  have h1ω : (1 : Ordinal.{0}) < ω ^ ω := lt_of_lt_of_le one_lt_omega0
    (by simpa using right_le_opow (ω : Ordinal.{0}) one_lt_omega0)
  rw [isNormal_veblen_zero.le_iff_forall_le hlim]
  intro o ho
  rcases eq_or_ne o 0 with rfl | ho0
  · exact (isNormal_veblen_zero.strictMono.monotone (show (0 : Ordinal.{0}) ≤ 1 from zero_le_one)).trans
      (hall 1 one_ne_zero h1ω)
  · exact hall o ho0 ho

/-- **Bounded reach below `φ(ω^ω, 0)`**: if `0 < x < φ(ω^ω,0)` and `x ≤₁ c` then `c < x·ω^ω`.
So `sup {c : x ≤₁ c} ≤ x·ω^ω < φ(ω^ω,0)` for every such `x`. -/
theorem reach_lt_mul (hR : presents allowed true R) (h1 : allowed 1) {x c : Ordinal.{0}}
    (hx0 : 0 < x) (hx : x < veblen (ω ^ ω) 0) (h : R 1 x c) : c < x * ω ^ ω := by
  by_contra hc
  rw [not_lt] at hc
  refine absurd (veblen_omega_opow_omega_le_of_reach hR h1 hx0 h fun ξ hξ => ?_) (not_le.2 hx)
  exact (mul_le_mul_left' (one_add_lt_omega_opow_omega hξ).le x).trans hc

/-- **No small point reaches an ε-number from below `φ(ω^ω,0)`**: if `0 < r < Q`, `ω^Q = Q` and
`r ≤₁ Q`, then `φ(ω^ω, 0) ≤ r`.  (Strengthens `OpusA8.veblen_omega_two_le_of_reach_eps`.) -/
theorem veblen_omega_opow_omega_le_of_reach_eps (hR : presents allowed true R) (h1 : allowed 1)
    {r Q : Ordinal.{0}} (hr : 0 < r) (hrQ : r < Q) (hQ : ω ^ Q = Q) (h : R 1 r Q) :
    veblen (ω ^ ω) 0 ≤ r := by
  have hQlim : IsSuccLimit Q := by
    rw [← hQ]
    exact isSuccLimit_opow_left isSuccLimit_omega0 (hr.trans hrQ).ne'
  have hωQ : ω ≤ Q := omega0_le_of_isSuccLimit hQlim
  have hωωQ : ω ^ ω ≤ Q := by
    calc (ω ^ ω : Ordinal.{0}) ≤ ω ^ Q := opow_le_opow_right omega0_pos hωQ
      _ = Q := hQ
  have hQM : IsPrincipal (· * ·) Q := by
    have := isPrincipal_mul_omega0_opow_opow Q
    rwa [hQ, hQ] at this
  refine veblen_omega_opow_omega_le_of_reach hR h1 hr h fun ξ hξ => ?_
  exact (hQM hrQ ((one_add_lt_omega_opow_omega hξ).trans_le hωωQ)).le

/-- Below `φ(ω^ω,0)`, no point below an ε-number `Q` reaches `Q` or any `a ≥ Q`. -/
theorem small_not_reach_ge (hR : presents allowed true R) (h1 : allowed 1) {Q a x : Ordinal.{0}}
    (hQ : ω ^ Q = Q) (hQa : Q ≤ a) (ha : a < veblen (ω ^ ω) 0) (hx : x < Q) :
    ¬ R 1 x a := by
  intro h
  have hQpos : 0 < Q := by
    rcases eq_or_ne Q 0 with h0 | h0
    · rw [h0, opow_zero] at hQ; exact absurd hQ one_ne_zero
    · exact pos_iff_ne_zero.2 h0
  have hxQ : R 1 x Q := row1_mono hR h1 h hx.le hQa
  rcases eq_or_ne x 0 with rfl | hx0
  · exact not_reach_zero hR h1 hQpos hxQ
  · have := veblen_omega_opow_omega_le_of_reach_eps hR h1 (pos_iff_ne_zero.2 hx0) hx hQ hxQ
    exact absurd (this.trans_lt (hx.trans (hQa.trans_lt ha))) (lt_irrefl _)

/-- The `hsm` hypothesis of `OpusA9.bmap_row_iff_gen`, for every ε-number `Q ≤ a < φ(ω^ω,0)`. -/
theorem small_clean' (hR : presents allowed true R) (h1 : allowed 1) {Q a : Ordinal.{0}}
    (hQ : ω ^ Q = Q) (hQa : Q ≤ a) (ha : a < veblen (ω ^ ω) 0) :
    ∀ x < Q, ¬ R 1 x Q ∧ ¬ R 1 x a := fun _ hx =>
  ⟨small_not_reach_ge hR h1 hQ le_rfl (hQa.trans_lt ha) hx,
   small_not_reach_ge hR h1 hQ hQa ha hx⟩

/-- One-block atom preservation `a + δ ↦ Q + δ`, `Q < a < φ(ω^ω,0)`, `Q` an ε-number. -/
theorem bmap_row_iff_below_veblen_omega_opow_omega (hR : presents allowed true R)
    (h1 : allowed 1) {a Q D : Ordinal.{0}} (hQa : Q < a) (ha : a < veblen (ω ^ ω) 0)
    (hQ : ω ^ Q = Q) (hDQ : D ≤ Q) (hP : IsPrincipal (· + ·) a)
    (hA : ∀ δ < D, R 1 a (a + δ)) (hB : ∀ δ < D, R 1 Q (Q + δ))
    {x y : Ordinal.{0}} (hx : BDom a Q D x) (hy : BDom a Q D y) :
    R 1 x y ↔ R 1 (bmap a Q x) (bmap a Q y) := by
  have hQP : IsPrincipal (· + ·) Q := by rw [← hQ]; exact isPrincipal_add_omega0_opow _
  exact OpusA9.bmap_row_iff_gen hR h1 hQa hDQ hP hQP (small_clean' hR h1 hQ hQa.le ha) hA hB hx hy

end LogicUnity.Lanes.OpusA11

#print axioms LogicUnity.Lanes.OpusA11.veblen_omega_opow_omega_le_of_reach
#print axioms LogicUnity.Lanes.OpusA11.reach_lt_mul
#print axioms LogicUnity.Lanes.OpusA11.veblen_omega_opow_omega_le_of_reach_eps
#print axioms LogicUnity.Lanes.OpusA11.small_not_reach_ge
#print axioms LogicUnity.Lanes.OpusA11.small_clean'
#print axioms LogicUnity.Lanes.OpusA11.bmap_row_iff_below_veblen_omega_opow_omega
