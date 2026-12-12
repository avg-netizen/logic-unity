import LogicUnity.Lanes.OpusA.ReachGadget
import LogicUnity.Lanes.OpusA11.ReachOmegaOmega

/-!
# LogicUnity.Lanes.OpusA13.CeilingPartner

Partner reduction for the ε-reach ceiling.  `OpusA11.veblen_omega_opow_omega_le_of_reach_eps`
gives `φ(ω^ω,0) ≤ r` from `0 < r < Q`, `ω^Q = Q`, `r ≤₁ Q`.  Here: **one partner inside
`(r, Q)` lifts the bound to `Γ₀`** (and `φ(r,0) = r`):

* `gamma_zero_le_of_reach_partner` — `0 < r < v`, `v ≤₁ v + r`, `v + r ≤ Q`, `r ≤₁ Q`
  ⇒ `φ(r,0) = r ∧ Γ₀ ≤ r` (no ε-hypothesis needed);
* `gamma_zero_le_of_reach_eps_partner` — the ε-form: `ω^Q = Q`, `r < v < Q`, `v ≤₁ v + r`,
  `r ≤₁ Q` ⇒ the same;
* `veblen_le_of_reach_eps_partner_level` — level-wise: a partner `v ≤₁ v + (θ+1)` inside
  `(r,Q)` gives `r ∈ range φ(θ, ·)` for any `0 < θ < r`.

So the remaining gap is exactly: does `r ≤₁ Q` (Q an ε-number above `r`) force a point
`v ∈ (r, Q)` with `v ≤₁ v + r` (or with `v ≤₁ v + (θ+1)` for each `θ < r`)?
-/

namespace LogicUnity.Lanes.OpusA13

open OriginalProblems.Patterns Ordinal Order LogicUnity.Lanes.OpusA

variable {allowed : ℕ → Prop} {R : Rows}

/-- **Partner reduction**: a partner `v ≤₁ v + r` with `r < v`, `v + r ≤ Q`, together with
`r ≤₁ Q`, forces `φ(r,0) = r` and `Γ₀ ≤ r`. -/
theorem gamma_zero_le_of_reach_partner (hR : presents allowed true R) (h1 : allowed 1)
    {r v Q : Ordinal.{0}} (hr : 0 < r) (hrv : r < v) (hv : R 1 v (v + r)) (hvQ : v + r ≤ Q)
    (h : R 1 r Q) : veblen r 0 = r ∧ gamma 0 ≤ r :=
  gamma_zero_le_of_gadget hR h1 hr hrv
    (row1_mono hR h1 h (hrv.le.trans le_self_add) hvQ) hv

/-- The ε-form: for `Q` an ε-number, any partner `v ≤₁ v + r` strictly between `r` and `Q`
lifts `φ(ω^ω,0) ≤ r` to `Γ₀ ≤ r`. -/
theorem gamma_zero_le_of_reach_eps_partner (hR : presents allowed true R) (h1 : allowed 1)
    {r v Q : Ordinal.{0}} (hr : 0 < r) (hrv : r < v) (hvQ : v < Q) (hQ : ω ^ Q = Q)
    (hv : R 1 v (v + r)) (h : R 1 r Q) : veblen r 0 = r ∧ gamma 0 ≤ r := by
  have hQP : IsPrincipal (· + ·) Q := by rw [← hQ]; exact isPrincipal_add_omega0_opow _
  exact gamma_zero_le_of_reach_partner hR h1 hr hrv hv (hQP hvQ (hrv.trans hvQ)).le h

/-- Level-wise partner reduction: a partner `v ≤₁ v + (θ+1)` in `(r, Q)` puts `r` in the range
of `φ(θ, ·)` (`0 < θ < r`, `Q` an ε-number, `r ≤₁ Q`). -/
theorem veblen_le_of_reach_eps_partner_level (hR : presents allowed true R) (h1 : allowed 1)
    {r v Q θ : Ordinal.{0}} (hr : 0 < r) (hθ0 : θ ≠ 0) (hθr : θ < r) (hrv : r < v)
    (hvQ : v < Q) (hQ : ω ^ Q = Q) (hv : R 1 v (v + (θ + 1))) (h : R 1 r Q) :
    ∃ ζ, veblen θ ζ = r := by
  have hQP : IsPrincipal (· + ·) Q := by rw [← hQ]; exact isPrincipal_add_omega0_opow _
  have hθ1Q : θ + 1 < Q := by
    have hQlim : IsSuccLimit Q := by
      rw [← hQ]; exact isSuccLimit_opow_left isSuccLimit_omega0 (hr.trans (hrv.trans hvQ)).ne'
    exact hQlim.add_one_lt ((hθr.trans hrv).trans hvQ)
  exact hg_all hR h1 θ hθ0 r v Q hr hθr hrv hv (hQP hvQ hθ1Q).le h

/-- **Two points reaching one ε-number**: if `0 < r < v < Q`, `ω^Q = Q`, `r ≤₁ Q` and
`v ≤₁ Q`, then `Γ₀ ≤ r`.  So below `Γ₀`, a point reaching an ε-number `Q` above it is the
only point of `[r, Q)` that reaches `Q`. -/
theorem gamma_zero_le_of_two_reach_eps (hR : presents allowed true R) (h1 : allowed 1)
    {r v Q : Ordinal.{0}} (hr : 0 < r) (hrv : r < v) (hvQ : v < Q) (hQ : ω ^ Q = Q)
    (hv : R 1 v Q) (h : R 1 r Q) : veblen r 0 = r ∧ gamma 0 ≤ r := by
  have hQP : IsPrincipal (· + ·) Q := by rw [← hQ]; exact isPrincipal_add_omega0_opow _
  have hvr : v + r < Q := hQP hvQ (hrv.trans hvQ)
  exact gamma_zero_le_of_reach_eps_partner hR h1 hr hrv hvQ hQ
    (row1_mono hR h1 hv le_self_add hvr.le) h

/-- An ε-certified partner (`v ≤₁ v·2`) strictly between `r` and `Q` lifts the bound to `Γ₀`. -/
theorem gamma_zero_le_of_reach_eps_double (hR : presents allowed true R) (h1 : allowed 1)
    {r v Q : Ordinal.{0}} (hr : 0 < r) (hrv : r < v) (hvQ : v < Q) (hQ : ω ^ Q = Q)
    (hv : R 1 v (v + v)) (h : R 1 r Q) : veblen r 0 = r ∧ gamma 0 ≤ r :=
  gamma_zero_le_of_reach_eps_partner hR h1 hr hrv hvQ hQ
    (row1_mono hR h1 hv le_self_add ((add_le_add_iff_left v).2 hrv.le)) h

end LogicUnity.Lanes.OpusA13

#print axioms LogicUnity.Lanes.OpusA13.gamma_zero_le_of_reach_partner
#print axioms LogicUnity.Lanes.OpusA13.gamma_zero_le_of_reach_eps_partner
#print axioms LogicUnity.Lanes.OpusA13.veblen_le_of_reach_eps_partner_level
#print axioms LogicUnity.Lanes.OpusA13.gamma_zero_le_of_two_reach_eps
#print axioms LogicUnity.Lanes.OpusA13.gamma_zero_le_of_reach_eps_double
