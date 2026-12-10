import LogicUnity.Lanes.OpusC3.KindCCore

/-!
# LogicUnity.Lanes.OpusC3.KindACore

The real-arithmetic core of "a state of kind (A) is dead" in dimension 2.

Notation as in `KindCCore`; at the middle state `f₁ = 0₁ = 1₁ = 0`, `et = t₁ > 0`,
`z = 2₁ ≥ 0` free. Extra hypothesis: entry (1,2) of `fR` (`h ≤ gf`).

Mechanism. (1) If `et > 1`, the (0,1) entries of `f1`, `t0`, `t2` and `l0` force every entry
into state 1 to vanish. (2) If `et ≤ 1 < z`, the (1,2) entries of `t2`, `t1`, `f2`, `fR`
force every exit to vanish. (3) If `et, z ≤ 1`: the digit-gap sums satisfy
`G01·Q12 + Q01·G12 + (3 - z)·G02 = 0` (`gapA_identity`), all three terms are `≥ 0`, so the
(1,2) and then the (0,1) digit gaps vanish: `g = (γ, γ, (1-z)γ, γ, (1-et)γ)`,
`b = (β, β, (1-z)β, β, (1-et)β)`; then the corner chain
`l1 → f2 → tR → (f1 + t0)` gives `cf + βγ ≤ -(et - z) β (h - γ) ≤ 0` (the sign from the
(1,2) entry of `tR`).
-/

namespace LogicUnity.Lanes.OpusC3

theorem gapA_identity (b0 b1 b2 bf bt c0 c1 c2 cf ct g0 g1 g2 gf gt et z : ℝ) :
    ((b0 - bf) + (b1 - bt - b0 * et) + (b2 + bf * z - bf) + (b0 - bt - b1 * et) +
        (b1 - bf) + (b2 + bt * z - bt - b2 * et)) * (g0 + g1 + g2) +
      (b0 + b1 + b2) * ((gf - g0) + (gf - g0) + (gf - g1) + (et * g0 + gt - g1) +
        (et * g1 + gt - z * gf - g2) + (et * g2 + gt - z * gt - g2)) +
      (3 - z) * ((bf * g0 - b0 * gf) + (c1 + bf * g1 + cf - ct - b0 * gt - c0) +
        (c2 + bf * g2 - b1 * gf - c1) + (c0 + bt * g0 - b1 * gt - c1) +
        (c1 + bt * g1 + ct - cf - b2 * gf - c2) + (bt * g2 - b2 * gt)) = 0 := by
  ring

set_option maxHeartbeats 4000000 in
/-- **Kind (A), dimension 2, real core.** -/
theorem kindA_core
    (b0 b1 b2 bf bt B c0 c1 c2 cf ct g0 g1 g2 gf gt h et z A : ℝ)
    (hb0 : 0 ≤ b0) (hb1 : 0 ≤ b1) (hb2 : 0 ≤ b2) (hbf : 0 ≤ bf) (hbt : 0 ≤ bt) (hB : 0 ≤ B)
    (hcf : 0 ≤ cf) (hg0 : 0 ≤ g0) (hg1 : 0 ≤ g1) (hg2 : 0 ≤ g2) (hgf : 0 ≤ gf) (hgt : 0 ≤ gt)
    (hh : 0 ≤ h) (het : 0 < et) (hz : 0 ≤ z) (hA : 0 < A)
    (d1 : bf ≤ b0) (d2 : bt + b0 * et ≤ b1) (d3 : bf ≤ b2 + bf * z)
    (d4 : bt + b1 * et ≤ b0) (d5 : bf ≤ b1) (d6 : bt + b2 * et ≤ b2 + bt * z)
    (e1 : g0 ≤ gf) (e2 : g0 ≤ gf) (e3 : g1 ≤ gf)
    (e4 : g1 ≤ et * g0 + gt) (e5 : z * gf + g2 ≤ et * g1 + gt) (e6 : z * gt + g2 ≤ et * g2 + gt)
    (z1 : b0 * gf ≤ bf * g0) (z2 : ct + b0 * gt + c0 ≤ c1 + bf * g1 + cf)
    (z3 : b1 * gf + c1 ≤ c2 + bf * g2) (z4 : b1 * gt + c1 ≤ c0 + bt * g0)
    (z5 : cf + b2 * gf + c2 ≤ c1 + bt * g1 + ct) (z6 : b2 * gt ≤ bt * g2)
    (l0a : A * bt + B * et ≤ A * b0)
    (l1c : A * (2 * cf + bf * gf) + B * gf ≤ A * c1 + B * g1)
    (fRb : h ≤ gf)
    (tRb : z * h + g2 ≤ et * h + gt)
    (tRc : b2 * h + c2 ≤ bt * h + ct)
    (hreach : 0 < b0 + b1 + b2 + bf + bt + B)
    (hco : 0 < g0 + g1 + g2 + gf + gt + h) : False := by
  -- reachability gives a positive ternary entry
  have hQ : 0 < b0 + b1 + b2 := by
    by_contra hq
    push Not at hq
    have e0 : b0 = 0 := by linarith
    have e1' : b1 = 0 := by linarith
    have e2' : b2 = 0 := by linarith
    subst e0 e1' e2'
    have : bt = 0 := by linarith
    have : bf = 0 := by linarith
    subst_vars
    have : B * et ≤ 0 := by linarith
    have : B = 0 := zero_of_mul_nonpos hB het this
    linarith
  -- (1) et ≤ 1
  have het1 : et ≤ 1 := by
    by_contra hc
    push Not at hc
    have h1 : et * b1 ≤ b0 := by linarith only [d4, hbt]
    have h2 : et * b0 ≤ b1 := by linarith only [d2, hbt]
    have h3 : et * (et * b1) ≤ et * b0 := mul_le_mul_of_nonneg_left h1 het.le
    have hb1' : b1 = 0 := by
      have : b1 * (et * et - 1) ≤ 0 := by linarith only [h3, h2]
      exact zero_of_mul_nonpos hb1 (by nlinarith) this
    have hb0' : b0 = 0 := by
      have : b0 * et ≤ 0 := by linarith only [h2, hb1']
      exact zero_of_mul_nonpos hb0 het this
    have hbt' : bt = 0 := by linarith only [d2, hb0', hb1', hbt, mul_nonneg hb0 het.le]
    have hb2' : b2 = 0 := by
      have : b2 * (et - 1) ≤ 0 := by rw [hbt'] at d6; linarith only [d6]
      exact zero_of_mul_nonpos hb2 (by linarith only [hc]) this
    linarith only [hQ, hb0', hb1', hb2']
  -- (2) z ≤ 1
  have hz1 : z ≤ 1 := by
    by_contra hc
    push Not at hc
    have hm : (et - 1) * g2 ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by linarith only [het1]) hg2
    have hgt' : gt = 0 := by
      have : gt * (z - 1) ≤ 0 := by linarith only [e6, hm]
      exact zero_of_mul_nonpos hgt (by linarith only [hc]) this
    have hm2 : et * g1 ≤ g1 := mul_le_of_le_one_left hg1 het1
    have hgf' : gf = 0 := by
      have : gf * (z - 1) ≤ 0 := by linarith only [e5, hgt', hm2, e3, hg2]
      exact zero_of_mul_nonpos hgf (by linarith only [hc]) this
    have hg2' : g2 = 0 := by
      rw [hgf', hgt', mul_zero, zero_add, add_zero] at e5
      linarith only [e5, hm2, e3, hg2, hgf']
    linarith only [hco, hgt', hgf', hg2', e1, e3, fRb]
  -- (3) the gap identity
  have iden := gapA_identity b0 b1 b2 bf bt c0 c1 c2 cf ct g0 g1 g2 gf gt et z
  obtain ⟨SD, hSD⟩ : ∃ x : ℝ, x = ((b0 - bf) + (b1 - bt - b0 * et) + (b2 + bf * z - bf) +
      (b0 - bt - b1 * et) + (b1 - bf) + (b2 + bt * z - bt - b2 * et)) := ⟨_, rfl⟩
  rw [← hSD] at iden
  obtain ⟨SE, hSE⟩ : ∃ x : ℝ, x = ((gf - g0) + (gf - g0) + (gf - g1) + (et * g0 + gt - g1) +
        (et * g1 + gt - z * gf - g2) + (et * g2 + gt - z * gt - g2)) := ⟨_, rfl⟩
  rw [← hSE] at iden
  obtain ⟨SZ, hSZ⟩ : ∃ x : ℝ, x = ((bf * g0 - b0 * gf) + (c1 + bf * g1 + cf - ct - b0 * gt - c0) +
        (c2 + bf * g2 - b1 * gf - c1) + (c0 + bt * g0 - b1 * gt - c1) +
        (c1 + bt * g1 + ct - cf - b2 * gf - c2) + (bt * g2 - b2 * gt)) := ⟨_, rfl⟩
  rw [← hSZ] at iden
  have hSD0 : 0 ≤ SD := by rw [hSD]; linarith only [d1, d2, d3, d4, d5, d6]
  have hSE0 : 0 ≤ SE := by rw [hSE]; linarith only [e1, e2, e3, e4, e5, e6]
  have hSZ0 : 0 ≤ SZ := by rw [hSZ]; linarith only [z1, z2, z3, z4, z5, z6]
  have t1 : 0 ≤ SD * (g0 + g1 + g2) := mul_nonneg hSD0 (by linarith only [hg0, hg1, hg2])
  have t2 : 0 ≤ (b0 + b1 + b2) * SE := mul_nonneg hQ.le hSE0
  have t3 : 0 ≤ (3 - z) * SZ := mul_nonneg (by linarith only [hz1]) hSZ0
  have hSE' : SE = 0 := by
    by_contra hne'
    have := mul_pos hQ (lt_of_le_of_ne hSE0 (Ne.symm hne'))
    linarith only [this, t1, t3, iden]
  have hSEz := hSE'
  rw [hSE] at hSE'
  have r1 : gf - g0 = 0 := by linarith only [hSE', e1, e2, e3, e4, e5, e6]
  have r3 : gf - g1 = 0 := by linarith only [hSE', e1, e2, e3, e4, e5, e6]
  have r4 : et * g0 + gt - g1 = 0 := by linarith only [hSE', e1, e2, e3, e4, e5, e6]
  have r5 : et * g1 + gt - z * gf - g2 = 0 := by linarith only [hSE', e1, e2, e3, e4, e5, e6]
  have eg0 : g0 = gf := by linarith only [r1]
  have eg1 : g1 = gf := by linarith only [r3]
  subst g0 g1
  have egt : gt = (1 - et) * gf := by linear_combination r4
  subst gt
  have eg2 : g2 = (1 - z) * gf := by linear_combination -r5
  subst g2
  have hγ : 0 < gf := by
    rcases hgf.lt_or_eq with hg | hg
    · exact hg
    · rw [← hg] at hco fRb
      have : h = 0 := le_antisymm fRb hh
      rw [this] at hco
      linarith only [hco]
  -- (0,1) gaps vanish
  have hSD' : SD = 0 := by
    by_contra hne'
    have hq12 : 0 < gf + gf + (1 - z) * gf := by nlinarith
    have := mul_pos (lt_of_le_of_ne hSD0 (Ne.symm hne')) hq12
    rw [hSEz, mul_zero, add_zero] at iden
    linarith only [this, t3, iden]
  rw [hSD] at hSD'
  have q1 : b0 - bf = 0 := by linarith only [hSD', d1, d2, d3, d4, d5, d6]
  have q5 : b1 - bf = 0 := by linarith only [hSD', d1, d2, d3, d4, d5, d6]
  have q2 : b1 - bt - b0 * et = 0 := by linarith only [hSD', d1, d2, d3, d4, d5, d6]
  have q3 : b2 + bf * z - bf = 0 := by linarith only [hSD', d1, d2, d3, d4, d5, d6]
  have ebf : bf = b0 := by linarith only [q1]
  have eb1 : b1 = b0 := by linarith only [q1, q5]
  subst bf b1
  have ebt : bt = (1 - et) * b0 := by linear_combination -q2
  have eb2 : b2 = (1 - z) * b0 := by linear_combination q3
  subst bt b2
  have hβ : 0 < b0 := by
    rcases hb0.lt_or_eq with hb | hb
    · exact hb
    · rw [← hb] at hQ; simp at hQ
  have l1' : 2 * cf + b0 * gf ≤ c1 := by
    have : A * (2 * cf + b0 * gf) ≤ A * c1 := by linarith only [l1c]
    exact le_of_mul_le_mul_left this hA
  have key : 0 ≤ (et - z) * (h - gf) := by linarith only [tRb]
  have k2 := mul_nonneg hβ.le key
  have k3 := mul_pos hβ hγ
  linarith only [z2, z4, z3, l1', tRc, k2, k3, hcf]

end LogicUnity.Lanes.OpusC3

#print axioms LogicUnity.Lanes.OpusC3.kindA_core
