import Mathlib.Tactic

/-!
# LogicUnity.Lanes.OpusC3.KindCCore

The real-arithmetic core of "a state of kind (C) is dead" in dimension 2.

Variables (dimension 2, states 0 < 1 < 2, the middle state 1 of kind (C), first entries 1,
markers normalized):
`bσ = σ(0,1)`, `cσ = σ(0,2)`, `gσ = σ(1,2)` for σ ∈ {0,1,2,f,t}; `ef = f(1,1)`, `et = t(1,1)`
(the ternary entries at (1,1) are 0); `A = ◁(0,0)`, `B = ◁(0,1)`; `h = ▷(1,2)`.
The hypotheses are the entries (0,1), (1,2), (0,2) of the six digit rules, the entries
(0,1), (0,2) of `l0`, (0,2) of `l1`, (1,2), (0,2) of `tR`.

Mechanism: the sums of the digit-rule gaps at (0,1), (1,2), (0,2) are
`SD = (2 - ef - et) Q01 - 3 P01`, `SE = (ef + et - 2) Q12 + 3 P12`, `SZ = P01 Q12 - Q01 P12`
and satisfy `SD·Q12 + Q01·SE + 3·SZ = 0` (`gap_identity`). With `Q01 > 0` (reachability):
either `SD > 0`, which forces every digit exit from state 1 to vanish, and then `tR`, `l0` at
the corner kill the entry; or `SD = 0`, which forces all digit gaps at (0,1), (1,2) to vanish
(the entry and exit vectors are "collinear": `b0 = b1 = b2`, `g0 = g1 = g2`), and then the
corner combination `l1 + 2A·f1 + 2A·tR + 2A·f2 + A·t0` gives `A c0 + A β (γ + 2 et (h - γ)) ≤ 0`.
-/

namespace LogicUnity.Lanes.OpusC3

theorem gap_identity (b0 b1 b2 bf bt c0 c1 c2 cf ct g0 g1 g2 gf gt ef et : ℝ) :
    ((b0 - bf - b0 * ef) + (b1 - bt - b0 * et) + (b2 - bf - b1 * ef) + (b0 - bt - b1 * et) +
        (b1 - bf - b2 * ef) + (b2 - bt - b2 * et)) * (g0 + g1 + g2) +
      (b0 + b1 + b2) * ((ef * g0 + gf - g0) + (ef * g1 + gf - g0) + (ef * g2 + gf - g1) +
        (et * g0 + gt - g1) + (et * g1 + gt - g2) + (et * g2 + gt - g2)) +
      3 * ((bf * g0 - b0 * gf) + (c1 + bf * g1 + cf - ct - b0 * gt - c0) +
        (c2 + bf * g2 - b1 * gf - c1) + (c0 + bt * g0 - b1 * gt - c1) +
        (c1 + bt * g1 + ct - cf - b2 * gf - c2) + (bt * g2 - b2 * gt)) = 0 := by
  ring

theorem zero_of_mul_nonpos {x e : ℝ} (hx : 0 ≤ x) (he : 0 < e) (h : x * e ≤ 0) : x = 0 := by
  by_contra hc
  have := mul_pos (lt_of_le_of_ne hx (Ne.symm hc)) he
  linarith

set_option maxHeartbeats 4000000 in
/-- **Kind (C), dimension 2, real core.** -/
theorem kindC_core
    (b0 b1 b2 bf bt B c0 c1 c2 cf ct g0 g1 g2 gf gt h ef et A : ℝ)
    (hb0 : 0 ≤ b0) (hb1 : 0 ≤ b1) (hb2 : 0 ≤ b2) (hbf : 0 ≤ bf) (hbt : 0 ≤ bt) (hB : 0 ≤ B)
    (hc0 : 0 ≤ c0) (hg0 : 0 ≤ g0) (hg1 : 0 ≤ g1) (hg2 : 0 ≤ g2) (hgf : 0 ≤ gf) (hgt : 0 ≤ gt)
    (hh : 0 ≤ h) (hef : 0 < ef) (het : 0 < et) (hne : ef ≠ et) (hA : 0 < A)
    (d1 : bf + b0 * ef ≤ b0) (d2 : bt + b0 * et ≤ b1) (d3 : bf + b1 * ef ≤ b2)
    (d4 : bt + b1 * et ≤ b0) (d5 : bf + b2 * ef ≤ b1) (d6 : bt + b2 * et ≤ b2)
    (e1 : g0 ≤ ef * g0 + gf) (e2 : g0 ≤ ef * g1 + gf) (e3 : g1 ≤ ef * g2 + gf)
    (e4 : g1 ≤ et * g0 + gt) (e5 : g2 ≤ et * g1 + gt) (e6 : g2 ≤ et * g2 + gt)
    (z1 : b0 * gf ≤ bf * g0) (z2 : ct + b0 * gt + c0 ≤ c1 + bf * g1 + cf)
    (z3 : b1 * gf + c1 ≤ c2 + bf * g2) (z4 : b1 * gt + c1 ≤ c0 + bt * g0)
    (z5 : cf + b2 * gf + c2 ≤ c1 + bt * g1 + ct) (z6 : b2 * gt ≤ bt * g2)
    (l0a : A * bt + B * et ≤ A * b0)
    (l0c : A * ct + B * gt ≤ A * c0 + B * g0)
    (l1c : A * (2 * cf + bf * gf) + B * (ef * gf + gf) ≤ A * c1 + B * g1)
    (tRb : g2 ≤ et * h + gt)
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
    have : bt = 0 := by nlinarith
    have : bf = 0 := by nlinarith
    subst_vars
    have : B * et ≤ 0 := by linarith
    have : B = 0 := by
      by_contra hB0
      have := mul_pos (lt_of_le_of_ne hB (Ne.symm hB0)) het
      linarith
    linarith
  have iden := gap_identity b0 b1 b2 bf bt c0 c1 c2 cf ct g0 g1 g2 gf gt ef et
  obtain ⟨SD, hSD⟩ : ∃ x : ℝ, x = ((b0 - bf - b0 * ef) + (b1 - bt - b0 * et) + (b2 - bf - b1 * ef) + (b0 - bt - b1 * et) +
        (b1 - bf - b2 * ef) + (b2 - bt - b2 * et)) := ⟨_, rfl⟩
  rw [← hSD] at iden
  obtain ⟨SE, hSE⟩ : ∃ x : ℝ, x = ((ef * g0 + gf - g0) + (ef * g1 + gf - g0) + (ef * g2 + gf - g1) +
        (et * g0 + gt - g1) + (et * g1 + gt - g2) + (et * g2 + gt - g2)) := ⟨_, rfl⟩
  rw [← hSE] at iden
  obtain ⟨SZ, hSZ⟩ : ∃ x : ℝ, x = ((bf * g0 - b0 * gf) + (c1 + bf * g1 + cf - ct - b0 * gt - c0) +
        (c2 + bf * g2 - b1 * gf - c1) + (c0 + bt * g0 - b1 * gt - c1) +
        (c1 + bt * g1 + ct - cf - b2 * gf - c2) + (bt * g2 - b2 * gt)) := ⟨_, rfl⟩
  rw [← hSZ] at iden
  have hSD0 : 0 ≤ SD := by rw [hSD]; linarith
  have hSE0 : 0 ≤ SE := by rw [hSE]; linarith
  have hSZ0 : 0 ≤ SZ := by rw [hSZ]; linarith
  rcases hSD0.lt_or_eq with hpos | hzero
  · ---------------- SD > 0: no digit exit
    have hQ12 : SD * (g0 + g1 + g2) ≤ 0 := by linarith [mul_nonneg hQ.le hSE0]
    have hg012 : g0 + g1 + g2 = 0 := by
      by_contra hne'
      have : 0 < g0 + g1 + g2 := lt_of_le_of_ne (by linarith) (Ne.symm hne')
      linarith [mul_pos hpos this]
    have eg0 : g0 = 0 := by linarith
    have eg1 : g1 = 0 := by linarith
    have eg2 : g2 = 0 := by linarith
    subst eg0 eg1 eg2
    have hP12 : (b0 + b1 + b2) * (gf + gt) ≤ 0 := by
      have : SZ = -((b0 + b1 + b2) * (gf + gt)) := by rw [hSZ]; ring
      linarith
    have hgft : gf + gt = 0 := by
      by_contra hne'
      have : 0 < gf + gt := lt_of_le_of_ne (by linarith) (Ne.symm hne')
      linarith [mul_pos hQ this]
    have egf : gf = 0 := by linarith
    have egt : gt = 0 := by linarith
    subst gf gt
    have hhp : 0 < h := by linarith
    have hct : ct ≤ c0 := by
      have : A * ct ≤ A * c0 := by linarith
      exact le_of_mul_le_mul_left this hA
    have hb2t : b2 * h ≤ bt * h := by linarith
    have hb2t' : b2 ≤ bt := le_of_mul_le_mul_right hb2t hhp
    have eb2 : b2 = 0 := zero_of_mul_nonpos hb2 het (by linarith)
    rw [eb2] at d6 d3 hQ
    have ebt : bt = 0 := by linarith
    rw [ebt] at d2
    have eb1 : b1 = 0 := zero_of_mul_nonpos hb1 hef (by linarith)
    rw [eb1] at d2 hQ
    have eb0 : b0 = 0 := zero_of_mul_nonpos hb0 het (by linarith)
    rw [eb0] at hQ
    linarith
  · ---------------- SD = 0: collinearity
    have hz : SD = 0 := hzero.symm
    have q1 : b0 - bf - b0 * ef = 0 := by rw [hSD] at hz; linarith
    have q2 : b1 - bt - b0 * et = 0 := by rw [hSD] at hz; linarith
    have q3 : b2 - bf - b1 * ef = 0 := by rw [hSD] at hz; linarith
    have q4 : b0 - bt - b1 * et = 0 := by rw [hSD] at hz; linarith
    have q5 : b1 - bf - b2 * ef = 0 := by rw [hSD] at hz; linarith
    have hb10 : (b1 - b0) * (1 + et) = 0 := by linear_combination q2 - q4
    have hb21 : (b2 - b1) * (1 + ef) = 0 := by linear_combination q3 - q5
    have eb1 : b1 = b0 := by
      rcases mul_eq_zero.1 hb10 with h' | h'
      · linarith
      · linarith
    have eb2 : b2 = b1 := by
      rcases mul_eq_zero.1 hb21 with h' | h'
      · linarith
      · linarith
    rw [eb1] at eb2
    subst b1 b2
    have hβ : 0 < b0 := by linarith
    have ebf : bf = (1 - ef) * b0 := by linear_combination -q1
    have ebt : bt = (1 - et) * b0 := by linear_combination -q2
    subst bf bt
    have hef1 : ef ≤ 1 := by
      by_contra hc; push Not at hc
      have : (1 - ef) * b0 < 0 := mul_neg_of_neg_of_pos (by linarith only [hc]) hβ
      exact absurd hbf (not_le.mpr this)
    have het1 : et ≤ 1 := by
      by_contra hc; push Not at hc
      have : (1 - et) * b0 < 0 := mul_neg_of_neg_of_pos (by linarith only [hc]) hβ
      exact absurd hbt (not_le.mpr this)
    have hprod : ef * et < 1 := by
      rcases lt_or_eq_of_le hef1 with h1 | h1
      · have : ef * et ≤ ef := mul_le_of_le_one_right hef.le het1
        linarith only [this, h1]
      · rcases lt_or_eq_of_le het1 with h2 | h2
        · rw [h1]; linarith only [h2]
        · exact absurd (h1.trans h2.symm) hne
    -- SE = 0
    have h3 : (b0 + b0 + b0) * SE + 3 * SZ = 0 := by
      rw [hz] at iden; linarith only [iden]
    have hSE' : SE = 0 := by
      by_contra hne'
      have : 0 < SE := lt_of_le_of_ne hSE0 (Ne.symm hne')
      have := mul_pos (show (0:ℝ) < b0 + b0 + b0 by linarith only [hβ]) this
      linarith only [this, h3, hSZ0]
    rw [hSE] at hSE'
    have r1 : ef * g0 + gf - g0 = 0 := by linarith only [hSE', e1, e2, e3, e4, e5, e6]
    have r2 : ef * g1 + gf - g0 = 0 := by linarith only [hSE', e1, e2, e3, e4, e5, e6]
    have r3 : ef * g2 + gf - g1 = 0 := by linarith only [hSE', e1, e2, e3, e4, e5, e6]
    have r4 : et * g0 + gt - g1 = 0 := by linarith only [hSE', e1, e2, e3, e4, e5, e6]
    have r5 : et * g1 + gt - g2 = 0 := by linarith only [hSE', e1, e2, e3, e4, e5, e6]
    have r6 : et * g2 + gt - g2 = 0 := by linarith only [hSE', e1, e2, e3, e4, e5, e6]
    have hg01 : (g0 - g1) * (1 - ef * et) = 0 := by
      linear_combination (-1 : ℝ) * (r2 - r3) - ef * (r4 - r5)
    have eg1 : g1 = g0 := by
      rcases mul_eq_zero.1 hg01 with h' | h'
      · linarith only [h']
      · linarith only [h', hprod]
    have eg2 : g2 = g0 := by
      have : g1 - g2 = et * (g0 - g1) := by linear_combination r5 - r4
      rw [eg1, sub_self, mul_zero] at this; linarith only [this]
    subst g1 g2
    have egf : gf = (1 - ef) * g0 := by linear_combination r1
    have egt : gt = (1 - et) * g0 := by linear_combination r6
    subst gf gt
    -- markers
    have hBA : B ≤ A * b0 := by
      have : et * B ≤ et * (A * b0) := by linarith only [l0a]
      exact le_of_mul_le_mul_left this het
    have hhg : g0 ≤ h := by
      have : et * g0 ≤ et * h := by linarith only [tRb]
      exact le_of_mul_le_mul_left this het
    -- the corner combination l1 + 2A f1 + 2A tR + 2A f2 + A t0
    have m2 := mul_le_mul_of_nonneg_left z2 hA.le
    have m3 := mul_le_mul_of_nonneg_left z3 hA.le
    have m4 := mul_le_mul_of_nonneg_left z4 hA.le
    have mR := mul_le_mul_of_nonneg_left tRc hA.le
    have key : A * c0 + (A * b0 * g0 * (1 - ef) ^ 2 - B * ef ^ 2 * g0 +
        2 * A * b0 * g0 * (ef - et) + 2 * A * b0 * h * et) ≤ 0 := by
      linarith only [l1c, m2, m3, m4, mR]
    have hBg : B * ef ^ 2 * g0 ≤ A * b0 * ef ^ 2 * g0 :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hBA (sq_nonneg ef)) hg0
    have hAc : 0 ≤ A * c0 := mul_nonneg hA.le hc0
    have key2 : A * b0 * (g0 + 2 * et * (h - g0)) ≤ 0 := by
      linarith only [key, hBg, hAc]
    have hAb : 0 < A * b0 := mul_pos hA hβ
    have hpos2 : 0 < g0 + 2 * et * (h - g0) := by
      have hx : 0 ≤ et * (h - g0) := mul_nonneg het.le (sub_nonneg.2 hhg)
      rcases hg0.lt_or_eq with hg | hg
      · linarith only [hx, hg]
      · rw [← hg] at hco
        have hh' : 0 < h := by linarith only [hco]
        have := mul_pos het hh'
        rw [← hg]; linarith only [this]
    have := mul_pos hAb hpos2
    linarith only [this, key2]

end LogicUnity.Lanes.OpusC3

#print axioms LogicUnity.Lanes.OpusC3.kindC_core
