import LogicUnity.CrossRepo.RealizeTapePointwiseGeometric
import LogicUnity.CrossRepo.RealizeCompletionRaisedNecessary
import LogicUnity.CrossRepo.GeminiWitnessForwardFirstCase

/-!
# WITNESSES (F): Two-Step Scale Exclusion Closing `4d ≤ n < 8d`

This module proves a two-step `Scale.motion` + `growth_across` lower bound on transported
dyadic triples and uses it to close the **entire** `4d ≤ n < 8d` band of the raised family
whenever the preceding dyadic fork `Fork q (d/2) (2*d)` holds, and unconditionally for
`d = 4` (`16 ≤ n < 32`, all aligned `q`).

## Main results

1. `two_step_scale_bound`: If `d = 2^k`, `0 < c ≤ d`, `4 * d ∣ q`, `2^(q + 4*d) < z`, and
   `Triple (2^(q + c)) (2^(q + 4*d)) z`, then `2^(q + (20*d - 4*c)) ≤ z`.
2. `adjacent_fork_triple_bound`: If `d = 2^k`, `4 * d ∣ q`, `Fork q d (4*d)`, and
   `Triple (2^(q + 2*d)) (2^(q + 4*d)) z` with `2^(q + 4*d) < z`, then
   `2^(q + 8 * (2*d)) ≤ z`.
3. `no_fork_below_eight_of_lower_fork` & `every_below_eight_of_lower_fork`:
   `Fork q d (4*d)` unconditionally excludes `Fork q (2*d) n` for ALL `n < 8 * (2*d)` and
   (under `Leveled`) gives `Every H q (2*d) n` for the entire `n < 8 * (2*d)` band.
4. `consecutive_every_band`: Under `Leveled`, for any `d = 2^k` and `Range q d (4*d)`,
   either `Every H q d (4*d)` holds, or `Every H q (2*d) n` holds for ALL `n < 8 * (2*d)`
   with `Range q (2*d) n`.
5. `triple_16_256_ge_pow32`: Every `Triple 16 256 z` (`256 < z`) satisfies `2^32 ≤ z`
   (in particular giving a short proof of `¬ Triple 16 256 65536`).
6. `d4_triple_ge_32`, `no_fork_d4_lt_32`, `firstFork_d4_ge_32`, `every_d4_lt_32`:
   Unconditionally for every `q` with `8 ∣ q`, every `Triple (2^(q+4)) (2^(q+8)) z`
   (`2^(q+8) < z`) satisfies `2^(q + 32) ≤ z`, `¬ Fork q 4 n` holds for ALL `n < 32`,
   `FirstFork q 4 z₀ → 2^(q + 32) ≤ z₀`, and under `Leveled`, `Every H q 4 n` holds for
   EVERY `Range q 4 n` with `n < 32` (closing `n = 16, 17, ..., 31` for all `q`).
-/

namespace LogicUnity.CrossRepo.GeminiWitnessForwardFiveD

open LogicUnity.TrackA LaverFBridge AppFiniteCriticalAction AppDyadicCritical
open RealizeTapePointwise
open RealizeCompletion RealizeCompletion.Raised
open GeminiWitnessForwardBand GeminiWitnessForwardFirstCase

section TwoStepBound

/-- Two-step `Scale.motion` + `growth_across` lower bound:
if `d = 2^k`, `0 < c ≤ d`, `4 * d ∣ q`, and `Triple (2^(q + c)) (2^(q + 4*d)) z`
with `2^(q + 4*d) < z`, then `2^(q + (20*d - 4*c)) ≤ z`. -/
theorem two_step_scale_bound {q c k z : ℕ}
    (hc0 : 0 < c) (hcd : c ≤ 2 ^ k) (hdvd : 4 * 2 ^ k ∣ q)
    (hz : 2 ^ (q + 4 * 2 ^ k) < z)
    (htr : Triple (2 ^ (q + c)) (2 ^ (q + 4 * 2 ^ k)) z) :
    2 ^ (q + (20 * 2 ^ k - 4 * c)) ≤ z := by
  let d := 2 ^ k
  have hd_pos : 0 < d := Nat.two_pow_pos k
  let N := z + 1
  have hzN : z < N := Nat.lt_succ_self z
  have hlt1 : 2 ^ (q + c) < 2 ^ (q + 4 * d) := pow_lt (by omega)
  obtain ⟨f, hsig, hf1, hf2⟩ :=
    (triple_iff (hlt1.trans (hz.trans hzN)) (hz.trans hzN) hzN).mp htr
  have hf0 : actN N f 0 = 0 := actN_fix ((Nat.two_pow_pos _).trans_eq hsig.symm)
  have hfq : actN N f (2 ^ q) = 2 ^ q := actN_fix ((pow_lt (by omega)).trans_eq hsig.symm)
  have hfv : actN N f (2 ^ (q + 4 * d)) < N := hf2.trans_lt hzN

  -- Step 1: Scale q (2^(k+1)) = Scale q (2*d) boosts actN N f (2^(q + 2*d)) to ≥ 2^(q + 10*d - 2*c)
  have hdvd1 : 2 ^ (k + 1) ∣ q := by
    have h4 : 2 ^ (k + 1) ∣ 4 * 2 ^ k := ⟨2, by rw [pow_succ]; ring⟩
    exact h4.trans hdvd
  have hb1 : 2 ^ (q + 2 ^ (k + 1)) < N := by
    have hpow : 2 ^ (q + 2 ^ (k + 1)) < 2 ^ (q + 4 * d) :=
      pow_lt (by change q + 2 ^ (k + 1) < q + 4 * 2 ^ k; rw [pow_succ]; omega)
    exact hpow.trans (hz.trans hzN)
  obtain ⟨g₁, hg₁_sig, hg₁_act⟩ := (Scale.divides hdvd1).motion hb1
  have hF₁_0 : actN N (.dot f g₁) 0 = 0 :=
    actN_fix (by rw [sigN_app, hg₁_sig, hfq]; exact Nat.two_pow_pos _)
  have hfd_ge : 2 ^ (q + 4 * d + (d - c)) ≤ actN N f (2 ^ (q + d)) := by
    have h := growth_across hf0 (show q + c ≤ q + d by omega) hf1.ge
      ((actN_mono N f (pow_le (show q + d ≤ q + 4 * d by omega))).trans_lt hfv)
    rwa [show q + d - (q + c) = d - c by omega] at h
  have hF₁_q : actN N (.dot f g₁) (2 ^ q) = actN N f (2 ^ (q + d)) := by
    have h := actN_app N f g₁ (2 ^ q)
    rw [hfq, hg₁_act q le_rfl (by omega)] at h
    exact h
  have hF₁_4d : actN N (.dot f g₁) (2 ^ (q + 4 * d)) = actN N f (2 ^ (q + c + d)) := by
    have h := actN_app N f g₁ (2 ^ (q + c))
    rw [hf1, hg₁_act (q + c) (by omega) (by omega)] at h
    exact h
  have hF₁_4d_lt : actN N (.dot f g₁) (2 ^ (q + 4 * d)) < N := by
    rw [hF₁_4d]
    exact (actN_mono N f (pow_le (show q + c + d ≤ q + 4 * d by omega))).trans_lt hfv
  have hf_cd_ge : 2 ^ (q + 4 * d + (d - c) + 4 * d) ≤ actN N f (2 ^ (q + c + d)) := by
    have h := growth_across hF₁_0 (show q ≤ q + 4 * d by omega) (hfd_ge.trans_eq hF₁_q.symm) hF₁_4d_lt
    rw [show q + 4 * d - q = 4 * d by omega, hF₁_4d] at h
    exact h
  have hf_2d_ge : 2 ^ (q + (10 * d - 2 * c)) ≤ actN N f (2 ^ (q + 2 * d)) := by
    have h := growth_across hf0 (show q + c + d ≤ q + 2 * d by omega) hf_cd_ge
      ((actN_mono N f (pow_le (show q + 2 * d ≤ q + 4 * d by omega))).trans_lt hfv)
    have hexp : q + 4 * d + (d - c) + 4 * d + (q + 2 * d - (q + c + d)) = q + (10 * d - 2 * c) := by
      omega
    rwa [hexp] at h

  -- Step 2: Scale q (2^(k+2)) = Scale q (4*d) boosts z = actN N f (2^(q + 4*d)) to ≥ 2^(q + 20*d - 4*c)
  have hdvd2 : 2 ^ (k + 2) ∣ q := by
    have h4 : 2 ^ (k + 2) = 4 * 2 ^ k := by rw [pow_succ, pow_succ]; ring
    rwa [h4]
  have h2k1 : 2 ^ (k + 1) = 2 * d := by rw [pow_succ]; ring
  have h2k2 : 2 ^ (k + 2) = 4 * d := by rw [pow_succ, pow_succ]; ring
  have hb2 : 2 ^ (q + 2 ^ (k + 2)) < N := by
    rw [h2k2]; exact hz.trans hzN
  obtain ⟨g₂, hg₂_sig, hg₂_act⟩ := (Scale.divides hdvd2).motion hb2
  have hF₂_0 : actN N (.dot f g₂) 0 = 0 :=
    actN_fix (by rw [sigN_app, hg₂_sig, hfq]; exact Nat.two_pow_pos _)
  have hF₂_q : actN N (.dot f g₂) (2 ^ q) = actN N f (2 ^ (q + 2 * d)) := by
    have h := actN_app N f g₂ (2 ^ q)
    rw [hfq, hg₂_act q le_rfl (by omega), h2k1] at h
    exact h
  have hF₂_top : actN N (.dot f g₂) (actN N f (2 ^ (q + 2 * d))) = z := by
    have h := actN_app N f g₂ (2 ^ (q + 2 * d))
    rw [hg₂_act (q + 2 * d) (by omega) (by rw [h2k1]), h2k1,
      show q + 2 * d + 2 * d = q + 4 * d by omega, hf2] at h
    exact h
  have hF₂_mid_le : actN N (.dot f g₂) (2 ^ (q + (10 * d - 2 * c))) ≤ z :=
    (actN_mono N (.dot f g₂) hf_2d_ge).trans_eq hF₂_top
  have hfinal := growth_across hF₂_0 (show q ≤ q + (10 * d - 2 * c) by omega)
    (hf_2d_ge.trans_eq hF₂_q.symm) (hF₂_mid_le.trans_lt hzN)
  have hexp2 : q + (10 * d - 2 * c) + (q + (10 * d - 2 * c) - q) = q + (20 * d - 4 * c) := by
    omega
  rw [hexp2] at hfinal
  exact hfinal.trans hF₂_mid_le

/-- Transporting a lower critical source `Triple (2^(q + c)) (2^(q + 2*d)) (2^(q + 4*d))`
by a witness of `Triple (2^(q + 2*d)) (2^(q + 4*d)) z` yields `2^(q + (20*d - 4*c)) ≤ z`. -/
theorem transport_lower_source_bound {q c k z : ℕ}
    (hc0 : 0 < c) (hcd : c ≤ 2 ^ k) (hdvd : 4 * 2 ^ k ∣ q)
    (hlow : Triple (2 ^ (q + c)) (2 ^ (q + 2 * 2 ^ k)) (2 ^ (q + 4 * 2 ^ k)))
    (hz : 2 ^ (q + 4 * 2 ^ k) < z)
    (hhi : Triple (2 ^ (q + 2 * 2 ^ k)) (2 ^ (q + 4 * 2 ^ k)) z) :
    2 ^ (q + (20 * 2 ^ k - 4 * c)) ≤ z := by
  let d := 2 ^ k
  have hd_pos : 0 < d := Nat.two_pow_pos k
  let N := z + 1
  have hzN : z < N := Nat.lt_succ_self z
  have hlt2 : 2 ^ (q + 2 * d) < 2 ^ (q + 4 * d) := pow_lt (by omega)
  obtain ⟨u, husig, hu1, hu2⟩ :=
    (triple_iff (hlt2.trans (hz.trans hzN)) (hz.trans hzN) hzN).mp hhi
  have huc : actN N u (2 ^ (q + c)) = 2 ^ (q + c) :=
    actN_fix ((pow_lt (by omega)).trans_eq husig.symm)
  have htr := hlow.transport (pow_lt (by omega)) hlt2 (hz.trans hzN) (hu2.trans_lt hzN)
  rw [huc, hu1, hu2] at htr
  exact two_step_scale_bound hc0 hcd hdvd hz htr

/-- If `d = 2^k`, `4 * d ∣ q`, and the lower fork `Fork q d (4*d)` holds, then every
`Triple (2^(q + 2*d)) (2^(q + 4*d)) z` with `2^(q + 4*d) < z` satisfies
`2^(q + 8 * (2*d)) ≤ z`. -/
theorem adjacent_fork_triple_bound {q d z : ℕ}
    (hpow : ∃ k : ℕ, d = 2 ^ k) (hdvd : 4 * d ∣ q)
    (hlow : Fork q d (4 * d))
    (hz : 2 ^ (q + 4 * d) < z)
    (hhi : Triple (2 ^ (q + 2 * d)) (2 ^ (q + 4 * d)) z) :
    2 ^ (q + 8 * (2 * d)) ≤ z := by
  obtain ⟨k, rfl⟩ := hpow
  have hlow' : Triple (2 ^ (q + 2 ^ k)) (2 ^ (q + 2 * 2 ^ k)) (2 ^ (q + 4 * 2 ^ k)) := by
    simpa [Fork, two_mul] using hlow
  have h := transport_lower_source_bound (Nat.two_pow_pos k) le_rfl hdvd hlow' hz hhi
  have hexp : 20 * 2 ^ k - 4 * 2 ^ k = 8 * (2 * 2 ^ k) := by omega
  rwa [hexp] at h

/-- Any `Triple a b c` with `a < b` forces `b < c`. -/
private theorem triple_lt_right {a b c : ℕ} (h : Triple a b c) (hab : a < b) : b < c := by
  let N := max b c + 1
  have haN : a < N := lt_of_lt_of_le hab (Nat.lt_succ_of_le (le_max_left b c)).le
  have hbN : b < N := Nat.lt_succ_of_le (le_max_left b c)
  have hcN : c < N := Nat.lt_succ_of_le (le_max_right b c)
  obtain ⟨f, _, hf1, hf2⟩ := (triple_iff haN hbN hcN).mp h
  have hst := actN_strict_active (a := f) hab (hf1.trans_lt hbN)
  omega

/-- If `d = 2^k`, `4 * d ∣ q`, and `Fork q d (4*d)` holds, then `¬ Fork q (2*d) n`
for EVERY `n < 8 * (2*d)`. -/
theorem no_fork_below_eight_of_lower_fork {q d n : ℕ}
    (hpow : ∃ k : ℕ, d = 2 ^ k) (hdvd : 4 * d ∣ q)
    (hlow : Fork q d (4 * d)) (hn : n < 8 * (2 * d)) :
    ¬ Fork q (2 * d) n := by
  intro hhi
  obtain ⟨k, rfl⟩ := hpow
  have hd_pos : 0 < 2 ^ k := Nat.two_pow_pos k
  have hhi' : Triple (2 ^ (q + 2 * 2 ^ k)) (2 ^ (q + 4 * 2 ^ k)) (2 ^ (q + n)) := by
    simpa [Fork, show 2 * 2 ^ k + 2 * 2 ^ k = 4 * 2 ^ k by omega] using hhi
  have hlt : 2 ^ (q + 4 * 2 ^ k) < 2 ^ (q + n) :=
    triple_lt_right hhi' (pow_lt (by omega))
  have hge := adjacent_fork_triple_bound ⟨k, rfl⟩ hdvd hlow hlt hhi'
  have : q + 8 * (2 * 2 ^ k) ≤ q + n := exp_le hge
  omega

/-- Under the same hypotheses, `FirstFork q (2*d) z₀` forces `2^(q + 8 * (2*d)) ≤ z₀`. -/
theorem firstFork_ge_eight_of_lower_fork {q d z₀ : ℕ}
    (hpow : ∃ k : ℕ, d = 2 ^ k) (hdvd : 4 * d ∣ q)
    (hlow : Fork q d (4 * d)) (hf : FirstFork q (2 * d) z₀) :
    2 ^ (q + 8 * (2 * d)) ≤ z₀ := by
  obtain ⟨k, rfl⟩ := hpow
  have hd_pos : 0 < 2 ^ k := Nat.two_pow_pos k
  have hhi' : Triple (2 ^ (q + 2 * 2 ^ k)) (2 ^ (q + 4 * 2 ^ k)) z₀ := by
    simpa [show 2 * 2 ^ k + 2 * 2 ^ k = 4 * 2 ^ k by omega] using hf.1.2
  have hlt : 2 ^ (q + 4 * 2 ^ k) < z₀ := triple_lt_right hhi' (pow_lt (by omega))
  exact adjacent_fork_triple_bound ⟨k, rfl⟩ hdvd hlow hlt hhi'

/-- Under `Leveled`, if `Fork q d (4*d)` holds, then `Every H q (2*d) n` holds for the
ENTIRE band `n < 8 * (2*d)` (whenever `Range q (2*d) n`). -/
theorem every_below_eight_of_lower_fork {q d n : ℕ} (H : Leveled)
    (h : Range q (2 * d) n) (hpow : ∃ k : ℕ, d = 2 ^ k)
    (hlow : Fork q d (4 * d)) (hn : n < 8 * (2 * d)) :
    Every H q (2 * d) n := by
  have hdvd : 4 * d ∣ q := by
    obtain ⟨j, hj⟩ := h.base
    obtain ⟨k, rfl⟩ := hpow
    have h4 : 4 * 2 ^ k = 2 ^ (k + 2) := by rw [pow_succ, pow_succ]; ring
    rw [h4, hj]
    exact pow_dvd_pow 2 (exp_le (by have := h.wide; rw [← hj, ← h4]; omega))
  exact h.no_fork H hn (no_fork_below_eight_of_lower_fork hpow hdvd hlow hn)

/-- Consecutive-band dichotomy under `Leveled`: for any `d = 2^k` and `Range q d (4*d)`,
either `Every H q d (4*d)` holds, or `Every H q (2*d) n` holds for ALL `n < 8 * (2*d)`
with `Range q (2*d) n`. -/
theorem consecutive_every_band {q d : ℕ} (H : Leveled) (h₁ : Range q d (4 * d)) :
    Every H q d (4 * d) ∨
      ∀ n, Range q (2 * d) n → n < 8 * (2 * d) → Every H q (2 * d) n := by
  by_cases hf : Fork q d (4 * d)
  · exact Or.inr fun n h₂ hn => every_below_eight_of_lower_fork H h₂ h₁.gap hf hn
  · exact Or.inl (h₁.no_fork H (by have := h₁.room; omega) hf)

end TwoStepBound

section UnconditionalD4

/-- At `q = 0, d = 2`: every `Triple 16 256 z` (`256 < z`) satisfies `2^32 ≤ z`. -/
theorem triple_16_256_ge_pow32 {z : ℕ} (hz : 256 < z) (htr : Triple 16 256 z) :
    2 ^ 32 ≤ z := by
  have hlow : Fork 0 2 8 := by
    simpa [Fork] using triple_4_16_256
  have h := adjacent_fork_triple_bound (q := 0) (d := 2) ⟨1, rfl⟩ (dvd_zero 8) hlow
    (by simpa using hz) (by simpa using htr)
  simpa using h

/-- Short corollary: `¬ Triple 16 256 65536`. -/
theorem not_triple_16_256_65536' : ¬ Triple 16 256 65536 := fun h => by
  have := triple_16_256_ge_pow32 (by decide) h
  omega

/-- Unconditionally for every `q` with `8 ∣ q`, `Fork q 2 8` holds via `Scale.triple`. -/
theorem fork_d2_of_dvd {q : ℕ} (hdvd : 8 ∣ q) : Fork q 2 8 := by
  have hs : Scale q (2 ^ 3) := Scale.divides hdvd
  have ht : Triple (2 ^ 2) (2 ^ 4) (2 ^ 8) := triple_4_16_256
  simpa [Fork] using hs.triple ht (by decide) (by decide) le_rfl

/-- Unconditionally for every `q` with `8 ∣ q` and `z > 2^(q + 8)`:
`Triple (2^(q + 4)) (2^(q + 8)) z → 2^(q + 32) ≤ z`. -/
theorem d4_triple_ge_32 {q z : ℕ} (hdvd : 8 ∣ q) (hz : 2 ^ (q + 8) < z)
    (htr : Triple (2 ^ (q + 4)) (2 ^ (q + 8)) z) :
    2 ^ (q + 32) ≤ z := by
  have h := adjacent_fork_triple_bound (q := q) (d := 2) ⟨1, rfl⟩ hdvd (fork_d2_of_dvd hdvd)
    (by simpa using hz) (by simpa using htr)
  simpa using h

/-- Unconditionally for every `q` with `8 ∣ q` and EVERY `n < 32`: `¬ Fork q 4 n`. -/
theorem no_fork_d4_lt_32 {q n : ℕ} (hdvd : 8 ∣ q) (hn : n < 32) : ¬ Fork q 4 n :=
  no_fork_below_eight_of_lower_fork (q := q) (d := 2) ⟨1, rfl⟩ hdvd (fork_d2_of_dvd hdvd) hn

/-- Unconditionally for every `q` with `8 ∣ q`: `FirstFork q 4 z₀ → 2^(q + 32) ≤ z₀`. -/
theorem firstFork_d4_ge_32 {q z₀ : ℕ} (hdvd : 8 ∣ q) (hf : FirstFork q 4 z₀) :
    2 ^ (q + 32) ≤ z₀ := by
  have h := firstFork_ge_eight_of_lower_fork (q := q) (d := 2) ⟨1, rfl⟩ hdvd
    (fork_d2_of_dvd hdvd) hf
  simpa using h

/-- Main raised-family closure at `d = 4`: under `Leveled`, `Every H q 4 n` holds for
EVERY `q` and EVERY `n < 32` with `Range q 4 n` (closing the entire `4d ≤ n < 8d` band
`n = 16, 17, ..., 31` for all aligned `q`). -/
theorem every_d4_lt_32 (H : Leveled) {q n : ℕ} (h : Range q 4 n) (hn : n < 32) :
    Every H q 4 n := by
  have hdvd : 8 ∣ q := by
    obtain ⟨j, hj⟩ := h.base
    rw [hj]
    have h8 : 2 ^ 3 ≤ 2 ^ j := by
      have := h.wide
      omega
    exact pow_dvd_pow 2 (exp_le h8)
  exact every_below_eight_of_lower_fork H h ⟨1, rfl⟩ (fork_d2_of_dvd hdvd) hn

end UnconditionalD4

end LogicUnity.CrossRepo.GeminiWitnessForwardFiveD

#print axioms LogicUnity.CrossRepo.GeminiWitnessForwardFiveD.two_step_scale_bound
#print axioms LogicUnity.CrossRepo.GeminiWitnessForwardFiveD.transport_lower_source_bound
#print axioms LogicUnity.CrossRepo.GeminiWitnessForwardFiveD.adjacent_fork_triple_bound
#print axioms LogicUnity.CrossRepo.GeminiWitnessForwardFiveD.no_fork_below_eight_of_lower_fork
#print axioms LogicUnity.CrossRepo.GeminiWitnessForwardFiveD.firstFork_ge_eight_of_lower_fork
#print axioms LogicUnity.CrossRepo.GeminiWitnessForwardFiveD.every_below_eight_of_lower_fork
#print axioms LogicUnity.CrossRepo.GeminiWitnessForwardFiveD.consecutive_every_band
#print axioms LogicUnity.CrossRepo.GeminiWitnessForwardFiveD.triple_16_256_ge_pow32
#print axioms LogicUnity.CrossRepo.GeminiWitnessForwardFiveD.d4_triple_ge_32
#print axioms LogicUnity.CrossRepo.GeminiWitnessForwardFiveD.no_fork_d4_lt_32
#print axioms LogicUnity.CrossRepo.GeminiWitnessForwardFiveD.firstFork_d4_ge_32
#print axioms LogicUnity.CrossRepo.GeminiWitnessForwardFiveD.every_d4_lt_32
