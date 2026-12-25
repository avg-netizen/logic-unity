import LogicUnity.CrossRepo.DotWitnessForkRecordBoundaryEvery
import LogicUnity.CrossRepo.RoadStem256

/-!
# WITNESSES (F): Closing the Raised Family at `d = 4, n = 32` and Pushing `Fork q 4` to `n ≥ 64`

This module settles the first open case `d = 4, n = 32` of the raised family for WITNESSES (F)
(`OPEN-TARGETS.md` §2, `BLOCKED-OPUS56.md` Row 27) across all aligned bases `q`, and improves the
unconditional lower bound on `d = 4` forks from `n ≥ 32` (`GeminiWitnessForwardFiveD`) to `n ≥ 36`
(for all `8 ∣ q`) and `n ≥ 64` (for all `32 ∣ q`).

## Main results

1. `triple_q1_q2_q8`: For every `q` with `8 ∣ q`, `Triple (2^(q + 1)) (2^(q + 2)) (2^(q + 8))`
   (lifting `RoadStem256.triple_two_four : Triple 2 4 256` via `Scale.divides`).
2. `d4_triple_to_q1`: For every `q` with `8 ∣ q` and `2^(q + 8) < z`,
   `Triple (2^(q + 4)) (2^(q + 8)) z → Triple (2^(q + 1)) (2^(q + 8)) z`.
3. `d4_triple_ge_36`, `no_fork_d4_lt_36`, `firstFork_d4_ge_36`:
   For every `q` with `8 ∣ q`, every `Triple (2^(q + 4)) (2^(q + 8)) z` (`2^(q + 8) < z`) satisfies
   `2^(q + 36) ≤ z` (via `two_step_scale_bound` at `k = 1, c = 1`), so `¬ Fork q 4 n` for all
   `n < 36` and `FirstFork q 4 z₀ → 2^(q + 36) ≤ z₀`.
4. `amplified_source_exact`, `d4_triple_ge_64`, `no_fork_d4_lt_64`, `firstFork_d4_ge_64`:
   Retaining the exact `2^(p + (10 * 2^k - 2 * c))` lower bound in `amplified_source` gives an
   intermediate `u ≥ 2^(q + 18) > 2^(q + 16)` with `Triple (2^q) u z`; applying `Triple.sharp_price`
   at `k = 4` yields `2^(q + 64) ≤ z` for all `32 ∣ q`, hence `¬ Fork q 4 n` for all `n < 64`.
5. `no_big_cross_d4_le_32`, `tight_d4_le_32`, `four_every_through_thirtytwo`:
   Under `Leveled`, for every `q` and every `n ≤ 32` with `Range q 4 n`, `Every H q 4 n` holds.
   In particular, `(F)` holds at the first open raised-family case `d = 4, n = 32` for every valid
   base `q`.
-/

set_option maxHeartbeats 800000

namespace LogicUnity.CrossRepo.GeminiWitnessForwardD4ThirtyTwo

open Proofs.III25 LogicUnity.TrackA LaverFBridge AppFiniteCriticalAction AppDyadicCritical
open RealizeTapePointwise RealizeTapePointwise.Width DotWitnessRaisedBand
open RealizeCompletion RealizeCompletion.Raised
open AppSemanticCompletion RealizeQiSource RealizeQiUniversality RealizeAbstractTables
open GeminiWitnessForwardFirstCase GeminiWitnessForwardBand GeminiWitnessForwardFiveD
open DotWitnessForkRecord

section ShiftedBound

/-- Lifting `RoadStem256.triple_two_four : Triple 2 4 256` by `Scale q 8`. -/
theorem triple_q1_q2_q8 {q : ℕ} (hdvd : 8 ∣ q) :
    Triple (2 ^ (q + 1)) (2 ^ (q + 2)) (2 ^ (q + 8)) := by
  have hs : Scale q (2 ^ 3) := Scale.divides hdvd
  have ht : Triple (2 ^ 1) (2 ^ 2) (2 ^ 8) := by
    simpa using RoadStem256.triple_two_four
  simpa using hs.triple ht (by decide) (by decide) le_rfl

/-- Transporting `Fork q 2 8` and `triple_q1_q2_q8` by any `d = 4` triple pulls the source down
to `2^(q + 1)`. -/
theorem d4_triple_to_q1 {q z : ℕ} (hdvd : 8 ∣ q) (hz : 2 ^ (q + 8) < z)
    (htr : Triple (2 ^ (q + 4)) (2 ^ (q + 8)) z) :
    Triple (2 ^ (q + 1)) (2 ^ (q + 8)) z := by
  let N := z + 1
  have hzN : z < N := Nat.lt_succ_self z
  have hlt48 : 2 ^ (q + 4) < 2 ^ (q + 8) := pow_lt (by omega)
  have hlt24 : 2 ^ (q + 2) < 2 ^ (q + 4) := pow_lt (by omega)
  have hlt12 : 2 ^ (q + 1) < 2 ^ (q + 2) := pow_lt (by omega)
  -- First transport: Fork q 2 8 (`2^(q+2) ↦ 2^(q+4) ↦ 2^(q+8)`) by `htr` -> `Triple (2^(q+2)) (2^(q+8)) z`
  obtain ⟨u, husig, hu1, hu2⟩ :=
    (triple_iff (hlt48.trans (hz.trans hzN)) (hz.trans hzN) hzN).mp htr
  have hu2fix : actN N u (2 ^ (q + 2)) = 2 ^ (q + 2) :=
    actN_fix (hlt24.trans_eq husig.symm)
  have hfork2 : Triple (2 ^ (q + 2)) (2 ^ (q + 4)) (2 ^ (q + 8)) := by
    simpa [Fork] using fork_d2_of_dvd hdvd
  have htr2 : Triple (2 ^ (q + 2)) (2 ^ (q + 8)) z := by
    have h := hfork2.transport hlt24 hlt48 (hz.trans hzN) (hu2.trans_lt hzN)
    rwa [hu2fix, hu1, hu2] at h
  -- Second transport: `triple_q1_q2_q8` (`2^(q+1) ↦ 2^(q+2) ↦ 2^(q+8)`) by `htr2` -> `Triple (2^(q+1)) (2^(q+8)) z`
  have hlt28 : 2 ^ (q + 2) < 2 ^ (q + 8) := pow_lt (by omega)
  obtain ⟨v, hvsig, hv1, hv2⟩ :=
    (triple_iff (hlt28.trans (hz.trans hzN)) (hz.trans hzN) hzN).mp htr2
  have hv1fix : actN N v (2 ^ (q + 1)) = 2 ^ (q + 1) :=
    actN_fix (hlt12.trans_eq hvsig.symm)
  have h := (triple_q1_q2_q8 hdvd).transport hlt12 hlt28 (hz.trans hzN) (hv2.trans_lt hzN)
  rwa [hv1fix, hv1, hv2] at h

/-- Every `d = 4` triple (`8 ∣ q`) ends at or above `2^(q + 36)`. -/
theorem d4_triple_ge_36 {q z : ℕ} (hdvd : 8 ∣ q) (hz : 2 ^ (q + 8) < z)
    (htr : Triple (2 ^ (q + 4)) (2 ^ (q + 8)) z) :
    2 ^ (q + 36) ≤ z := by
  have h1 := d4_triple_to_q1 hdvd hz htr
  have h := two_step_scale_bound (q := q) (c := 1) (k := 1)
    (by decide) (by decide) hdvd (by simpa using hz) (by simpa using h1)
  simpa using h

/-- Unconditionally for every `q` with `8 ∣ q` and every `n < 36`: `¬ Fork q 4 n`. -/
theorem no_fork_d4_lt_36 {q n : ℕ} (hdvd : 8 ∣ q) (hn : n < 36) : ¬ Fork q 4 n := by
  intro hf
  have htr : Triple (2 ^ (q + 4)) (2 ^ (q + 8)) (2 ^ (q + n)) := by
    simpa [Fork] using hf
  have hlt : 2 ^ (q + 8) < 2 ^ (q + n) := by
    let N := max (2 ^ (q + 8)) (2 ^ (q + n)) + 1
    have h48 : 2 ^ (q + 4) < 2 ^ (q + 8) := pow_lt (by omega)
    have h8N : 2 ^ (q + 8) < N := Nat.lt_succ_of_le (le_max_left _ _)
    have hnN : 2 ^ (q + n) < N := Nat.lt_succ_of_le (le_max_right _ _)
    obtain ⟨f, _, hf1, hf2⟩ := (triple_iff (h48.trans h8N) h8N hnN).mp htr
    have hst := actN_strict_active (a := f) h48 (hf1.trans_lt h8N)
    omega
  have hge := d4_triple_ge_36 hdvd hlt htr
  have : q + 36 ≤ q + n := exp_le hge
  omega

/-- Unconditionally for every `q` with `8 ∣ q`: `FirstFork q 4 z₀ → 2^(q + 36) ≤ z₀`. -/
theorem firstFork_d4_ge_36 {q z₀ : ℕ} (hdvd : 8 ∣ q) (hf : FirstFork q 4 z₀) :
    2 ^ (q + 36) ≤ z₀ := by
  have htr : Triple (2 ^ (q + 4)) (2 ^ (q + 8)) z₀ := by
    simpa using hf.1.2
  have hlt : 2 ^ (q + 8) < z₀ := by
    let N := max (2 ^ (q + 8)) z₀ + 1
    have h48 : 2 ^ (q + 4) < 2 ^ (q + 8) := pow_lt (by omega)
    have h8N : 2 ^ (q + 8) < N := Nat.lt_succ_of_le (le_max_left _ _)
    have hzN : z₀ < N := Nat.lt_succ_of_le (le_max_right _ _)
    obtain ⟨f, _, hf1, hf2⟩ := (triple_iff (h48.trans h8N) h8N hzN).mp htr
    have hst := actN_strict_active (a := f) h48 (hf1.trans_lt h8N)
    omega
  exact d4_triple_ge_36 hdvd hlt htr

/-- Exact version of `DotWitnessForkRecord.amplified_source` retaining the full
`2^(p + (10 * 2^k - 2 * c))` lower bound on the amplified middle `u`. -/
theorem amplified_source_exact {p k c z : ℕ}
    (hc0 : 0 < c) (hcd : c ≤ 2 ^ k) (hdvd : 4 * 2 ^ k ∣ p)
    (hz : 2 ^ (p + 4 * 2 ^ k) < z)
    (htr : Triple (2 ^ (p + c)) (2 ^ (p + 4 * 2 ^ k)) z) :
    ∃ u : ℕ, 2 ^ (p + (10 * 2 ^ k - 2 * c)) ≤ u ∧ u < z ∧ Triple (2 ^ p) u z := by
  let d := 2 ^ k
  have hd_pos : 0 < d := Nat.two_pow_pos k
  let N := z + 1
  have hzN : z < N := Nat.lt_succ_self z
  have hlt1 : 2 ^ (p + c) < 2 ^ (p + 4 * d) := pow_lt (by omega)
  obtain ⟨f, hsig, hf1, hf2⟩ :=
    (triple_iff (hlt1.trans (hz.trans hzN)) (hz.trans hzN) hzN).mp htr
  have hf0 : actN N f 0 = 0 := actN_fix ((Nat.two_pow_pos _).trans_eq hsig.symm)
  have hfq : actN N f (2 ^ p) = 2 ^ p := actN_fix ((pow_lt (by omega)).trans_eq hsig.symm)
  have hfv : actN N f (2 ^ (p + 4 * d)) < N := hf2.trans_lt hzN
  have h2k1 : 2 ^ (k + 1) = 2 * d := by rw [pow_succ]; ring
  have h2k2 : 2 ^ (k + 2) = 4 * d := by rw [pow_succ, pow_succ]; ring
  have hdvd1 : 2 ^ (k + 1) ∣ p := by
    have h4 : 2 ^ (k + 1) ∣ 4 * 2 ^ k := ⟨2, by rw [pow_succ]; ring⟩
    exact h4.trans hdvd
  have hb1 : 2 ^ (p + 2 ^ (k + 1)) < N := by
    rw [h2k1]
    exact (pow_lt (by omega : p + 2 * d < p + 4 * d)).trans (hz.trans hzN)
  obtain ⟨g₁, hg₁_sig, hg₁_act⟩ := (Scale.divides hdvd1).motion hb1
  have hF₁_0 : actN N (.dot f g₁) 0 = 0 :=
    actN_fix (by rw [sigN_app, hg₁_sig, hfq]; exact Nat.two_pow_pos _)
  have hfd_ge : 2 ^ (p + 4 * d + (d - c)) ≤ actN N f (2 ^ (p + d)) := by
    have h := growth_across hf0 (show p + c ≤ p + d by omega) hf1.ge
      ((actN_mono N f (pow_le (show p + d ≤ p + 4 * d by omega))).trans_lt hfv)
    rwa [show p + d - (p + c) = d - c by omega] at h
  have hF₁_q : actN N (.dot f g₁) (2 ^ p) = actN N f (2 ^ (p + d)) := by
    have h := actN_app N f g₁ (2 ^ p)
    rw [hfq, hg₁_act p le_rfl (by omega)] at h
    exact h
  have hF₁_4d : actN N (.dot f g₁) (2 ^ (p + 4 * d)) = actN N f (2 ^ (p + c + d)) := by
    have h := actN_app N f g₁ (2 ^ (p + c))
    rw [hf1, hg₁_act (p + c) (by omega) (by omega)] at h
    exact h
  have hF₁_4d_lt : actN N (.dot f g₁) (2 ^ (p + 4 * d)) < N := by
    rw [hF₁_4d]
    exact (actN_mono N f (pow_le (show p + c + d ≤ p + 4 * d by omega))).trans_lt hfv
  have hf_cd_ge : 2 ^ (p + 4 * d + (d - c) + 4 * d) ≤ actN N f (2 ^ (p + c + d)) := by
    have h := growth_across hF₁_0 (show p ≤ p + 4 * d by omega)
      (hfd_ge.trans_eq hF₁_q.symm) hF₁_4d_lt
    rw [show p + 4 * d - p = 4 * d by omega, hF₁_4d] at h
    exact h
  have hf_2d_ge : 2 ^ (p + (10 * d - 2 * c)) ≤ actN N f (2 ^ (p + 2 * d)) := by
    have h := growth_across hf0 (show p + c + d ≤ p + 2 * d by omega) hf_cd_ge
      ((actN_mono N f (pow_le (show p + 2 * d ≤ p + 4 * d by omega))).trans_lt hfv)
    have he : p + 4 * d + (d - c) + 4 * d + (p + 2 * d - (p + c + d)) = p + (10 * d - 2 * c) := by
      omega
    rwa [he] at h
  have hdvd2 : 2 ^ (k + 2) ∣ p := by rw [h2k2]; exact hdvd
  have hb2 : 2 ^ (p + 2 ^ (k + 2)) < N := by rw [h2k2]; exact hz.trans hzN
  obtain ⟨g₂, hg₂_sig, hg₂_act⟩ := (Scale.divides hdvd2).motion hb2
  let u := actN N f (2 ^ (p + 2 * d))
  have hF₂_sig : sigN N (.dot f g₂) = 2 ^ p := by rw [sigN_app, hg₂_sig, hfq]
  have hF₂_q : actN N (.dot f g₂) (2 ^ p) = u := by
    have h := actN_app N f g₂ (2 ^ p)
    rw [hfq, hg₂_act p le_rfl (by omega), h2k1] at h
    exact h
  have hF₂_top : actN N (.dot f g₂) u = z := by
    have h := actN_app N f g₂ (2 ^ (p + 2 * d))
    rw [hg₂_act (p + 2 * d) (by omega) (by rw [h2k1]), h2k1,
      show p + 2 * d + 2 * d = p + 4 * d by omega, hf2] at h
    exact h
  have uz : u < z :=
    (actN_strict_active (pow_lt (by omega : p + 2 * d < p + 4 * d))
      ((actN_mono _ _ (pow_le (by omega : p + 2 * d ≤ p + 4 * d))).trans_lt hfv)).trans_eq hf2
  have aU : 2 ^ p < u := (pow_lt (by omega : p < p + (10 * d - 2 * c))).trans_le hf_2d_ge
  exact ⟨u, hf_2d_ge, uz,
    (triple_iff (aU.trans (uz.trans hzN)) (uz.trans hzN) hzN).mpr ⟨_, hF₂_sig, hF₂_q, hF₂_top⟩⟩

/-- When `32 ∣ q`, every `d = 4` triple ends at or above `2^(q + 64)`. -/
theorem d4_triple_ge_64 {q z : ℕ} (hdvd32 : 32 ∣ q) (hz : 2 ^ (q + 8) < z)
    (htr : Triple (2 ^ (q + 4)) (2 ^ (q + 8)) z) :
    2 ^ (q + 64) ≤ z := by
  have hdvd8 : 8 ∣ q := dvd_trans (by decide : 8 ∣ 32) hdvd32
  have h1 := d4_triple_to_q1 hdvd8 hz htr
  obtain ⟨u, hu18, huz, htu⟩ :=
    amplified_source_exact (p := q) (k := 1) (c := 1) (by decide) (by decide) hdvd8
      (by simpa using hz) (by simpa using h1)
  have hu16 : 2 ^ (q + 2 ^ 4) < u :=
    (pow_lt (by omega : q + 2 ^ 4 < q + (10 * 2 ^ 1 - 2 * 1))).trans_le hu18
  have hprice := (htu.sharp_price (k := 4) huz (by simpa using hdvd32) (by decide) hu16).1
  simpa using hprice

/-- Unconditionally for every `q` with `32 ∣ q` and every `n < 64`: `¬ Fork q 4 n`. -/
theorem no_fork_d4_lt_64 {q n : ℕ} (hdvd32 : 32 ∣ q) (hn : n < 64) : ¬ Fork q 4 n := by
  intro hf
  have htr : Triple (2 ^ (q + 4)) (2 ^ (q + 8)) (2 ^ (q + n)) := by
    simpa [Fork] using hf
  have hlt : 2 ^ (q + 8) < 2 ^ (q + n) := by
    let N := max (2 ^ (q + 8)) (2 ^ (q + n)) + 1
    have h48 : 2 ^ (q + 4) < 2 ^ (q + 8) := pow_lt (by omega)
    have h8N : 2 ^ (q + 8) < N := Nat.lt_succ_of_le (le_max_left _ _)
    have hnN : 2 ^ (q + n) < N := Nat.lt_succ_of_le (le_max_right _ _)
    obtain ⟨f, _, hf1, hf2⟩ := (triple_iff (h48.trans h8N) h8N hnN).mp htr
    have hst := actN_strict_active (a := f) h48 (hf1.trans_lt h8N)
    omega
  have hge := d4_triple_ge_64 hdvd32 hlt htr
  have : q + 64 ≤ q + n := exp_le hge
  omega

/-- Unconditionally for every `q` with `32 ∣ q`: `FirstFork q 4 z₀ → 2^(q + 64) ≤ z₀`. -/
theorem firstFork_d4_ge_64 {q z₀ : ℕ} (hdvd32 : 32 ∣ q) (hf : FirstFork q 4 z₀) :
    2 ^ (q + 64) ≤ z₀ := by
  have htr : Triple (2 ^ (q + 4)) (2 ^ (q + 8)) z₀ := by
    simpa using hf.1.2
  have hlt : 2 ^ (q + 8) < z₀ := by
    let N := max (2 ^ (q + 8)) z₀ + 1
    have h48 : 2 ^ (q + 4) < 2 ^ (q + 8) := pow_lt (by omega)
    have h8N : 2 ^ (q + 8) < N := Nat.lt_succ_of_le (le_max_left _ _)
    have hzN : z₀ < N := Nat.lt_succ_of_le (le_max_right _ _)
    obtain ⟨f, _, hf1, hf2⟩ := (triple_iff (h48.trans h8N) h8N hzN).mp htr
    have hst := actN_strict_active (a := f) h48 (hf1.trans_lt h8N)
    omega
  exact d4_triple_ge_64 hdvd32 hlt htr

end ShiftedBound

section CloseD4N32

/-- At `d = 4`, no large-source crossing can end at or below `2^(q + 32)`. -/
theorem no_big_cross_d4_le_32 {q z : ℕ} (h : Frame q 4) (q16 : 16 ≤ q)
    (zz : z ≤ 2 ^ (q + 32)) :
    ¬ Cross (4 * 2 ^ (q + 4)) (2 ^ (q + 8)) z := by
  rintro ⟨c, cb, cr, y, ry, yz, t⟩
  have b0 : 2 ^ (q + 4) ≤ c := (Nat.le_mul_of_pos_left _ (by decide)).trans cb
  have eq := cut_exact_at_or_below_eight h (by omega) b0
    (by simpa only [show 4 + 4 = 8 by decide] using cr)
    (by simpa only [show 4 + 4 = 8 by decide] using ry) yz
    (by simpa only [show 8 * 4 = 32 by decide] using zz) t
  have eq' : y = 2 ^ (q + 8) := by simpa only [show 4 + 4 = 8 by decide] using eq
  rw [eq'] at t yz
  -- Back-round `c ∈ [2^(q+6), 2^(q+8))` to `2^(q+6)`
  have e6 : 2 ^ (q + 6) = 4 * 2 ^ (q + 4) := by
    rw [show q + 6 = q + 4 + 2 by omega, pow_add]; norm_num; ring
  let b := c.log2
  have c0 : 0 < c := (Nat.mul_pos (by decide) (Nat.two_pow_pos _)).trans_le cb
  have bl : 2 ^ b ≤ c := Nat.log2_self_le c0.ne'
  have bu : c < 2 ^ (b + 1) := Nat.lt_log2_self
  have blo : q + 6 ≤ b := by have u := exp_lt ((e6.trans_le cb).trans_lt bu); omega
  have bhi : b < q + 8 := exp_lt (bl.trans_lt cr)
  have bb : 2 ^ b + 2 ^ b ≤ 2 ^ (q + 8) := by
    rw [← Nat.mul_two, ← pow_succ]; exact pow_le (by omega)
  have bt : Triple (2 ^ b) (2 ^ (q + 8)) z :=
    t.back_interval (dvd_refl _) bl (by rw [← Nat.mul_two, ← pow_succ]; exact bu) bb yz
  have hdvd8 : 8 ∣ q := by
    obtain ⟨a, ha⟩ := h.base
    rw [ha]
    exact pow_dvd_pow 2 (exp_le (by rw [← ha]; omega : 2 ^ 3 ≤ 2 ^ a))
  have hdvd4 : 4 ∣ q := dvd_trans (by decide : 4 ∣ 8) hdvd8
  have hdvd2 : 2 ^ 1 ∣ q + 6 := dvd_add (dvd_trans (by decide : 2 ^ 1 ∣ 4) hdvd4) (by decide)
  have t6 : Triple (2 ^ (q + 6)) (2 ^ (q + 8)) z :=
    bt.back_exp (p := q + 6) hdvd2 blo (by omega) (pow_le (by omega)) yz
  -- Transport `Scale (q + 4) 4`'s `jump` (`2^(q+4) ↦ 2^(q+6) ↦ 2^(q+8)`) by `t6`
  have hj : Triple (2 ^ (q + 4)) (2 ^ (q + 6)) (2 ^ (q + 8)) := by
    have s : Scale (q + 4) (2 ^ 2) := Scale.divides (dvd_add hdvd4 (dvd_refl 4))
    simpa [show q + 4 + 2 = q + 6 by omega, show q + 4 + 4 = q + 8 by omega] using s.jump
  let N := z + 1
  have hzN : z < N := Nat.lt_succ_self z
  have hlt46 : 2 ^ (q + 4) < 2 ^ (q + 6) := pow_lt (by omega)
  have hlt68 : 2 ^ (q + 6) < 2 ^ (q + 8) := pow_lt (by omega)
  obtain ⟨w, hwsig, hw1, hw2⟩ :=
    (triple_iff (hlt68.trans (yz.trans hzN)) (yz.trans hzN) hzN).mp t6
  have hw4 : actN N w (2 ^ (q + 4)) = 2 ^ (q + 4) := actN_fix (hlt46.trans_eq hwsig.symm)
  have t4 : Triple (2 ^ (q + 4)) (2 ^ (q + 8)) z := by
    have tr := hj.transport hlt46 hlt68 (yz.trans hzN) (hw2.trans_lt hzN)
    rwa [hw4, hw1, hw2] at tr
  have hge := d4_triple_ge_36 hdvd8 yz t4
  have : q + 36 ≤ q + 32 := exp_le (hge.trans zz)
  omega

/-- Every actual hold at `d = 4` with `n ≤ 32` is tight. -/
theorem tight_d4_le_32 {q n : ℕ} {H : Leveled} {f : (initial H).A}
    (h : Range q 4 n) (w : Holds H q 4 n f) (n32 : n ≤ 32) :
    Tight H q 4 f := by
  let A := 2 ^ q
  let J := 2 ^ (q + 2)
  let B := 2 ^ (q + 4)
  let R := 2 ^ (q + 8)
  let Z := 2 ^ (q + n)
  rcases lt_or_ge n 16 with n16 | n16
  · exact w.four h.toFrame (by omega)
  have q16 : 16 ≤ q := by have := h.top; omega
  have hdvd8 : 8 ∣ q := by
    obtain ⟨a, ha⟩ := h.base
    rw [ha]
    exact pow_dvd_pow 2 (exp_le (by rw [← ha]; omega : 2 ^ 3 ≤ 2 ^ a))
  have hdvd4 : 4 ∣ q := dvd_trans (by decide : 4 ∣ 8) hdvd8
  have hdvd2 : 2 ^ 1 ∣ q + 2 := dvd_add (dvd_trans (by decide : 2 ^ 1 ∣ 4) hdvd4) (dvd_refl 2)
  have roof32 : Z ≤ 2 ^ (q + 32) := pow_le (by omega)
  have BR : B < R := pow_lt (by omega)
  have RZ : R < Z := pow_lt (by omega)
  have JB : J < B := pow_lt (by omega)
  have hB : (initial H).act f A = B := w.first
  have hZ : (initial H).act f B = Z := w.endpt
  have jGrow : 4 * B ≤ (initial H).act f J := by
    have p4 : 2 ^ (q + 2) = 4 * A := by dsimp [A]; rw [pow_add]; norm_num; ring
    have e4 : 2 ^ (q + 4 + 2) = 4 * B := by dsimp [B]; rw [pow_add]; norm_num; ring
    have t := growth w.zero w.first 2
    rw [p4, e4] at t
    exact t.trans_eq (by dsimp [J]; rw [p4])
  have tail : Returns B J := by
    have t : Returns (2 ^ (q + 2 + 2 ^ 1)) J := (Scale.divides hdvd2).returns
    simpa [B, show q + 2 + 2 ^ 1 = q + 4 by omega] using t
  have first : Triple A J B := by
    have s : Scale q (2 ^ 2) := Scale.divides hdvd4
    simpa [A, J, B] using s.jump
  by_contra! bad
  rcases lt_or_ge ((initial H).act f (B - 1)) R with small | large
  · have small' : (initial H).act f (2 ^ (q + 4) - 1) < 2 ^ (q + (4 + 4)) := by
      simpa only [R, show 4 + 4 = 8 by decide] using small
    obtain ⟨z, u, cross⟩ := no_hit_bad_large w (by decide) small' bad
    have zz : z ≤ 2 ^ (q + 32) := (u.trans_eq hZ).le.trans roof32
    have cr : Cross (4 * B) R z := by
      simpa only [B, R, show 4 + 4 = 8 by decide] using cross
    exact no_big_cross_d4_le_32 h.toFrame q16 zz cr
  rcases lt_or_ge ((initial H).act f J) R with low | high
  · have cr := cross_from tail low large
    have c : Cross (4 * B) R Z := by
      have t := cr.lower jGrow
      rwa [hZ] at t
    exact no_big_cross_d4_le_32 h.toFrame q16 roof32 c
  · have tr := carry_triple first f
    rw [hB, hZ] at tr
    have yZ : (initial H).act f J < Z := ((initial H).act_strictMono f JB).trans_eq hZ
    have eq := cut_exact_at_or_below_eight h.toFrame q16 le_rfl
      (by simpa only [B, R, show 4 + 4 = 8 by decide] using BR)
      (by simpa only [R, show 4 + 4 = 8 by decide] using high) yZ
      (by simpa only [show 8 * 4 = 32 by decide] using roof32) tr
    have eq' : (initial H).act f J = R := by
      simpa only [R, show 4 + 4 = 8 by decide] using eq
    rw [eq'] at tr
    have hge := d4_triple_ge_36 hdvd8 RZ tr
    have : q + 36 ≤ q + 32 := exp_le (hge.trans roof32)
    omega

/-- **Main theorem**: Under `Leveled`, forward minimal-witness preservation `Every H q 4 n`
holds for `d = 4` through `n = 32` (for every valid base `q`). In particular, this settles the
first open case `d = 4, n = 32` of the raised family (`OPEN-TARGETS.md` §2, `BLOCKED-OPUS56.md`
Row 27). -/
theorem four_every_through_thirtytwo {q n : ℕ} (h : Range q 4 n) (H : Leveled) (n32 : n ≤ 32) :
    Every H q 4 n := by
  have tight := tight_d4_le_32 h (h.winner_ok H) n32
  intro L pr nonempty
  exact (h.all_hits H pr nonempty).mpr fun i mem => tight i (pr.2 i mem).2

end CloseD4N32

end LogicUnity.CrossRepo.GeminiWitnessForwardD4ThirtyTwo

#print axioms LogicUnity.CrossRepo.GeminiWitnessForwardD4ThirtyTwo.triple_q1_q2_q8
#print axioms LogicUnity.CrossRepo.GeminiWitnessForwardD4ThirtyTwo.d4_triple_to_q1
#print axioms LogicUnity.CrossRepo.GeminiWitnessForwardD4ThirtyTwo.d4_triple_ge_36
#print axioms LogicUnity.CrossRepo.GeminiWitnessForwardD4ThirtyTwo.no_fork_d4_lt_36
#print axioms LogicUnity.CrossRepo.GeminiWitnessForwardD4ThirtyTwo.firstFork_d4_ge_36
#print axioms LogicUnity.CrossRepo.GeminiWitnessForwardD4ThirtyTwo.amplified_source_exact
#print axioms LogicUnity.CrossRepo.GeminiWitnessForwardD4ThirtyTwo.d4_triple_ge_64
#print axioms LogicUnity.CrossRepo.GeminiWitnessForwardD4ThirtyTwo.no_fork_d4_lt_64
#print axioms LogicUnity.CrossRepo.GeminiWitnessForwardD4ThirtyTwo.firstFork_d4_ge_64
#print axioms LogicUnity.CrossRepo.GeminiWitnessForwardD4ThirtyTwo.no_big_cross_d4_le_32
#print axioms LogicUnity.CrossRepo.GeminiWitnessForwardD4ThirtyTwo.tight_d4_le_32
#print axioms LogicUnity.CrossRepo.GeminiWitnessForwardD4ThirtyTwo.four_every_through_thirtytwo
