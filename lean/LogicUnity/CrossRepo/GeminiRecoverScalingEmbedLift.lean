import LogicUnity.CrossRepo.GeminiRecoverAtlasBridge

/-!
# RECOVER (Row 12): Universal All-`(m, r)` Quarter, Eighth, and Even-Sixteenth Lifting Laws for Laver-Table Scaling Embeddings

Proves a general linear-anchor lifting principle (`blockShift_of_linear_anchor`) for
`ScalingEmbed m r` (the scaled embedding `2^r · A_m ↪ A_{m+r}`) and applies it to establish
three unconditional all-`(m, r)` lifting reductions:
1. `scalingEmbed_succ_iff_quarter` (`m ≥ 2`, all `r`): given `ScalingEmbed m r`,
   `ScalingEmbed (m + 1) r` reduces to the first quarter `1 ≤ a < 2^(m - 1)` (3/4 automatic).
2. `scalingEmbed_succ_iff_eighth` (`m ≥ 4`, all `r`): given `ScalingEmbed m r`,
   `ScalingEmbed (m + 1) r` reduces to the first eighth `1 ≤ a < 2^(m - 2)` (7/8 automatic,
   covering both odd and even `m + 1 + r`).
3. `scalingEmbed_succ_iff_sixteenth_of_even` (`m ≥ 4`, `Even (m + 1 + r)`): given
   `ScalingEmbed m r`, `ScalingEmbed (m + 1) r` reduces to the first sixteenth
   `1 ≤ a < 2^(m - 3)` (15/16 automatic), in particular reducing `ScalingEmbed 6 (2t)`
   given `ScalingEmbed 5 (2t)` to the 3 entries `a ∈ {1, 2, 3}` (60 of 63 rows automatic).
4. Strong-mover numeral alignment lifting (`num_mul_agree_succ_of_quarter`,
   `num_mul_agree_succ_of_eighth`, `num_mul_agree_succ_of_sixteenth_of_even`) up to `γ_z(m + r)`.
-/

set_option maxHeartbeats 2000000
set_option maxRecDepth 2048

namespace LogicUnity.CrossRepo.GeminiRecoverScalingEmbedLift

open LogicUnity.TrackA ZFSet Ordinal Order Function Proofs.III25
open LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages
open LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy
open Horizon LaverFBridge AppRibbonCopy RealizeQiSource RealizeAbstractTables AppDyadicCritical
open RealizeAbstractRestriction DotRecoverFullOrbitAtlas GeminiRecoverAtlasBridge
open scoped Classical

universe u

/-! ## Section 1. All-`n` Laver Table Period Classification Above `2^(n-2)` -/

section LaverPeriodClassification

/-- Projection of `evalL` down by any number of levels `m ≤ n`. -/
theorem evalL_proj_le {m n : ℕ} (h : m ≤ n) (t : LTerm) :
    PositiveResidue (2 ^ m) (evalL n t) = evalL m t := by
  induction h with
  | refl =>
    obtain ⟨hp, hb⟩ := evalL_range m t
    exact positiveResidue_identity hp hb
  | @step k hmk ih =>
    have hstep := evalL_proj k t
    have hres : PositiveResidue (2 ^ m) (PositiveResidue (2 ^ k) (evalL (k + 1) t)) =
        PositiveResidue (2 ^ m) (evalL (k + 1) t) := by
      have hdvd : 2 ^ m ∣ 2 ^ k := pow_dvd_pow 2 hmk
      have hposm : 0 < 2 ^ m := Nat.two_pow_pos m
      have hposk : 0 < 2 ^ k := Nat.two_pow_pos k
      have hpr := positiveResidue_pos (2 ^ k) (evalL (k + 1) t)
      unfold PositiveResidue
      have h1 : (evalL (k + 1) t - 1) % 2 ^ k % 2 ^ m = (evalL (k + 1) t - 1) % 2 ^ m :=
        Nat.mod_mod_of_dvd _ hdvd
      have h2 : (evalL (k + 1) t - 1) % 2 ^ k + 1 - 1 = (evalL (k + 1) t - 1) % 2 ^ k := by omega
      rw [h2, h1]
    rw [← hres, hstep, ih]

/-- Projection of the Laver table `value (2^n)` down to `value (2^m)` for `m ≤ n`. -/
theorem value_proj_le {m n a b : ℕ} (h : m ≤ n)
    (ha : 0 < a) (haN : a ≤ 2 ^ n) (hb : 0 < b) (hbN : b ≤ 2 ^ n) :
    PositiveResidue (2 ^ m) (value (2 ^ n) a b) =
      value (2 ^ m) (PositiveResidue (2 ^ m) a) (PositiveResidue (2 ^ m) b) := by
  have hea : evalL n (shiftWord (a - 1)) = a := by
    rw [shiftWord_eval, Nat.sub_add_cancel ha]
    exact positiveResidue_identity ha haN
  have heb : evalL n (shiftWord (b - 1)) = b := by
    rw [shiftWord_eval, Nat.sub_add_cancel hb]
    exact positiveResidue_identity hb hbN
  have hma : evalL m (shiftWord (a - 1)) = PositiveResidue (2 ^ m) a := by
    rw [shiftWord_eval, Nat.sub_add_cancel ha]
  have hmb : evalL m (shiftWord (b - 1)) = PositiveResidue (2 ^ m) b := by
    rw [shiftWord_eval, Nat.sub_add_cancel hb]
  have hdot := evalL_proj_le h (.dot (shiftWord (a - 1)) (shiftWord (b - 1)))
  change PositiveResidue (2 ^ m) (value (2 ^ n) (evalL n (shiftWord (a - 1)))
    (evalL n (shiftWord (b - 1)))) =
    value (2 ^ m) (evalL m (shiftWord (a - 1))) (evalL m (shiftWord (b - 1))) at hdot
  rwa [hea, heb, hma, hmb] at hdot

/-- Every period in `A_n` is a power of 2 dividing `2^n`. -/
theorem firstHit_eq_two_pow {n a p : ℕ} (ha : 0 < a) (haN : a ≤ 2 ^ n)
    (hp : FirstHit (2 ^ n) a p) : ∃ t ≤ n, p = 2 ^ t := by
  have hdvd := (topColumn_iff_periods_dvd _).mp (dyadic_top n) a p ha haN hp
  exact (Nat.dvd_prime_pow Nat.prime_two).mp hdvd

/-- Any non-top row has period strictly less than `2^n` (hence `≤ 2^(n-1)`). -/
theorem firstHit_lt_top_of_lt {n a p : ℕ} (ha : 0 < a) (haN : a < 2 ^ n)
    (hp : FirstHit (2 ^ n) a p) : p < 2 ^ n := by
  by_contra! hge
  have hdvd := (topColumn_iff_periods_dvd _).mp (dyadic_top n) a p ha haN.le hp
  have hle : p ≤ 2 ^ n := Nat.le_of_dvd (Nat.two_pow_pos n) hdvd
  have hpeq : p = 2 ^ n := le_antisymm hle hge
  subst hpeq
  -- Each step `b ↦ value (2^n) a b` for `1 ≤ b ≤ 2^n` is strictly increasing from `a + 1`,
  -- so `value (2^n) a b ≥ a + b`, giving `a + (2^n - a) ≥ 2^n` already at `2^n - a < 2^n`.
  have hgrow : ∀ b, 0 < b → b < 2 ^ n → a + b ≤ value (2 ^ n) a b := by
    intro b hb
    induction b with
    | zero => omega
    | succ b ih =>
      intro hbN
      cases b with
      | zero =>
        rw [(value_source (2 ^ n)).first ha haN]
      | succ b =>
        have hprev := ih (by omega) (by omega)
        have hlt_top : value (2 ^ n) a (b + 1) < 2 ^ n := by
          obtain ⟨_, hle', _⟩ := value_range ha haN.le (by omega) (by omega : b + 1 ≤ 2 ^ n)
          have hne : value (2 ^ n) a (b + 1) ≠ 2 ^ n := fun heq => by
            have hd := (hit_iff_dvd ha haN.le hp (by omega) (by omega : b + 1 ≤ 2 ^ n)).mp heq
            exact (Nat.le_of_dvd (by omega) hd).not_gt (by omega)
          omega
        rw [(value_source (2 ^ n)).next ha haN (by omega) (by omega)]
        obtain ⟨hp', hle', hgt'⟩ := value_range ha haN.le (by omega) (by omega : b + 1 ≤ 2 ^ n)
        obtain ⟨_, _, hstep⟩ := value_range hp' hle' (by omega : 0 < a + 1) (by omega)
        have hlt := hstep hlt_top
        omega
  have hba : 0 < 2 ^ n - a := by omega
  have hba_lt : 2 ^ n - a < 2 ^ n := by omega
  have hge_top := hgrow (2 ^ n - a) hba hba_lt
  obtain ⟨_, hle_top, _⟩ := value_range ha haN.le hba hba_lt.le
  have heq : value (2 ^ n) a (2 ^ n - a) = 2 ^ n := by omega
  have hd := (hit_iff_dvd ha haN.le hp hba hba_lt.le).mp heq
  exact (Nat.le_of_dvd hba hd).not_gt hba_lt

/-- Strictly increasing on `1..p` for any non-top row with period `p`. -/
theorem value_step_lt {n a p b : ℕ} (ha : 0 < a) (haN : a < 2 ^ n)
    (hp : FirstHit (2 ^ n) a p) (hb : 0 < b) (hbp : b < p) :
    value (2 ^ n) a b < value (2 ^ n) a (b + 1) := by
  have hp_le : p ≤ 2 ^ n :=
    Nat.le_of_dvd (Nat.two_pow_pos n) ((topColumn_iff_periods_dvd _).mp (dyadic_top n) a p ha haN.le hp)
  have hbN : b < 2 ^ n := lt_of_lt_of_le hbp hp_le
  obtain ⟨hpos, hle, _⟩ := value_range ha haN.le hb hbN.le
  have hne : value (2 ^ n) a b ≠ 2 ^ n := fun heq => by
    have hd := (hit_iff_dvd ha haN.le hp hb hbN.le).mp heq
    exact (Nat.le_of_dvd hb hd).not_gt hbp
  rw [(value_source (2 ^ n)).next ha haN hb hbN]
  exact (value_range hpos hle (by omega) (by omega)).2.2 (lt_of_le_of_ne hle hne)

/-- Strict monotonicity on `[1, p]`. -/
theorem value_strictMono_of_firstHit {n a p b₁ b₂ : ℕ} (ha : 0 < a) (haN : a < 2 ^ n)
    (hp : FirstHit (2 ^ n) a p) (hb₁ : 0 < b₁) (hlt : b₁ < b₂) (hb₂ : b₂ ≤ p) :
    value (2 ^ n) a b₁ < value (2 ^ n) a b₂ := by
  induction b₂ with
  | zero => omega
  | succ b₂ ih =>
    rcases Nat.lt_succ_iff_lt_or_eq.mp hlt with h | rfl
    · exact (ih h (by omega)).trans (value_step_lt ha haN hp (by omega) (by omega))
    · exact value_step_lt ha haN hp hb₁ (by omega)

/-- Lower bound `a + b ≤ value (2^n) a b` for `1 ≤ b ≤ p`. -/
theorem add_le_value_of_le_period {n a p b : ℕ} (ha : 0 < a) (haN : a < 2 ^ n)
    (hp : FirstHit (2 ^ n) a p) (hb : 0 < b) (hbp : b ≤ p) :
    a + b ≤ value (2 ^ n) a b := by
  induction b with
  | zero => omega
  | succ b ih =>
    cases b with
    | zero => rw [(value_source (2 ^ n)).first ha haN]
    | succ b =>
      have h1 := ih (by omega) (by omega)
      have h2 := value_step_lt ha haN hp (by omega) (by omega : b + 1 < p)
      omega

/-- Period bound `p ≤ 2^n - a` for any non-top row `a < 2^n`. -/
theorem firstHit_le_sub {n a p : ℕ} (ha : 0 < a) (haN : a < 2 ^ n)
    (hp : FirstHit (2 ^ n) a p) : p ≤ 2 ^ n - a := by
  have hp_pos : 0 < p := hp.1
  have h1 := add_le_value_of_le_period ha haN hp hp_pos le_rfl
  have hp_le : p ≤ 2 ^ n :=
    Nat.le_of_dvd (Nat.two_pow_pos n) ((topColumn_iff_periods_dvd _).mp (dyadic_top n) a p ha haN.le hp)
  have htop : value (2 ^ n) a p = 2 ^ n :=
    (hit_iff_dvd ha haN.le hp hp_pos hp_le).mpr dvd_rfl
  omega

/-- Periodicity `value (2^n) a (b + p) = value (2^n) a b` whenever `b + p ≤ 2^n`. -/
theorem value_add_period {n a p b : ℕ} (ha : 0 < a) (haN : a < 2 ^ n)
    (hp : FirstHit (2 ^ n) a p) (hb : 0 < b) (hbp : b + p ≤ 2 ^ n) :
    value (2 ^ n) a (b + p) = value (2 ^ n) a b := by
  induction b with
  | zero => omega
  | succ b ih =>
    cases b with
    | zero =>
      have hp_pos : 0 < p := hp.1
      have htop : value (2 ^ n) a p = 2 ^ n :=
        (hit_iff_dvd ha haN.le hp hp_pos (by omega)).mpr dvd_rfl
      rw [show 1 + p = p + 1 by omega, (value_source (2 ^ n)).next ha haN hp_pos (by omega),
        htop, (value_source (2 ^ n)).top (by omega) (by omega), (value_source (2 ^ n)).first ha haN]
    | succ b =>
      rw [show b + 1 + 1 + p = (b + 1 + p) + 1 by omega,
        (value_source (2 ^ n)).next ha haN (by omega) (by omega),
        ih (by omega) (by omega),
        ← (value_source (2 ^ n)).next ha haN (by omega) (by omega)]

/-- Periodicity by any multiple `k * p` (`value (2^n) a (b + k * p) = value (2^n) a b`). -/
theorem value_add_mul_period {n a p k b : ℕ} (ha : 0 < a) (haN : a < 2 ^ n)
    (hp : FirstHit (2 ^ n) a p) (hb : 0 < b) (hbp : b + k * p ≤ 2 ^ n) :
    value (2 ^ n) a (b + k * p) = value (2 ^ n) a b := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.succ_mul, ← Nat.add_assoc] at hbp ⊢
    rw [value_add_period ha haN hp (by omega) hbp, ih (by omega)]

/-- Exact half-row formula: for `n ≥ 1` and `1 ≤ b ≤ 2^(n-1)`,
    `value (2^n) (2^(n-1)) b = 2^(n-1) + b`. -/
theorem value_half_row {n b : ℕ} (hn : 1 ≤ n) (hb : 0 < b) (hb_le : b ≤ 2 ^ (n - 1)) :
    value (2 ^ n) (2 ^ (n - 1)) b = 2 ^ (n - 1) + b := by
  have hpow : 2 ^ n = 2 * 2 ^ (n - 1) := by
    conv_lhs => rw [show n = (n - 1) + 1 by omega, pow_succ, Nat.mul_comm]
  have ha_pos : 0 < 2 ^ (n - 1) := Nat.two_pow_pos _
  have ha_lt : 2 ^ (n - 1) < 2 ^ n := by omega
  induction b with
  | zero => omega
  | succ b ih =>
    cases b with
    | zero => exact (value_source (2 ^ n)).first ha_pos ha_lt
    | succ b =>
      rw [(value_source (2 ^ n)).next ha_pos ha_lt (by omega) (by omega),
        ih (by omega) (by omega)]
      set c := 2 ^ (n - 1) + (b + 1)
      have hc_pos : 0 < c := by omega
      have hc_lt : c < 2 ^ n := by omega
      obtain ⟨p, hp⟩ := firstHit_any_row hc_pos hc_lt.le
      obtain ⟨t, ht, rfl⟩ := firstHit_eq_two_pow hc_pos hc_lt.le hp
      have hple : 2 ^ t ≤ 2 ^ n - c := firstHit_le_sub hc_pos hc_lt hp
      have ht_lt : t < n - 1 := by
        by_contra! hge
        have h1 : 2 ^ (n - 1) ≤ 2 ^ t := pow_le_pow_right₀ (by decide) hge
        omega
      have hdvd : 2 ^ t ∣ 2 ^ (n - 1) := pow_dvd_pow 2 ht_lt.le
      obtain ⟨k, hk⟩ := hdvd
      have hk' : k * 2 ^ t = 2 ^ (n - 1) := by rw [hk]; ring
      have hstep : value (2 ^ n) c (1 + k * 2 ^ t) = value (2 ^ n) c 1 :=
        value_add_mul_period hc_pos hc_lt hp (by omega) (by omega)
      have heq : 2 ^ (n - 1) + 1 = 1 + k * 2 ^ t := by omega
      rw [heq, hstep, (value_source (2 ^ n)).first hc_pos hc_lt]
      omega

/-- Exact period of the half-row `2^(n-1)` in `A_n`: `FirstHit (2^n) (2^(n-1)) (2^(n-1))`. -/
theorem firstHit_half_row {n : ℕ} (hn : 1 ≤ n) :
    FirstHit (2 ^ n) (2 ^ (n - 1)) (2 ^ (n - 1)) := by
  have hpow : 2 ^ n = 2 * 2 ^ (n - 1) := by
    conv_lhs => rw [show n = (n - 1) + 1 by omega, pow_succ, Nat.mul_comm]
  have ha_pos : 0 < 2 ^ (n - 1) := Nat.two_pow_pos _
  have ha_lt : 2 ^ (n - 1) < 2 ^ n := by omega
  obtain ⟨p, hp⟩ := firstHit_any_row ha_pos ha_lt.le
  have hhit : value (2 ^ n) (2 ^ (n - 1)) (2 ^ (n - 1)) = 2 ^ n := by
    rw [value_half_row hn ha_pos le_rfl]; omega
  have hdvd : p ∣ 2 ^ (n - 1) := (hit_iff_dvd ha_pos ha_lt.le hp ha_pos ha_lt.le).mp hhit
  have hple : p ≤ 2 ^ (n - 1) := Nat.le_of_dvd ha_pos hdvd
  have hpge : 2 ^ (n - 1) ≤ p := by
    by_contra! hlt
    have hv := value_half_row hn hp.1 hlt.le
    have htop := (hit_iff_dvd ha_pos ha_lt.le hp hp.1 (by omega)).mpr dvd_rfl
    omega
  have : p = 2 ^ (n - 1) := le_antisymm hple hpge
  rwa [this] at hp

/-- Exact quarter-row formula: for `n ≥ 2` and `1 ≤ b ≤ 2^(n-2)`,
    `value (2^n) (2^(n-2)) b = 2^(n-2) + b`. -/
theorem value_quarter_row {n b : ℕ} (hn : 2 ≤ n) (hb : 0 < b) (hb_le : b ≤ 2 ^ (n - 2)) :
    value (2 ^ n) (2 ^ (n - 2)) b = 2 ^ (n - 2) + b := by
  have hpow1 : 2 ^ (n - 1) = 2 * 2 ^ (n - 2) := by
    conv_lhs => rw [show n - 1 = (n - 2) + 1 by omega, pow_succ, Nat.mul_comm]
  have hpow : 2 ^ n = 2 * 2 ^ (n - 1) := by
    conv_lhs => rw [show n = (n - 1) + 1 by omega, pow_succ, Nat.mul_comm]
  have ha_pos : 0 < 2 ^ (n - 2) := Nat.two_pow_pos _
  have ha_lt : 2 ^ (n - 2) < 2 ^ n := by omega
  induction b with
  | zero => omega
  | succ b ih =>
    cases b with
    | zero => exact (value_source (2 ^ n)).first ha_pos ha_lt
    | succ b =>
      rw [(value_source (2 ^ n)).next ha_pos ha_lt (by omega) (by omega),
        ih (by omega) (by omega)]
      set c := 2 ^ (n - 2) + (b + 1)
      have hc_pos : 0 < c := by omega
      have hc_lt1 : c < 2 ^ (n - 1) := by omega
      have hc_lt : c < 2 ^ n := by omega
      -- Period in A_{n-1} is ≤ 2^(n-1) - c < 2^(n-2), hence ≤ 2^(n-3) (when n ≥ 3).
      obtain ⟨p1, hp1⟩ := firstHit_any_row (N := 2 ^ (n - 1)) hc_pos hc_lt1.le
      obtain ⟨t1, _, rfl⟩ := firstHit_eq_two_pow hc_pos hc_lt1.le hp1
      have hp1_le : 2 ^ t1 ≤ 2 ^ (n - 1) - c := firstHit_le_sub hc_pos hc_lt1 hp1
      have ht1_lt : t1 < n - 2 := by
        by_contra! hge
        have h1 : 2 ^ (n - 2) ≤ 2 ^ t1 := pow_le_pow_right₀ (by decide) hge
        omega
      -- Period in A_n is at most 2 * p1 ≤ 2^(n-2).
      obtain ⟨p, hp⟩ := firstHit_any_row (N := 2 ^ n) hc_pos hc_lt.le
      have heval1 : evalL (n - 1) (shiftWord (c - 1)) = c := by
        rw [shiftWord_eval, Nat.sub_add_cancel hc_pos]
        exact positiveResidue_identity hc_pos hc_lt1.le
      have heval2 : evalL n (shiftWord (c - 1)) = c := by
        rw [shiftWord_eval, Nat.sub_add_cancel hc_pos]
        exact positiveResidue_identity hc_pos hc_lt.le
      have hnext : p ≤ 2 * 2 ^ t1 := by
        have hsn : (n - 1) + 1 = n := by omega
        have hp' : FirstHit (2 ^ ((n - 1) + 1)) (evalL ((n - 1) + 1) (shiftWord (c - 1))) p := by
          rw [hsn, heval2]; exact hp
        have hp1' : FirstHit (2 ^ (n - 1)) (evalL (n - 1) (shiftWord (c - 1))) (2 ^ t1) := by
          rw [heval1]; exact hp1
        exact period_next hp1' hp'
      obtain ⟨t, _, rfl⟩ := firstHit_eq_two_pow hc_pos hc_lt.le hp
      have ht_le : t ≤ n - 2 := by
        have h1 : 2 ^ t ≤ 2 ^ (t1 + 1) := by rw [pow_succ, Nat.mul_comm]; exact hnext
        have h2 : t ≤ t1 + 1 := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp h1
        omega
      obtain ⟨k, hk⟩ := pow_dvd_pow 2 ht_le
      have hk' : k * 2 ^ t = 2 ^ (n - 2) := by rw [hk]; ring
      have hstep : value (2 ^ n) c (1 + k * 2 ^ t) = value (2 ^ n) c 1 :=
        value_add_mul_period hc_pos hc_lt hp (by omega) (by omega)
      have heq : 2 ^ (n - 2) + 1 = 1 + k * 2 ^ t := by omega
      rw [heq, hstep, (value_source (2 ^ n)).first hc_pos hc_lt]
      omega

/-- Exact period of the quarter-row `2^(n-2)` in `A_n`: `FirstHit (2^n) (2^(n-2)) (2^(n-1))`. -/
theorem firstHit_quarter_row {n : ℕ} (hn : 2 ≤ n) :
    FirstHit (2 ^ n) (2 ^ (n - 2)) (2 ^ (n - 1)) := by
  have hpow1 : 2 ^ (n - 1) = 2 * 2 ^ (n - 2) := by
    conv_lhs => rw [show n - 1 = (n - 2) + 1 by omega, pow_succ, Nat.mul_comm]
  have hpow : 2 ^ n = 2 * 2 ^ (n - 1) := by
    conv_lhs => rw [show n = (n - 1) + 1 by omega, pow_succ, Nat.mul_comm]
  have ha_pos : 0 < 2 ^ (n - 2) := Nat.two_pow_pos _
  have ha_lt : 2 ^ (n - 2) < 2 ^ n := by omega
  obtain ⟨p, hp⟩ := firstHit_any_row ha_pos ha_lt.le
  obtain ⟨t, _, rfl⟩ := firstHit_eq_two_pow ha_pos ha_lt.le hp
  have hlt_top := firstHit_lt_top_of_lt ha_pos ha_lt hp
  have ht_le : t ≤ n - 1 := by
    have h1 : t < n := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp hlt_top
    omega
  have ht_gt : n - 2 < t := by
    by_contra! hle
    have hdvd : 2 ^ t ∣ 2 ^ (n - 2) := pow_dvd_pow 2 hle
    have htop := (hit_iff_dvd ha_pos ha_lt.le hp ha_pos ha_lt.le).mpr hdvd
    have hv := value_quarter_row hn ha_pos le_rfl
    omega
  have : t = n - 1 := by omega
  rwa [this] at hp

/-- Every positive integer `a` decomposes uniquely as `(2 * m + 1) * 2^v`. -/
private theorem exists_odd_mul_two_pow {a : ℕ} (ha : 0 < a) :
    ∃ v m : ℕ, a = (2 * m + 1) * 2 ^ v := by
  induction a using Nat.strong_induction_on with
  | _ a ih =>
    by_cases heven : a % 2 = 0
    · obtain ⟨v, m, hm⟩ := ih (a / 2) (by omega) (by omega)
      refine ⟨v + 1, m, ?_⟩
      rw [pow_succ, ← Nat.mul_assoc, ← hm]
      omega
    · exact ⟨0, a / 2, by simp; omega⟩

/-- **Pigeonhole Lemma for Half-Period Rows**: if `1 ≤ a < 2^n` has `FirstHit (2^n) a (2^(n-1))`,
    then `a = 2^v` for some `v < n`, and for every `1 ≤ b ≤ 2^(n-1)`,
    `value (2^n) (2^v) b = ((b - 1) / 2^v) * 2^(v+1) + 2^v + (b - 1) % 2^v + 1`. -/
theorem pigeonhole_half_period {n a : ℕ} (hn : 2 ≤ n) (ha : 0 < a) (haN : a < 2 ^ n)
    (hp : FirstHit (2 ^ n) a (2 ^ (n - 1))) :
    ∃ v < n, a = 2 ^ v ∧
      ∀ b, 0 < b → b ≤ 2 ^ (n - 1) →
        value (2 ^ n) a b = ((b - 1) / 2 ^ v) * 2 ^ (v + 1) + 2 ^ v + (b - 1) % 2 ^ v + 1 := by
  obtain ⟨v, m, ha_eq⟩ := exists_odd_mul_two_pow ha
  have hv_pos : 0 < 2 ^ v := Nat.two_pow_pos v
  have hv_lt : v < n := by
    by_contra! hge
    have h1 : 2 ^ n ≤ 2 ^ v := pow_le_pow_right₀ (by decide) hge
    have h2 : 2 ^ v ≤ (2 * m + 1) * 2 ^ v := Nat.le_mul_of_pos_left _ (by omega)
    omega
  have hv1_le : v + 1 ≤ n := by omega
  have hpow_v1 : 2 ^ (v + 1) = 2 * 2 ^ v := by rw [pow_succ, Nat.mul_comm]
  have hpow_n : 2 ^ n = 2 * 2 ^ (n - 1) := by
    conv_lhs => rw [show n = (n - 1) + 1 by omega, pow_succ, Nat.mul_comm]
  -- Projection mod `2^(v+1)` sends `a` to `2^v`.
  have ha_decomp : a = m * 2 ^ (v + 1) + 2 ^ v := by rw [ha_eq, hpow_v1]; ring
  have hres_a : PositiveResidue (2 ^ (v + 1)) a = 2 ^ v := by
    unfold PositiveResidue
    have h1 : a - 1 = m * 2 ^ (v + 1) + (2 ^ v - 1) := by omega
    rw [h1, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt (by omega : 2 ^ v - 1 < 2 ^ (v + 1))]
    omega
  -- For every `1 ≤ b ≤ 2^(n-1)`, `value (2^n) a b` has residue mod `2^(v+1)` strictly above `2^v`.
  have hrem_gt : ∀ b, 0 < b → b ≤ 2 ^ (n - 1) →
      2 ^ v ≤ (value (2 ^ n) a b - 1) % 2 ^ (v + 1) := by
    intro b hb hb_le
    have hproj := value_proj_le hv1_le ha haN.le hb (by omega)
    rw [hres_a] at hproj
    set r := PositiveResidue (2 ^ (v + 1)) b
    have hr_pos : 0 < r := positiveResidue_pos _ _
    have hr_le : r ≤ 2 ^ (v + 1) := positiveResidue_le (Nat.two_pow_pos _) _
    have hval_r : 2 ^ v < value (2 ^ (v + 1)) (2 ^ v) r := by
      exact (value_range hv_pos (by omega : 2 ^ v ≤ 2 ^ (v + 1)) hr_pos hr_le).2.2 (by omega)
    rw [← hproj] at hval_r
    unfold PositiveResidue at hval_r
    omega
  -- Rank function on `{ y ∈ (a, 2^n] | (y - 1) % 2^(v+1) ≥ 2^v }`.
  let rk (y : ℕ) : ℕ := ((y - 1) / 2 ^ (v + 1) - m) * 2 ^ v + ((y - 1) % 2 ^ (v + 1) - 2 ^ v) + 1
  have hrk_mono : ∀ y₁ y₂, a < y₁ → y₁ < y₂ →
      2 ^ v ≤ (y₁ - 1) % 2 ^ (v + 1) → 2 ^ v ≤ (y₂ - 1) % 2 ^ (v + 1) →
      rk y₁ < rk y₂ := by
    intro y₁ y₂ ha1 h12 hr1 hr2
    have hq1 : m ≤ (y₁ - 1) / 2 ^ (v + 1) := by
      have h1 : m * 2 ^ (v + 1) ≤ y₁ - 1 := by omega
      exact (Nat.le_div_iff_mul_le (Nat.two_pow_pos _)).mpr h1
    have hdiv1 := Nat.div_add_mod (y₁ - 1) (2 ^ (v + 1))
    have hdiv2 := Nat.div_add_mod (y₂ - 1) (2 ^ (v + 1))
    have hm1 := Nat.mod_lt (y₁ - 1) (Nat.two_pow_pos (v + 1))
    have hm2 := Nat.mod_lt (y₂ - 1) (Nat.two_pow_pos (v + 1))
    have hq_le : (y₁ - 1) / 2 ^ (v + 1) ≤ (y₂ - 1) / 2 ^ (v + 1) :=
      Nat.div_le_div_right (by omega)
    rcases hq_le.eq_or_lt with hqeq | hqlt
    · have hmod_lt : (y₁ - 1) % 2 ^ (v + 1) < (y₂ - 1) % 2 ^ (v + 1) := by
        rw [hqeq] at hdiv1; omega
      dsimp only [rk]
      rw [hqeq]
      omega
    · dsimp only [rk]
      have hstep : ((y₁ - 1) / 2 ^ (v + 1) - m) + 1 ≤ (y₂ - 1) / 2 ^ (v + 1) - m := by omega
      have hmul : (((y₁ - 1) / 2 ^ (v + 1) - m) + 1) * 2 ^ v ≤
          ((y₂ - 1) / 2 ^ (v + 1) - m) * 2 ^ v := Nat.mul_le_mul_right _ hstep
      rw [Nat.add_mul, Nat.one_mul] at hmul
      omega
  -- Lower bound `b ≤ rk (value (2^n) a b)` for all `1 ≤ b ≤ 2^(n-1)`.
  have hge_rk : ∀ b, 0 < b → b ≤ 2 ^ (n - 1) → b ≤ rk (value (2 ^ n) a b) := by
    intro b hb
    induction b with
    | zero => omega
    | succ b ih =>
      intro hb_le
      cases b with
      | zero => dsimp only [rk]; omega
      | succ b =>
        have hprev := ih (by omega) (by omega)
        have hlt := value_step_lt ha haN hp (by omega) (by omega : b + 1 < 2 ^ (n - 1))
        have hgt := (value_range ha haN.le (by omega) (by omega : b + 1 ≤ 2 ^ n)).2.2 haN
        have hmon := hrk_mono _ _ hgt hlt (hrem_gt (b + 1) (by omega) (by omega))
          (hrem_gt (b + 2) (by omega) hb_le)
        omega
  -- Evaluate `rk (2^n) = 2^(n-1) - m * 2^v`.
  have htop_val : value (2 ^ n) a (2 ^ (n - 1)) = 2 ^ n :=
    (hit_iff_dvd ha haN.le hp (Nat.two_pow_pos _) (by omega)).mpr dvd_rfl
  have hdiv_top : 2 ^ n = 2 ^ (n - 1 - v) * 2 ^ (v + 1) := by
    rw [← pow_add, show n - 1 - v + (v + 1) = n by omega]
  have htop_decomp : 2 ^ n - 1 = (2 ^ (n - 1 - v) - 1) * 2 ^ (v + 1) + (2 ^ (v + 1) - 1) := by
    have hpos_q : 0 < 2 ^ (n - 1 - v) := Nat.two_pow_pos _
    have h1 : (2 ^ (n - 1 - v) - 1) * 2 ^ (v + 1) + 2 ^ (v + 1) = 2 ^ n := by
      rw [← Nat.add_one_mul, Nat.sub_add_cancel hpos_q, ← hdiv_top]
    omega
  have htop_q : (2 ^ n - 1) / 2 ^ (v + 1) = 2 ^ (n - 1 - v) - 1 := by
    rw [htop_decomp, Nat.mul_comm (2 ^ (n - 1 - v) - 1),
      Nat.mul_add_div (Nat.two_pow_pos _),
      Nat.div_eq_of_lt (by omega : 2 ^ (v + 1) - 1 < 2 ^ (v + 1))]
    omega
  have htop_r : (2 ^ n - 1) % 2 ^ (v + 1) = 2 ^ (v + 1) - 1 := by
    rw [htop_decomp, Nat.mul_add_mod_self_right,
      Nat.mod_eq_of_lt (by omega : 2 ^ (v + 1) - 1 < 2 ^ (v + 1))]
  have hmul_half : 2 ^ (n - 1 - v) * 2 ^ v = 2 ^ (n - 1) := by
    rw [← pow_add, show n - 1 - v + v = n - 1 by omega]
  have hm_lt : m < 2 ^ (n - 1 - v) := by
    by_contra! hge
    have h1 : 2 ^ n ≤ (2 * m) * 2 ^ v := by
      calc 2 ^ n = 2 * 2 ^ (n - 1) := hpow_n
        _ = 2 * (2 ^ (n - 1 - v) * 2 ^ v) := by rw [hmul_half]
        _ = (2 * 2 ^ (n - 1 - v)) * 2 ^ v := by ring
        _ ≤ (2 * m) * 2 ^ v := Nat.mul_le_mul_right _ (by omega)
    rw [ha_eq] at haN
    nlinarith
  have hrk_top : rk (2 ^ n) = 2 ^ (n - 1) - m * 2 ^ v := by
    dsimp only [rk]
    rw [htop_q, htop_r]
    have h1 : (2 ^ (n - 1 - v) - 1 - m) * 2 ^ v + 2 ^ v = (2 ^ (n - 1 - v) - m) * 2 ^ v := by
      rw [← Nat.add_one_mul, show 2 ^ (n - 1 - v) - 1 - m + 1 = 2 ^ (n - 1 - v) - m by omega]
    have h2 : (2 ^ (n - 1 - v) - m) * 2 ^ v = 2 ^ (n - 1) - m * 2 ^ v := by
      rw [Nat.sub_mul, hmul_half]
    omega
  have hge_top := hge_rk (2 ^ (n - 1)) (Nat.two_pow_pos _) le_rfl
  rw [htop_val, hrk_top] at hge_top
  have hm0 : m = 0 := by
    by_contra hmne
    have : 0 < m * 2 ^ v := Nat.mul_pos (Nat.pos_of_ne_zero hmne) hv_pos
    omega
  subst hm0
  have ha_pow : a = 2 ^ v := by simpa using ha_eq
  -- Upper bound `rk (value (2^n) a b) ≤ b` by downward induction from `2^(n-1)`.
  have hle_rk : ∀ d, d < 2 ^ (n - 1) → rk (value (2 ^ n) a (2 ^ (n - 1) - d)) ≤ 2 ^ (n - 1) - d := by
    intro d
    induction d with
    | zero =>
      intro _
      rw [Nat.sub_zero, htop_val, hrk_top]
      omega
    | succ d ih =>
      intro hd
      have hnext := ih (by omega)
      set b := 2 ^ (n - 1) - (d + 1)
      have hb_pos : 0 < b := by omega
      have hb_lt : b < 2 ^ (n - 1) := by omega
      have hsucc : b + 1 = 2 ^ (n - 1) - d := by omega
      have hlt := value_step_lt ha haN hp hb_pos hb_lt
      have hgt := (value_range ha haN.le hb_pos (by omega : b ≤ 2 ^ n)).2.2 haN
      have hmon := hrk_mono _ _ hgt hlt (hrem_gt b hb_pos hb_lt.le)
        (hrem_gt (b + 1) (by omega) (by omega))
      rw [hsucc] at hmon
      omega
  refine ⟨v, hv_lt, ha_pow, ?_⟩
  intro b hb hb_le
  have hrk_eq : rk (value (2 ^ n) a b) = b := by
    have h1 := hge_rk b hb hb_le
    have h2 := hle_rk (2 ^ (n - 1) - b) (by omega)
    rw [show 2 ^ (n - 1) - (2 ^ (n - 1) - b) = b by omega] at h2
    omega
  set y := value (2 ^ n) a b
  have hy_pos : 0 < y := (value_range ha haN.le hb (by omega)).1
  have hy_rem : 2 ^ v ≤ (y - 1) % 2 ^ (v + 1) := by
    have h1 := hrem_gt b hb hb_le
    have h2 : PositiveResidue (2 ^ (v + 1)) a = 2 ^ v := by
      rw [ha_pow]
      exact positiveResidue_identity hv_pos (pow_le_pow_right₀ (by decide) (by omega))
    omega
  have hy_mod_lt := Nat.mod_lt (y - 1) (Nat.two_pow_pos (v + 1))
  have hrk_sub : (y - 1) / 2 ^ (v + 1) * 2 ^ v + ((y - 1) % 2 ^ (v + 1) - 2 ^ v) = b - 1 := by
    dsimp only [rk] at hrk_eq
    simp only [Nat.sub_zero] at hrk_eq
    omega
  have hq_eq : (b - 1) / 2 ^ v = (y - 1) / 2 ^ (v + 1) := by
    rw [← hrk_sub, Nat.mul_comm ((y - 1) / 2 ^ (v + 1)),
      Nat.mul_add_div hv_pos, Nat.div_eq_of_lt (by omega : (y - 1) % 2 ^ (v + 1) - 2 ^ v < 2 ^ v)]
    omega
  have hr_eq : (b - 1) % 2 ^ v = (y - 1) % 2 ^ (v + 1) - 2 ^ v := by
    rw [← hrk_sub, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt (by omega : (y - 1) % 2 ^ (v + 1) - 2 ^ v < 2 ^ v)]
  have hdiv := Nat.div_add_mod (y - 1) (2 ^ (v + 1))
  rw [hq_eq, hr_eq]
  rw [Nat.mul_comm (2 ^ (v + 1))] at hdiv
  omega

/-- **5-Line LD Elimination**: for `n ≥ 4` and `v + 4 ≤ n`, `2^v` cannot have period `2^(n-1)` in `A_n`. -/
theorem no_half_period_le_sub_four {n v : ℕ} (hn : 4 ≤ n) (hv : v + 4 ≤ n) :
    ¬ FirstHit (2 ^ n) (2 ^ v) (2 ^ (n - 1)) := by
  intro hp
  set a := 2 ^ v
  have ha_pos : 0 < a := Nat.two_pow_pos v
  have h16_eq : 2 ^ (v + 4) = 16 * a := by
    change 2 ^ (v + 4) = 16 * 2 ^ v
    rw [pow_add]; ring
  have h8_eq : 2 ^ (v + 3) = 8 * a := by
    change 2 ^ (v + 3) = 8 * 2 ^ v
    rw [pow_add]; ring
  have h16_le : 2 ^ (v + 4) ≤ 2 ^ n := pow_le_pow_right₀ (by decide) hv
  have h8_le : 2 ^ (v + 3) ≤ 2 ^ (n - 1) := pow_le_pow_right₀ (by decide) (by omega)
  have ha_lt_n : a < 2 ^ n := by omega
  have ha_lt_m : a < 2 ^ (v + 4) := by omega
  -- From `pigeonhole_half_period` at level `n`, `value (2^n) a (4 * a) = 8 * a`.
  obtain ⟨v', _, hv_eq, hform_n⟩ := pigeonhole_half_period (by omega) ha_pos ha_lt_n hp
  have hv_same : v' = v := by
    have : 2 ^ v = 2 ^ v' := hv_eq
    exact ((Nat.pow_right_injective (by decide : 1 < 2)) this).symm
  subst v'
  have h4a_n : value (2 ^ n) a (4 * a) = 8 * a := by
    have hf := hform_n (4 * a) (by omega) (by omega)
    have hq : (4 * a - 1) / a = 3 := by
      have h1 : 4 * a - 1 = a * 3 + (a - 1) := by omega
      rw [h1, Nat.mul_add_div ha_pos, Nat.div_eq_of_lt (by omega : a - 1 < a)]
    have hr : (4 * a - 1) % a = a - 1 := by
      have h1 : 4 * a - 1 = 3 * a + (a - 1) := by omega
      rw [h1, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt (by omega : a - 1 < a)]
    have hp1 : 2 ^ (v + 1) = 2 * a := by rw [pow_succ, Nat.mul_comm]
    rw [hq, hr, hp1] at hf
    omega
  -- Project to `m := v + 4`: `value (16a) a (4a) = 8a < 16a`, so `FirstHit (16a) a (8a)`.
  have h4a_m : value (2 ^ (v + 4)) a (4 * a) = 8 * a := by
    have hproj := value_proj_le hv ha_pos ha_lt_n.le (by omega : 0 < 4 * a) (by omega)
    rw [h4a_n, positiveResidue_identity ha_pos ha_lt_m.le,
      positiveResidue_identity (by omega : 0 < 4 * a) (by omega),
      positiveResidue_identity (by omega : 0 < 8 * a) (by omega)] at hproj
    exact hproj.symm
  have hp_m : FirstHit (2 ^ (v + 4)) a (2 ^ (v + 3)) := by
    obtain ⟨pm, hpm⟩ := firstHit_any_row (N := 2 ^ (v + 4)) ha_pos ha_lt_m.le
    obtain ⟨tm, _, rfl⟩ := firstHit_eq_two_pow ha_pos ha_lt_m.le hpm
    have hlt_top := firstHit_lt_top_of_lt ha_pos ha_lt_m hpm
    have htm_le : tm ≤ v + 3 := by
      have := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp hlt_top
      omega
    have htm_gt : v + 2 < tm := by
      by_contra! hle
      have h4_eq : 2 ^ (v + 2) = 4 * a := by change 2 ^ (v + 2) = 4 * 2 ^ v; rw [pow_add]; ring
      have hdvd : 2 ^ tm ∣ 4 * a := h4_eq ▸ pow_dvd_pow 2 hle
      have htop := (hit_iff_dvd ha_pos ha_lt_m.le hpm (by omega : 0 < 4 * a) (by omega)).mpr hdvd
      omega
    have : tm = v + 3 := by omega
    rwa [this] at hpm
  -- Apply `pigeonhole_half_period` at level `v + 4` (`N = 16a`, period `8a`).
  obtain ⟨v'', _, hv''_eq, hform_m⟩ := pigeonhole_half_period (n := v + 4) (by omega) ha_pos ha_lt_m
    (by simpa [show v + 4 - 1 = v + 3 by omega] using hp_m)
  have hv''_same : v'' = v :=
    ((Nat.pow_right_injective (by decide : 1 < 2)) hv''_eq).symm
  subst v''
  have hp1 : 2 ^ (v + 1) = 2 * a := by rw [pow_succ, Nat.mul_comm]
  have h8_eq' : 2 ^ (v + 4 - 1) = 8 * a := by simpa [show v + 4 - 1 = v + 3 by omega] using h8_eq
  have hmul_aa : value (2 ^ (v + 4)) a a = 2 * a := by
    have hf := hform_m a ha_pos (by omega)
    rw [Nat.div_eq_of_lt (by omega : a - 1 < a), Nat.mod_eq_of_lt (by omega : a - 1 < a)] at hf
    omega
  have hmul_aa1 : value (2 ^ (v + 4)) a (a + 1) = 3 * a + 1 := by
    have hf := hform_m (a + 1) (by omega) (by omega)
    rw [show a + 1 - 1 = a by omega, Nat.div_self ha_pos, Nat.mod_self, hp1] at hf
    omega
  have hmul_a2a : value (2 ^ (v + 4)) a (2 * a) = 4 * a := by
    have hf := hform_m (2 * a) (by omega) (by omega)
    have h1 : 2 * a - 1 = a * 1 + (a - 1) := by omega
    rw [h1, Nat.mul_add_div ha_pos, Nat.div_eq_of_lt (by omega : a - 1 < a),
      Nat.mul_comm a 1, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt (by omega : a - 1 < a), hp1] at hf
    omega
  -- `(2a) * (a + 1) = 3a + 1` via row recurrence on `a`.
  have h2a_a1 : value (2 ^ (v + 4)) (2 * a) (a + 1) = 3 * a + 1 := by
    have hnext := (value_source (2 ^ (v + 4))).next ha_pos ha_lt_m ha_pos (by omega : a < 2 ^ (v + 4))
    rw [hmul_aa, hmul_aa1] at hnext
    exact hnext.symm
  -- Hence `(2a) * a = 3a`.
  have h2a_a : value (2 ^ (v + 4)) (2 * a) a = 3 * a := by
    obtain ⟨p2, hp2⟩ := firstHit_any_row (N := 2 ^ (v + 4)) (by omega : 0 < 2 * a) (by omega)
    have hp2_gt : a + 1 ≤ p2 := by
      by_contra! hlt
      obtain ⟨t2, _, rfl⟩ := firstHit_eq_two_pow (by omega : 0 < 2 * a) (by omega) hp2
      have hle_a : 2 ^ t2 ≤ a := by
        have h1 : t2 ≤ v := by
          by_contra! hg
          have : 2 ^ (v + 1) ≤ 2 ^ t2 := pow_le_pow_right₀ (by decide) hg
          omega
        exact pow_le_pow_right₀ (by decide) h1
      have htop := (hit_iff_dvd (by omega : 0 < 2 * a) (by omega) hp2 ha_pos (by omega)).mpr
        (pow_dvd_pow 2 ((Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp hle_a))
      have hnext := (value_source (2 ^ (v + 4))).next (by omega : 0 < 2 * a) (by omega) ha_pos (by omega)
      rw [htop, (value_source (2 ^ (v + 4))).top (by omega) (by omega)] at hnext
      omega
    have hlo := add_le_value_of_le_period (by omega : 0 < 2 * a) (by omega) hp2 ha_pos (by omega)
    have hhi := value_step_lt (by omega : 0 < 2 * a) (by omega) hp2 ha_pos (by omega : a < p2)
    rw [h2a_a1] at hhi
    omega
  -- `(3a) * (2a + 1) = 3a + 1 = (3a) * 1`, forcing `p(3a) ∣ 4a`, so `(3a) * (4a) = 16a`.
  have h3a_4a : value (2 ^ (v + 4)) (3 * a) (4 * a) = 2 ^ (v + 4) := by
    have hstep := (value_source (2 ^ (v + 4))).next (by omega : 0 < 2 * a) (by omega) ha_pos (by omega)
    rw [h2a_a, h2a_a1] at hstep
    obtain ⟨p3, hp3⟩ := firstHit_any_row (N := 2 ^ (v + 4)) (by omega : 0 < 3 * a) (by omega)
    obtain ⟨t3, _, rfl⟩ := firstHit_eq_two_pow (by omega : 0 < 3 * a) (by omega) hp3
    have hp3_le : 2 ^ t3 ≤ 2 * a := by
      by_contra! hgt
      have hlt := value_strictMono_of_firstHit (by omega : 0 < 3 * a) (by omega) hp3
        (by omega : 0 < 1) (by omega : 1 < 2 * a + 1) (by omega)
      rw [(value_source (2 ^ (v + 4))).first (by omega : 0 < 3 * a) (by omega)] at hlt
      omega
    have hdvd : 2 ^ t3 ∣ 4 * a := by
      have h1 : t3 ≤ v + 1 := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp (by omega)
      have h2 : 2 ^ (v + 2) = 4 * a := by change 2 ^ (v + 2) = 4 * 2 ^ v; rw [pow_add]; ring
      exact h2 ▸ pow_dvd_pow 2 (by omega : t3 ≤ v + 2)
    exact (hit_iff_dvd (by omega : 0 < 3 * a) (by omega) hp3 (by omega : 0 < 4 * a) (by omega)).mpr hdvd
  -- Now apply LD twice to compute `(2a) * (4a)` two ways: `16a` vs `8a`.
  have h2a_2a : value (2 ^ (v + 4)) (2 * a) (2 * a) = 4 * a := by
    calc value (2 ^ (v + 4)) (2 * a) (2 * a)
        = value (2 ^ (v + 4)) (value (2 ^ (v + 4)) a a) (value (2 ^ (v + 4)) a a) := by rw [hmul_aa]
      _ = value (2 ^ (v + 4)) a (value (2 ^ (v + 4)) a a) :=
          (dyadic_left_distrib (v + 4) ha_pos ha_lt_m.le ha_pos ha_lt_m.le ha_pos ha_lt_m.le).symm
      _ = value (2 ^ (v + 4)) a (2 * a) := by rw [hmul_aa]
      _ = 4 * a := hmul_a2a
  have hway1 : value (2 ^ (v + 4)) (2 * a) (4 * a) = 2 ^ (v + 4) := by
    calc value (2 ^ (v + 4)) (2 * a) (4 * a)
        = value (2 ^ (v + 4)) (2 * a) (value (2 ^ (v + 4)) a (2 * a)) := by rw [hmul_a2a]
      _ = value (2 ^ (v + 4)) (value (2 ^ (v + 4)) (2 * a) a)
            (value (2 ^ (v + 4)) (2 * a) (2 * a)) :=
          dyadic_left_distrib (v + 4) (by omega) (by omega) ha_pos ha_lt_m.le (by omega) (by omega)
      _ = value (2 ^ (v + 4)) (3 * a) (4 * a) := by rw [h2a_a, h2a_2a]
      _ = 2 ^ (v + 4) := h3a_4a
  have hway2 : value (2 ^ (v + 4)) (2 * a) (4 * a) = 8 * a := by
    calc value (2 ^ (v + 4)) (2 * a) (4 * a)
        = value (2 ^ (v + 4)) (value (2 ^ (v + 4)) a a) (value (2 ^ (v + 4)) a (2 * a)) := by
            rw [hmul_aa, hmul_a2a]
      _ = value (2 ^ (v + 4)) a (value (2 ^ (v + 4)) a (2 * a)) :=
          (dyadic_left_distrib (v + 4) ha_pos ha_lt_m.le ha_pos ha_lt_m.le (by omega) (by omega)).symm
      _ = value (2 ^ (v + 4)) a (4 * a) := by rw [hmul_a2a]
      _ = 8 * a := h4a_m
  omega

/-- **All-`n` Laver Period Classification Above `2^(n-2)`**:
    For every `n ≥ 4` and every `1 ≤ a ≤ 2^n`, if `value (2^n) a (2^(n-2)) < 2^n`
    (equivalently `p_n(a) > 2^(n-2)`), then `a ∈ {2^(n-3), 2^(n-2), 2^(n-1), 2^n}`. -/
theorem live_at_sub_two_subset {n a : ℕ} (hn : 4 ≤ n) (ha : 0 < a) (haN : a ≤ 2 ^ n)
    (hlive : value (2 ^ n) a (2 ^ (n - 2)) < 2 ^ n) :
    a = 2 ^ (n - 3) ∨ a = 2 ^ (n - 2) ∨ a = 2 ^ (n - 1) ∨ a = 2 ^ n := by
  rcases haN.eq_or_lt with rfl | ha_lt
  · exact Or.inr (Or.inr (Or.inr rfl))
  · obtain ⟨p, hp⟩ := firstHit_any_row ha haN
    obtain ⟨t, _, rfl⟩ := firstHit_eq_two_pow ha haN hp
    have hlt_top := firstHit_lt_top_of_lt ha ha_lt hp
    have ht_le : t ≤ n - 1 := by
      have := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp hlt_top
      omega
    have ht_gt : n - 2 < t := by
      by_contra! hle
      have htop := (hit_iff_dvd ha haN hp (Nat.two_pow_pos _) (pow_le_pow_right₀ (by decide) (by omega))).mpr
        (pow_dvd_pow 2 hle)
      omega
    have ht_eq : t = n - 1 := by omega
    subst ht_eq
    obtain ⟨v, hv_lt, rfl, _⟩ := pigeonhole_half_period (by omega) ha ha_lt hp
    have hv_ge : n - 3 ≤ v := by
      by_contra! hlt
      exact no_half_period_le_sub_four hn (by omega) hp
    have hcases : v = n - 3 ∨ v = n - 2 ∨ v = n - 1 := by omega
    rcases hcases with rfl | rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inl rfl))

end LaverPeriodClassification

/-! ## Section 4. All-`n` Laver-Table Parity Law and Unconditional Upper-Band Invariance -/

section AllNParityAndUnconditionalUpperBand

/-- Period-doubling upper bound in terms of `value`: if `value (2^n) a (2^r) = 2^n`, then
    `value (2^(n+1)) a (2^(r+1)) = 2^(n+1)`. -/
theorem hit_next_double {n a r : ℕ} (ha : 0 < a) (haN : a ≤ 2 ^ n) (hr : r ≤ n)
    (hhit : value (2 ^ n) a (2 ^ r) = 2 ^ n) :
    value (2 ^ (n + 1)) a (2 ^ (r + 1)) = 2 ^ (n + 1) := by
  have haN1 : a ≤ 2 ^ (n + 1) := haN.trans (pow_le_pow_right₀ (by decide) (Nat.le_succ n))
  obtain ⟨p1, hp1⟩ := firstHit_any_row (N := 2 ^ n) ha haN
  obtain ⟨t1, _, rfl⟩ := firstHit_eq_two_pow ha haN hp1
  have hdvd1 : 2 ^ t1 ∣ 2 ^ r :=
    (hit_iff_dvd ha haN hp1 (Nat.two_pow_pos r) (pow_le_pow_right₀ (by decide) hr)).mp hhit
  have ht1_le : t1 ≤ r :=
    (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp (Nat.le_of_dvd (Nat.two_pow_pos r) hdvd1)
  obtain ⟨p2, hp2⟩ := firstHit_any_row (N := 2 ^ (n + 1)) ha haN1
  obtain ⟨t2, _, rfl⟩ := firstHit_eq_two_pow ha haN1 hp2
  have heval1 : evalL n (shiftWord (a - 1)) = a := by
    rw [shiftWord_eval, Nat.sub_add_cancel ha]; exact positiveResidue_identity ha haN
  have heval2 : evalL (n + 1) (shiftWord (a - 1)) = a := by
    rw [shiftWord_eval, Nat.sub_add_cancel ha]; exact positiveResidue_identity ha haN1
  have hnext : 2 ^ t2 ≤ 2 * 2 ^ t1 := by
    have hp1' : FirstHit (2 ^ n) (evalL n (shiftWord (a - 1))) (2 ^ t1) := by rwa [heval1]
    have hp2' : FirstHit (2 ^ (n + 1)) (evalL (n + 1) (shiftWord (a - 1))) (2 ^ t2) := by rwa [heval2]
    exact period_next hp1' hp2'
  have ht2_le : t2 ≤ r + 1 := by
    have h1 : 2 ^ t2 ≤ 2 ^ (t1 + 1) := by rw [pow_succ, Nat.mul_comm]; exact hnext
    have h2 : t2 ≤ t1 + 1 := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp h1
    omega
  exact (hit_iff_dvd ha haN1 hp2 (Nat.two_pow_pos (r + 1))
    (pow_le_pow_right₀ (by decide) (by omega))).mpr (pow_dvd_pow 2 ht2_le)

/-- Period monotonicity across levels: `value (2^(n+1)) a b = 2^(n+1)` implies
    `value (2^n) a b = 2^n` when `a, b ≤ 2^n`. -/
theorem hit_prev_of_hit {n a b : ℕ} (ha : 0 < a) (haN : a ≤ 2 ^ n) (hb : 0 < b) (hbN : b ≤ 2 ^ n)
    (hhit : value (2 ^ (n + 1)) a b = 2 ^ (n + 1)) :
    value (2 ^ n) a b = 2 ^ n := by
  have haN1 : a ≤ 2 ^ (n + 1) := haN.trans (pow_le_pow_right₀ (by decide) (Nat.le_succ n))
  have hbN1 : b ≤ 2 ^ (n + 1) := hbN.trans (pow_le_pow_right₀ (by decide) (Nat.le_succ n))
  have hproj := value_proj_le (Nat.le_succ n) ha haN1 hb hbN1
  rw [hhit, positiveResidue_identity ha haN, positiveResidue_identity hb hbN] at hproj
  have htop : PositiveResidue (2 ^ n) (2 ^ (n + 1)) = 2 ^ n := by
    unfold PositiveResidue
    have hpow : 2 ^ (n + 1) = 2 * 2 ^ n := by rw [pow_succ, Nat.mul_comm]
    have hpos : 0 < 2 ^ n := Nat.two_pow_pos n
    have h1 : 2 ^ (n + 1) - 1 = 1 * 2 ^ n + (2 ^ n - 1) := by omega
    rw [h1, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt (by omega : 2 ^ n - 1 < 2 ^ n)]
    omega
  rw [htop] at hproj
  exact hproj.symm

/-- If `value (2^n) a (2^r) = 2^n` and `b₁ ≡ b₂ (mod 2^r)` (with `b₁, b₂ ∈ [1, 2^n]`), then
    `value (2^n) a b₁ = value (2^n) a b₂`. -/
theorem value_eq_of_mod_hit {n a r b₁ b₂ : ℕ} (ha : 0 < a) (haN : a < 2 ^ n) (hr : r ≤ n)
    (hhit : value (2 ^ n) a (2 ^ r) = 2 ^ n)
    (hb₁ : 0 < b₁) (hb₁N : b₁ ≤ 2 ^ n) (hb₂ : 0 < b₂) (hb₂N : b₂ ≤ 2 ^ n)
    (hmod : b₁ % 2 ^ r = b₂ % 2 ^ r) :
    value (2 ^ n) a b₁ = value (2 ^ n) a b₂ := by
  obtain ⟨p, hp⟩ := firstHit_any_row ha haN.le
  have hdvd : p ∣ 2 ^ r :=
    (hit_iff_dvd ha haN.le hp (Nat.two_pow_pos r) (pow_le_pow_right₀ (by decide) hr)).mp hhit
  obtain ⟨m, hm⟩ := hdvd
  suffices h : ∀ x y, 0 < x → x ≤ y → y ≤ 2 ^ n → x % 2 ^ r = y % 2 ^ r →
      value (2 ^ n) a x = value (2 ^ n) a y by
    rcases le_total b₁ b₂ with hle | hle
    · exact h b₁ b₂ hb₁ hle hb₂N hmod
    · exact (h b₂ b₁ hb₂ hle hb₁N hmod.symm).symm
  intro x y hx hxy hy hxy_mod
  have hdvd_diff : 2 ^ r ∣ y - x := by
    have h1 := Nat.div_add_mod x (2 ^ r)
    have h2 := Nat.div_add_mod y (2 ^ r)
    refine ⟨y / 2 ^ r - x / 2 ^ r, ?_⟩
    have hq : x / 2 ^ r ≤ y / 2 ^ r := Nat.div_le_div_right hxy
    rw [Nat.mul_sub_left_distrib]
    omega
  obtain ⟨q, hq⟩ := hdvd_diff
  have heq : y = x + (q * m) * p := by
    have : q * m * p = 2 ^ r * q := by rw [hm]; ring
    omega
  rw [heq]
  exact (value_add_mul_period ha haN hp hx (by omega)).symm

/-- Converting `PositiveResidue m x = y` (with `1 ≤ y < m`) into `x % m = y % m`. -/
private theorem mod_eq_of_positiveResidue {m x y : ℕ} (hm : 0 < m) (hx : 0 < x)
    (hy : 0 < y) (_hy_lt : y < m) (h : PositiveResidue m x = y) :
    x % m = y % m := by
  unfold PositiveResidue at h
  have hm_lt := Nat.mod_lt (x - 1) hm
  have h1 : (x - 1) % m = y - 1 := by omega
  have hdiv := Nat.div_add_mod (x - 1) m
  have hx_eq : x = ((x - 1) / m) * m + y := by rw [Nat.mul_comm] at hdiv; omega
  rw [hx_eq, Nat.mul_add_mod_self_right]

/-- Helper: if `2^r ∣ 2^s` and `r ≤ s`, write `2^s = (q - 1) * 2^r + 2^r`. -/
private theorem two_pow_sub_mod {r s c : ℕ} (hrs : r ≤ s) (_hc : c < 2 ^ r) :
    (2 ^ s - 2 ^ r + c) % 2 ^ r = c % 2 ^ r := by
  obtain ⟨q, hq⟩ := pow_dvd_pow 2 hrs
  have hpos_r : 0 < 2 ^ r := Nat.two_pow_pos r
  have hpos_s : 0 < 2 ^ s := Nat.two_pow_pos s
  have hq_pos : 0 < q := by
    by_contra! h0
    have hq0 : q = 0 := by omega
    rw [hq0, Nat.mul_zero] at hq; omega
  have hq' : 2 ^ s = (q - 1) * 2 ^ r + 2 ^ r := by
    rw [hq, Nat.mul_comm, ← Nat.add_one_mul, Nat.sub_add_cancel hq_pos]
  have h1 : 2 ^ s - 2 ^ r + c = (q - 1) * 2 ^ r + c := by omega
  rw [h1, Nat.mul_add_mod_self_right]

/-- If `a < 2^n`, `p_n(a) = 2^(r+1)`, and `value (2^(n-1)) a (2^r) = 2^(n-1)`, then
    `value (2^n) a (2^r) = 2^(n-1)`. -/
theorem value_half_of_firstHit_double {n a r : ℕ} (hn : 1 ≤ n) (ha : 0 < a) (haN : a < 2 ^ (n - 1))
    (hr : r + 1 ≤ n)
    (hp : FirstHit (2 ^ n) a (2 ^ (r + 1)))
    (hhit_prev : value (2 ^ (n - 1)) a (2 ^ r) = 2 ^ (n - 1)) :
    value (2 ^ n) a (2 ^ r) = 2 ^ (n - 1) := by
  have hpow : 2 ^ n = 2 * 2 ^ (n - 1) := by
    conv_lhs => rw [show n = (n - 1) + 1 by omega, pow_succ, Nat.mul_comm]
  have hr_le : 2 ^ r ≤ 2 ^ (n - 1) := pow_le_pow_right₀ (by decide) (by omega)
  have hproj := value_proj_le (show n - 1 ≤ n by omega) ha (by omega) (Nat.two_pow_pos r) (by omega)
  rw [positiveResidue_identity ha haN.le, positiveResidue_identity (Nat.two_pow_pos r) hr_le,
    hhit_prev] at hproj
  obtain ⟨hv_pos, hv_le, _⟩ := value_range ha (by omega : a ≤ 2 ^ n) (Nat.two_pow_pos r) (by omega)
  have hne_top : value (2 ^ n) a (2 ^ r) ≠ 2 ^ n := by
    intro heq
    have hd := (hit_iff_dvd ha (by omega) hp (Nat.two_pow_pos r) (by omega)).mp heq
    have hle := Nat.le_of_dvd (Nat.two_pow_pos r) hd
    have hlt : 2 ^ r < 2 ^ (r + 1) := Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self r)
    omega
  unfold PositiveResidue at hproj
  set v := value (2 ^ n) a (2 ^ r)
  have hmod : (v - 1) % 2 ^ (n - 1) = 2 ^ (n - 1) - 1 := by omega
  have hdiv := Nat.div_add_mod (v - 1) (2 ^ (n - 1))
  have hq_lt : (v - 1) / 2 ^ (n - 1) < 2 := by
    by_contra! hge
    have h1 : 2 ^ (n - 1) * 2 ≤ 2 ^ (n - 1) * ((v - 1) / 2 ^ (n - 1)) :=
      Nat.mul_le_mul_left _ hge
    omega
  have hq_zero : (v - 1) / 2 ^ (n - 1) = 0 := by
    rcases Nat.eq_zero_or_pos ((v - 1) / 2 ^ (n - 1)) with h0 | hpos
    · exact h0
    · exfalso
      have hq1 : (v - 1) / 2 ^ (n - 1) = 1 := by omega
      rw [hq1, Nat.mul_one, hmod] at hdiv
      omega
  rw [hq_zero, Nat.mul_zero, Nat.zero_add, hmod] at hdiv
  omega

/-- **Lemma 0 (Upper-Half Shift Isomorphism)**: for `m ≥ 1`, `1 ≤ x < 2^(m-1)`, `1 ≤ b ≤ 2^m`,
    `value (2^m) (2^(m-1) + x) b = 2^(m-1) + value (2^(m-1)) x (PositiveResidue (2^(m-1)) b)`. -/
theorem value_upper_half_shift {m x b : ℕ} (hm : 1 ≤ m) (hx : 0 < x) (hx_lt : x < 2 ^ (m - 1))
    (hb : 0 < b) (hb_le : b ≤ 2 ^ m) :
    value (2 ^ m) (2 ^ (m - 1) + x) b =
      2 ^ (m - 1) + value (2 ^ (m - 1)) x (PositiveResidue (2 ^ (m - 1)) b) := by
  have hpow : 2 ^ m = 2 * 2 ^ (m - 1) := by
    conv_lhs => rw [show m = (m - 1) + 1 by omega, pow_succ, Nat.mul_comm]
  have ha_pos : 0 < 2 ^ (m - 1) + x := by omega
  have ha_lt : 2 ^ (m - 1) + x < 2 ^ m := by omega
  obtain ⟨_, hv_le, hv_gt⟩ := value_range ha_pos ha_lt.le hb hb_le
  have hv_gt_half : 2 ^ (m - 1) < value (2 ^ m) (2 ^ (m - 1) + x) b := by
    have := hv_gt ha_lt; omega
  have hproj := value_proj_le (show m - 1 ≤ m by omega) ha_pos ha_lt.le hb hb_le
  have hres_a : PositiveResidue (2 ^ (m - 1)) (2 ^ (m - 1) + x) = x := by
    unfold PositiveResidue
    have h1 : 2 ^ (m - 1) + x - 1 = 1 * 2 ^ (m - 1) + (x - 1) := by omega
    rw [h1, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt (by omega : x - 1 < 2 ^ (m - 1))]
    omega
  rw [hres_a] at hproj
  set v := value (2 ^ m) (2 ^ (m - 1) + x) b
  have hres_v : PositiveResidue (2 ^ (m - 1)) v = v - 2 ^ (m - 1) := by
    unfold PositiveResidue
    have h1 : v - 1 = 1 * 2 ^ (m - 1) + (v - 2 ^ (m - 1) - 1) := by omega
    rw [h1, Nat.mul_add_mod_self_right,
      Nat.mod_eq_of_lt (by omega : v - 2 ^ (m - 1) - 1 < 2 ^ (m - 1))]
    omega
  rw [hres_v] at hproj
  omega

/-- Upper-half shift preserves `FirstHit`. -/
theorem firstHit_upper_half_shift {m x p : ℕ} (hm : 1 ≤ m) (hx : 0 < x) (hx_lt : x < 2 ^ (m - 1)) :
    FirstHit (2 ^ m) (2 ^ (m - 1) + x) p ↔ FirstHit (2 ^ (m - 1)) x p := by
  have hpow : 2 ^ m = 2 * 2 ^ (m - 1) := by
    conv_lhs => rw [show m = (m - 1) + 1 by omega, pow_succ, Nat.mul_comm]
  have ha_pos : 0 < 2 ^ (m - 1) + x := by omega
  have ha_lt : 2 ^ (m - 1) + x < 2 ^ m := by omega
  constructor
  · intro hp
    obtain ⟨p', hp'⟩ := firstHit_any_row (N := 2 ^ (m - 1)) hx hx_lt.le
    have hp'_le : p' ≤ 2 ^ (m - 1) :=
      Nat.le_of_dvd (Nat.two_pow_pos _) ((topColumn_iff_periods_dvd _).mp (dyadic_top _) x p' hx hx_lt.le hp')
    have hhit_m : value (2 ^ m) (2 ^ (m - 1) + x) p' = 2 ^ m := by
      rw [value_upper_half_shift hm hx hx_lt hp'.1 (by omega),
        positiveResidue_identity hp'.1 hp'_le,
        (hit_iff_dvd hx hx_lt.le hp' hp'.1 hp'_le).mpr dvd_rfl]
      omega
    have hdvd1 : p ∣ p' := (hit_iff_dvd ha_pos ha_lt.le hp hp'.1 (by omega)).mp hhit_m
    have hp_le : p ≤ p' := Nat.le_of_dvd hp'.1 hdvd1
    have hhit_sub : value (2 ^ (m - 1)) x p = 2 ^ (m - 1) := by
      have hm_top := (hit_iff_dvd ha_pos ha_lt.le hp hp.1 (by omega)).mpr dvd_rfl
      rw [value_upper_half_shift hm hx hx_lt hp.1 (by omega),
        positiveResidue_identity hp.1 (hp_le.trans hp'_le)] at hm_top
      omega
    have hdvd2 : p' ∣ p := (hit_iff_dvd hx hx_lt.le hp' hp.1 (hp_le.trans hp'_le)).mp hhit_sub
    have hpeq : p = p' := le_antisymm hp_le (Nat.le_of_dvd hp.1 hdvd2)
    rwa [hpeq]
  · intro hp'
    obtain ⟨pm, hpm⟩ := firstHit_any_row (N := 2 ^ m) ha_pos ha_lt.le
    have hp_le1 : p ≤ 2 ^ (m - 1) :=
      Nat.le_of_dvd (Nat.two_pow_pos _) ((topColumn_iff_periods_dvd _).mp (dyadic_top _) x p hx hx_lt.le hp')
    have hhit_m : value (2 ^ m) (2 ^ (m - 1) + x) p = 2 ^ m := by
      rw [value_upper_half_shift hm hx hx_lt hp'.1 (by omega),
        positiveResidue_identity hp'.1 hp_le1,
        (hit_iff_dvd hx hx_lt.le hp' hp'.1 hp_le1).mpr dvd_rfl]
      omega
    have hdvd1 : pm ∣ p := (hit_iff_dvd ha_pos ha_lt.le hpm hp'.1 (by omega)).mp hhit_m
    have hpm_le : pm ≤ p := Nat.le_of_dvd hp'.1 hdvd1
    have hhit_sub : value (2 ^ (m - 1)) x pm = 2 ^ (m - 1) := by
      have hm_top := (hit_iff_dvd ha_pos ha_lt.le hpm hpm.1 (by omega)).mpr dvd_rfl
      rw [value_upper_half_shift hm hx hx_lt hpm.1 (by omega),
        positiveResidue_identity hpm.1 (hpm_le.trans hp_le1)] at hm_top
      omega
    have hdvd2 : p ∣ pm := (hit_iff_dvd hx hx_lt.le hp' hpm.1 (hpm_le.trans hp_le1)).mp hhit_sub
    have hpeq : pm = p := le_antisymm hpm_le (Nat.le_of_dvd hpm.1 hdvd2)
    rwa [← hpeq]

/-- Iterated upper-half shift: for `1 ≤ k ≤ m` and `1 ≤ r < 2^k`,
    `FirstHit (2^m) (2^m - 2^k + r) p ↔ FirstHit (2^k) r p`. -/
theorem firstHit_sub_pow_shift {m k r p : ℕ} (_hk : 1 ≤ k) (hkm : k ≤ m)
    (hr : 0 < r) (hr_lt : r < 2 ^ k) :
    FirstHit (2 ^ m) (2 ^ m - 2 ^ k + r) p ↔ FirstHit (2 ^ k) r p := by
  induction hkm with
  | refl =>
    rw [Nat.sub_self, Nat.zero_add]
  | @step m' hkm' ih =>
    have hpow : 2 ^ (m' + 1) = 2 ^ m' + 2 ^ m' := by rw [pow_succ, Nat.mul_two]
    have hle : 2 ^ k ≤ 2 ^ m' := pow_le_pow_right₀ (by decide) hkm'
    have hdecomp : 2 ^ (m' + 1) - 2 ^ k + r = 2 ^ m' + (2 ^ m' - 2 ^ k + r) := by omega
    rw [hdecomp]
    have hsh := firstHit_upper_half_shift (m := m' + 1) (x := 2 ^ m' - 2 ^ k + r) (p := p)
      (by omega) (by omega) (by simp only [Nat.add_sub_cancel]; omega)
    simp only [Nat.add_sub_cancel] at hsh
    exact hsh.trans ih

/-- Corollary: for `1 ≤ k ≤ m` and `1 ≤ r < 2^k`, `value (2^m) (2^m - 2^k + r) (2^(k-1)) = 2^m`. -/
theorem hit_sub_pow_of_lt {m k r : ℕ} (hk : 1 ≤ k) (hkm : k ≤ m)
    (hr : 0 < r) (hr_lt : r < 2 ^ k) :
    value (2 ^ m) (2 ^ m - 2 ^ k + r) (2 ^ (k - 1)) = 2 ^ m := by
  obtain ⟨p, hp⟩ := firstHit_any_row (N := 2 ^ k) hr hr_lt.le
  obtain ⟨t, _, rfl⟩ := firstHit_eq_two_pow hr hr_lt.le hp
  have hlt := firstHit_lt_top_of_lt hr hr_lt hp
  have ht_le : t ≤ k - 1 := by
    have := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp hlt
    omega
  have hp_m := (firstHit_sub_pow_shift hk hkm hr hr_lt).mpr hp
  have hle_k : 2 ^ k ≤ 2 ^ m := pow_le_pow_right₀ (by decide) hkm
  exact (hit_iff_dvd (by omega) (by omega) hp_m (Nat.two_pow_pos _)
    (pow_le_pow_right₀ (by decide) (by omega))).mpr (pow_dvd_pow 2 ht_le)

/-- **Lemma 0.3 (Half-Boundary Period Law)**: for `m ≥ 2` and `j ≤ m - 2`, letting `a = 2^(m-1) - 2^j`:
    `value (2^m) a b = a + b` for all `1 ≤ b ≤ 2^j`, and `FirstHit (2^m) a (2^(j+1))`. -/
theorem value_half_sub_two_pow {m j b : ℕ} (hm : 2 ≤ m) (hj : j ≤ m - 2)
    (hb : 0 < b) (hb_le : b ≤ 2 ^ j) :
    value (2 ^ m) (2 ^ (m - 1) - 2 ^ j) b = 2 ^ (m - 1) - 2 ^ j + b := by
  have hj_lt : 2 ^ j < 2 ^ (m - 1) := Nat.pow_lt_pow_right (by decide) (by omega)
  have hpow : 2 ^ m = 2 * 2 ^ (m - 1) := by
    conv_lhs => rw [show m = (m - 1) + 1 by omega, pow_succ, Nat.mul_comm]
  set a := 2 ^ (m - 1) - 2 ^ j
  have ha_pos : 0 < a := by omega
  have ha_lt : a < 2 ^ m := by omega
  induction b with
  | zero => omega
  | succ b ih =>
    cases b with
    | zero => exact (value_source (2 ^ m)).first ha_pos ha_lt
    | succ b =>
      have hprev := ih (by omega) (by omega)
      rw [(value_source (2 ^ m)).next ha_pos ha_lt (by omega) (by omega), hprev]
      set c := a + (b + 1)
      have hj_pos : 1 ≤ j := by
        by_contra! h0
        have hj0 : j = 0 := by omega
        subst hj0; simp at hb_le
      have hhit_prev : value (2 ^ (m - 1)) c (2 ^ (j - 1)) = 2 ^ (m - 1) :=
        hit_sub_pow_of_lt hj_pos (by omega : j ≤ m - 1) (by omega) (by omega)
      have hhit_m : value (2 ^ m) c (2 ^ j) = 2 ^ m := by
        have h1 := hit_next_double (n := m - 1) (a := c) (r := j - 1) (by omega) (by omega)
          (by omega) hhit_prev
        rwa [show m - 1 + 1 = m by omega, show j - 1 + 1 = j by omega] at h1
      have hdvd_a : 2 ^ j ∣ a := by
        have h1 : 2 ^ j ∣ 2 ^ (m - 1) := pow_dvd_pow 2 (by omega)
        exact Nat.dvd_sub h1 dvd_rfl
      have hmod : (a + 1) % 2 ^ j = 1 % 2 ^ j := by
        obtain ⟨q, hq⟩ := hdvd_a
        rw [hq, Nat.mul_comm, Nat.mul_add_mod_self_right]
      rw [value_eq_of_mod_hit (by omega) (by omega) (by omega : j ≤ m) hhit_m
        (by omega) (by omega) (by omega) (by omega) hmod,
        (value_source (2 ^ m)).first (by omega) (by omega)]
      omega

theorem firstHit_half_sub_two_pow {m j : ℕ} (hm : 2 ≤ m) (hj : j ≤ m - 2) :
    FirstHit (2 ^ m) (2 ^ (m - 1) - 2 ^ j) (2 ^ (j + 1)) := by
  have hj_lt : 2 ^ j < 2 ^ (m - 1) := Nat.pow_lt_pow_right (by decide) (by omega)
  have hpow : 2 ^ m = 2 * 2 ^ (m - 1) := by
    conv_lhs => rw [show m = (m - 1) + 1 by omega, pow_succ, Nat.mul_comm]
  have hj_pos : 0 < 2 ^ j := Nat.two_pow_pos j
  set a := 2 ^ (m - 1) - 2 ^ j
  have ha_pos : 0 < a := by omega
  have ha_lt1 : a < 2 ^ (m - 1) := by omega
  have ha_lt : a < 2 ^ m := by omega
  -- In A_{m-1}, `p_{m-1}(a) ≤ 2^(m-1) - a = 2^j`, hence `p_{m-1}(a) ∣ 2^j`.
  obtain ⟨p1, hp1⟩ := firstHit_any_row (N := 2 ^ (m - 1)) ha_pos ha_lt1.le
  obtain ⟨t1, _, rfl⟩ := firstHit_eq_two_pow ha_pos ha_lt1.le hp1
  have hp1_le : 2 ^ t1 ≤ 2 ^ j := by
    have := firstHit_le_sub ha_pos ha_lt1 hp1; omega
  have ht1_le : t1 ≤ j := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp hp1_le
  have hhit1 : value (2 ^ (m - 1)) a (2 ^ j) = 2 ^ (m - 1) :=
    (hit_iff_dvd ha_pos ha_lt1.le hp1 (Nat.two_pow_pos j) hj_lt.le).mpr (pow_dvd_pow 2 ht1_le)
  have hhit_m : value (2 ^ m) a (2 ^ (j + 1)) = 2 ^ m := by
    have h1 := hit_next_double (n := m - 1) ha_pos ha_lt1.le (by omega) hhit1
    rwa [show m - 1 + 1 = m by omega] at h1
  obtain ⟨p, hp⟩ := firstHit_any_row (N := 2 ^ m) ha_pos ha_lt.le
  obtain ⟨t, _, rfl⟩ := firstHit_eq_two_pow ha_pos ha_lt.le hp
  have ht_le : t ≤ j + 1 := by
    have hd := (hit_iff_dvd ha_pos ha_lt.le hp (Nat.two_pow_pos (j + 1))
      (pow_le_pow_right₀ (by decide) (by omega))).mp hhit_m
    exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp (Nat.le_of_dvd (Nat.two_pow_pos _) hd)
  have ht_gt : j < t := by
    by_contra! hle
    have htop := (hit_iff_dvd ha_pos ha_lt.le hp (Nat.two_pow_pos j)
      (pow_le_pow_right₀ (by decide) (by omega))).mpr (pow_dvd_pow 2 hle)
    have hval : value (2 ^ m) a (2 ^ j) = 2 ^ (m - 1) - 2 ^ j + 2 ^ j :=
      value_half_sub_two_pow hm hj (Nat.two_pow_pos j) le_rfl
    omega
  have : t = j + 1 := by omega
  rwa [this] at hp

/-- For every `n ≥ 4`, `p_n(2^(n-3))` is either `2^(n-2)` or `2^(n-1)`. -/
theorem firstHit_sub_three_dichotomy {n : ℕ} (hn : 4 ≤ n) :
    FirstHit (2 ^ n) (2 ^ (n - 3)) (2 ^ (n - 2)) ∨
    FirstHit (2 ^ n) (2 ^ (n - 3)) (2 ^ (n - 1)) := by
  have ha_pos : 0 < 2 ^ (n - 3) := Nat.two_pow_pos _
  have ha_lt1 : 2 ^ (n - 3) < 2 ^ (n - 1) := Nat.pow_lt_pow_right (by decide) (by omega)
  have ha_lt : 2 ^ (n - 3) < 2 ^ n := Nat.pow_lt_pow_right (by decide) (by omega)
  -- In `A_{n-1}`, `2^(n-3) = 2^((n-1)-2)` has period `2^(n-2)`.
  have hp1 : FirstHit (2 ^ (n - 1)) (2 ^ (n - 3)) (2 ^ (n - 2)) := by
    simpa [show n - 1 - 2 = n - 3 by omega, show n - 1 - 1 = n - 2 by omega] using
      firstHit_quarter_row (n := n - 1) (by omega)
  have hhit1 : value (2 ^ (n - 1)) (2 ^ (n - 3)) (2 ^ (n - 2)) = 2 ^ (n - 1) :=
    (hit_iff_dvd ha_pos ha_lt1.le hp1 (Nat.two_pow_pos _)
      (pow_le_pow_right₀ (by decide) (by omega))).mpr dvd_rfl
  have hhit_n : value (2 ^ n) (2 ^ (n - 3)) (2 ^ (n - 1)) = 2 ^ n := by
    have h1 := hit_next_double (n := n - 1) ha_pos ha_lt1.le (by omega) hhit1
    rwa [show n - 1 + 1 = n by omega, show n - 2 + 1 = n - 1 by omega] at h1
  obtain ⟨p, hp⟩ := firstHit_any_row (N := 2 ^ n) ha_pos ha_lt.le
  obtain ⟨t, _, rfl⟩ := firstHit_eq_two_pow ha_pos ha_lt.le hp
  have ht_le : t ≤ n - 1 := by
    have hd := (hit_iff_dvd ha_pos ha_lt.le hp (Nat.two_pow_pos _)
      (pow_le_pow_right₀ (by decide) (by omega))).mp hhit_n
    exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp (Nat.le_of_dvd (Nat.two_pow_pos _) hd)
  have ht_ge : n - 2 ≤ t := by
    by_contra! hlt
    have htop := (hit_iff_dvd ha_pos ha_lt.le hp (Nat.two_pow_pos (n - 3)) ha_lt.le).mpr
      (pow_dvd_pow 2 (by omega))
    have hprev := hit_prev_of_hit (n := n - 1) ha_pos ha_lt1.le ha_pos ha_lt1.le
      (by rwa [show n - 1 + 1 = n by omega])
    have hd := (hit_iff_dvd ha_pos ha_lt1.le hp1 ha_pos ha_lt1.le).mp hprev
    have hle := Nat.le_of_dvd ha_pos hd
    have hlt2 : 2 ^ (n - 3) < 2 ^ (n - 2) := Nat.pow_lt_pow_right (by decide) (by omega)
    omega
  have : t = n - 2 ∨ t = n - 1 := by omega
  rcases this with rfl | rfl
  · exact Or.inl hp
  · exact Or.inr hp

/-- In Type A (`FirstHit (2^n) (2^(n-3)) (2^(n-2))`), `value (2^n) (2^(n-3)) (2^(n-3)) = 6 * 2^(n-3)`. -/
theorem value_sub_three_of_typeA {n : ℕ} (hn : 4 ≤ n)
    (hp : FirstHit (2 ^ n) (2 ^ (n - 3)) (2 ^ (n - 2))) :
    value (2 ^ n) (2 ^ (n - 3)) (2 ^ (n - 3)) = 6 * 2 ^ (n - 3) := by
  set a := 2 ^ (n - 3)
  have ha_pos : 0 < a := Nat.two_pow_pos _
  have h2a : 2 ^ (n - 2) = 2 * a := by
    change 2 ^ (n - 2) = 2 * 2 ^ (n - 3)
    rw [show n - 2 = (n - 3) + 1 by omega, pow_succ, Nat.mul_comm]
  have h4a : 2 ^ (n - 1) = 4 * a := by
    change 2 ^ (n - 1) = 4 * 2 ^ (n - 3)
    rw [show n - 1 = (n - 3) + 2 by omega, pow_add]; ring
  have h8a : 2 ^ n = 8 * a := by
    change 2 ^ n = 8 * 2 ^ (n - 3)
    conv_lhs => rw [show n = (n - 3) + 3 by omega, pow_add]
    ring
  have hprev : value (2 ^ (n - 1)) a a = 2 * a := by
    have hq := value_quarter_row (n := n - 1) (b := a) (by omega) ha_pos
      (by simp [a, show n - 1 - 2 = n - 3 by omega])
    simp only [show n - 1 - 2 = n - 3 by omega] at hq
    change value (2 ^ (n - 1)) a a = a + a at hq
    omega
  have hproj := value_proj_le (show n - 1 ≤ n by omega) ha_pos (by omega) ha_pos (by omega)
  rw [positiveResidue_identity ha_pos (by omega : a ≤ 2 ^ (n - 1)), hprev] at hproj
  set v := value (2 ^ n) a a
  obtain ⟨hv_pos, hv_le, _⟩ := value_range ha_pos (by omega : a ≤ 2 ^ n) ha_pos (by omega)
  have hv_mod : (v - 1) % (4 * a) = 2 * a - 1 := by
    unfold PositiveResidue at hproj; rw [h4a] at hproj; omega
  have hdiv := Nat.div_add_mod (v - 1) (4 * a)
  have hv_cases : v = 2 * a ∨ v = 6 * a := by
    have hq_lt : (v - 1) / (4 * a) < 2 := by
      by_contra! hge
      have h1 : (4 * a) * 2 ≤ (4 * a) * ((v - 1) / (4 * a)) := Nat.mul_le_mul_left _ hge
      omega
    rcases Nat.eq_zero_or_pos ((v - 1) / (4 * a)) with hq | hpos
    · left; rw [hq, Nat.mul_zero, Nat.zero_add, hv_mod] at hdiv; omega
    · right
      have hq1 : (v - 1) / (4 * a) = 1 := by omega
      rw [hq1, Nat.mul_one, hv_mod] at hdiv; omega
  rcases hv_cases with hv2 | hv6
  · exfalso
    have hv2' : value (2 ^ n) a a = 2 * a := hv2
    have htop : value (2 ^ n) a (2 * a) = 2 ^ n := by
      rw [← h2a]
      exact (hit_iff_dvd ha_pos (by omega) hp (Nat.two_pow_pos _) (by omega)).mpr dvd_rfl
    have h2a2a : value (2 ^ n) (2 * a) (2 * a) = 2 ^ n := by
      calc value (2 ^ n) (2 * a) (2 * a)
          = value (2 ^ n) (value (2 ^ n) a a) (value (2 ^ n) a a) := by rw [hv2']
        _ = value (2 ^ n) a (value (2 ^ n) a a) :=
            (dyadic_left_distrib n ha_pos (by omega) ha_pos (by omega) ha_pos (by omega)).symm
        _ = value (2 ^ n) a (2 * a) := by rw [hv2']
        _ = 2 ^ n := htop
    have hq := value_quarter_row (n := n) (b := 2 ^ (n - 2)) (by omega) (Nat.two_pow_pos _) le_rfl
    rw [h2a] at hq
    omega
  · exact hv6

/-- In Type B (`FirstHit (2^n) (2^(n-3)) (2^(n-1))`), `a * a = 2a` and `a * (2a) = 4a`. -/
theorem value_sub_three_of_typeB {n : ℕ} (hn : 4 ≤ n)
    (hp : FirstHit (2 ^ n) (2 ^ (n - 3)) (2 ^ (n - 1))) :
    value (2 ^ n) (2 ^ (n - 3)) (2 ^ (n - 3)) = 2 ^ (n - 2) ∧
    value (2 ^ n) (2 ^ (n - 3)) (2 ^ (n - 2)) = 2 ^ (n - 1) := by
  set a := 2 ^ (n - 3)
  have ha_pos : 0 < a := Nat.two_pow_pos _
  have h2a : 2 ^ (n - 2) = 2 * a := by
    change 2 ^ (n - 2) = 2 * 2 ^ (n - 3)
    rw [show n - 2 = (n - 3) + 1 by omega, pow_succ, Nat.mul_comm]
  have h4a : 2 ^ (n - 1) = 4 * a := by
    change 2 ^ (n - 1) = 4 * 2 ^ (n - 3)
    rw [show n - 1 = (n - 3) + 2 by omega, pow_add]; ring
  have h8a : 2 ^ n = 8 * a := by
    change 2 ^ n = 8 * 2 ^ (n - 3)
    conv_lhs => rw [show n = (n - 3) + 3 by omega, pow_add]
    ring
  obtain ⟨v, _, hv_eq, hform⟩ := pigeonhole_half_period (by omega) ha_pos (by omega) hp
  have hv : v = n - 3 := ((Nat.pow_right_injective (by decide : 1 < 2)) hv_eq).symm
  subst v
  have hp1 : 2 ^ (n - 3 + 1) = 2 * a := by rw [pow_succ, Nat.mul_comm]
  constructor
  · have hf := hform a ha_pos (by omega)
    rw [Nat.div_eq_of_lt (by omega : a - 1 < a), Nat.mod_eq_of_lt (by omega : a - 1 < a)] at hf
    omega
  · have hf := hform (2 * a) (by omega) (by omega)
    have h1 : 2 * a - 1 = a * 1 + (a - 1) := by omega
    rw [h1, Nat.mul_add_div ha_pos, Nat.div_eq_of_lt (by omega : a - 1 < a),
      Nat.mul_comm a 1, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt (by omega : a - 1 < a),
      hp1] at hf
    rw [h2a, h4a]; omega

/-- Small exact values in `A_4` (`N = 16`) needed for the `k = 3` base step and `n = 4`. -/
private theorem value_16_base :
    FirstHit (2 ^ 4) (2 ^ (4 - 3)) (2 ^ (4 - 2)) ∧
    value (2 ^ 4) 2 2 = 12 ∧
    value (2 ^ 4) 1 2 = 12 := by
  have h8_4 : value 16 8 4 = 12 := by
    simpa using value_half_row (n := 4) (b := 4) (by omega) (by omega) (by norm_num)
  have h4_3 : value 16 4 3 = 7 := by
    simpa using value_quarter_row (n := 4) (b := 3) (by omega) (by omega) (by norm_num)
  have h3_1 : value 16 3 1 = 4 := (value_source 16).first (by omega) (by omega)
  have h3_2 : value 16 3 2 = 8 := by
    rw [(value_source 16).next (by omega) (by omega) (by omega) (by omega), h3_1]
    simpa using value_quarter_row (n := 4) (b := 4) (by omega) (by omega) (by norm_num)
  have h3_3 : value 16 3 3 = 12 := by
    rw [(value_source 16).next (by omega) (by omega) (by omega) (by omega), h3_2, h8_4]
  have h2_1 : value 16 2 1 = 3 := (value_source 16).first (by omega) (by omega)
  have h2_2 : value 16 2 2 = 12 := by
    rw [(value_source 16).next (by omega) (by omega) (by omega) (by omega), h2_1, h3_3]
  have h12_3 : value 16 12 3 = 15 := by
    have hsh := value_upper_half_shift (m := 4) (x := 4) (b := 3) (by omega) (by omega) (by norm_num)
      (by omega) (by norm_num)
    have hq := value_half_row (n := 3) (b := 3) (by omega) (by omega) (by norm_num)
    simp only [show (2 : ℕ) ^ 4 = 16 by norm_num, show (2 : ℕ) ^ (4 - 1) = 8 by norm_num,
      show (2 : ℕ) ^ (3 - 1) = 4 by norm_num] at hsh hq
    rw [positiveResidue_identity (by omega) (by omega : 3 ≤ 8)] at hsh
    rw [show (12 : ℕ) = 8 + 4 by norm_num, hsh, hq]
  have h2_3 : value 16 2 3 = 15 := by
    rw [(value_source 16).next (by omega) (by omega) (by omega) (by omega), h2_2, h12_3]
  have h15_3 : value 16 15 3 = 16 := by
    have hsh := value_upper_half_shift (m := 4) (x := 7) (b := 3) (by omega) (by omega) (by norm_num)
      (by omega) (by norm_num)
    have h15 : value 8 7 3 = 8 := by
      have hp7 : FirstHit (2 ^ 3) 7 1 := by
        obtain ⟨p, hp⟩ := firstHit_any_row (N := 8) (by omega : 0 < 7) (by omega)
        have hle := firstHit_le_sub (n := 3) (a := 7) (by omega) (by omega) hp
        have hp1 : p = 1 := by have := hp.1; omega
        rwa [hp1] at hp
      exact (hit_iff_dvd (by omega) (by omega) hp7 (by omega : 0 < 3) (by omega)).mpr (one_dvd 3)
    simp only [show (2 : ℕ) ^ 4 = 16 by norm_num, show (2 : ℕ) ^ (4 - 1) = 8 by norm_num] at hsh
    rw [positiveResidue_identity (by omega) (by omega : 3 ≤ 8), h15] at hsh
    rw [show (15 : ℕ) = 8 + 7 by norm_num, hsh]
  have h2_4 : value 16 2 4 = 16 := by
    rw [(value_source 16).next (by omega) (by omega) (by omega) (by omega), h2_3, h15_3]
  have h1_1 : value 16 1 1 = 2 := (value_source 16).first (by omega) (by omega)
  have h1_2 : value 16 1 2 = 12 := by
    rw [(value_source 16).next (by omega) (by omega) (by omega) (by omega), h1_1, h2_2]
  have hfh : FirstHit (2 ^ 4) (2 ^ (4 - 3)) (2 ^ (4 - 2)) := by
    rcases firstHit_sub_three_dichotomy (n := 4) le_rfl with hA | hB
    · exact hA
    · exfalso
      have hd := (hit_iff_dvd (by omega) (by omega) hB (by omega : 0 < 4) (by omega)).mp h2_4
      have hle := Nat.le_of_dvd (by omega) hd
      norm_num at hle
  exact ⟨hfh, h2_2, h1_2⟩

/-- **Inner Induction Step (`c_k = 2^(n-2) - 2^k`)**: given the outer parity IH for `4 ≤ m < n`,
    establishes the exact alternating period and value behavior of `c_k = 2^(n-2) - 2^k` in `A_n`
    for all `0 ≤ k ≤ n - 3`. -/
private theorem quarter_sub_two_pow_parity_aux {n : ℕ} (hn : 5 ≤ n)
    (ih_outer : ∀ m, 4 ≤ m → m < n →
      (Even m → FirstHit (2 ^ m) (2 ^ (m - 3)) (2 ^ (m - 2))) ∧
      (Odd m → FirstHit (2 ^ m) (2 ^ (m - 3)) (2 ^ (m - 1)))) :
    ∀ k, k ≤ n - 3 →
      (Even k →
        FirstHit (2 ^ n) (2 ^ (n - 2) - 2 ^ k) (2 ^ (k + 2)) ∧
        value (2 ^ n) (2 ^ (n - 2) - 2 ^ k) (2 ^ (k + 1)) = 2 ^ (n - 1) ∧
        ∀ b, 0 < b → b ≤ 2 ^ k →
          value (2 ^ n) (2 ^ (n - 2) - 2 ^ k) b = 2 ^ (n - 2) - 2 ^ k + b) ∧
      (Odd k →
        value (2 ^ n) (2 ^ (n - 2) - 2 ^ k) (2 ^ (k + 1)) = 2 ^ n ∧
        2 ^ (n - 1) < value (2 ^ n) (2 ^ (n - 2) - 2 ^ k) (2 ^ (k - 1) + 1) ∧
        ∀ b, 0 < b → b ≤ 2 ^ (k - 1) →
          value (2 ^ n) (2 ^ (n - 2) - 2 ^ k) b = 2 ^ (n - 2) - 2 ^ k + b) := by
  have hpow2 : 2 ^ (n - 1) = 2 * 2 ^ (n - 2) := by
    conv_lhs => rw [show n - 1 = (n - 2) + 1 by omega, pow_succ, Nat.mul_comm]
  have hpow1 : 2 ^ n = 2 * 2 ^ (n - 1) := by
    conv_lhs => rw [show n = (n - 1) + 1 by omega, pow_succ, Nat.mul_comm]
  have hq_pos : 0 < 2 ^ (n - 2) := Nat.two_pow_pos _
  have h8_le_q : 8 ≤ 2 ^ (n - 2) := by
    have : 2 ^ 3 ≤ 2 ^ (n - 2) := pow_le_pow_right₀ (by decide) (by omega)
    simpa using this
  intro k
  induction k with
  | zero =>
    intro _
    refine ⟨fun _ => ?_, fun hodd => absurd hodd (by decide)⟩
    set c0 := 2 ^ (n - 2) - 1
    have hc0_pos : 0 < c0 := by omega
    have hc0_lt : c0 < 2 ^ n := by omega
    have h1 : value (2 ^ n) c0 1 = 2 ^ (n - 2) := by
      rw [(value_source (2 ^ n)).first hc0_pos hc0_lt]; omega
    have h2 : value (2 ^ n) c0 2 = 2 ^ (n - 1) := by
      rw [(value_source (2 ^ n)).next hc0_pos hc0_lt (by omega) (by omega), h1,
        show c0 + 1 = 2 ^ (n - 2) by omega,
        value_quarter_row (by omega) hq_pos le_rfl]
      omega
    have h3 : value (2 ^ n) c0 3 = 2 ^ (n - 1) + 2 ^ (n - 2) := by
      rw [(value_source (2 ^ n)).next hc0_pos hc0_lt (by omega) (by omega), h2,
        show c0 + 1 = 2 ^ (n - 2) by omega,
        value_half_row (by omega) hq_pos (by omega)]
    have h4 : value (2 ^ n) c0 4 = 2 ^ n := by
      rw [(value_source (2 ^ n)).next hc0_pos hc0_lt (by omega) (by omega), h3,
        show c0 + 1 = 2 ^ (n - 2) by omega,
        value_upper_half_shift (m := n) (by omega) hq_pos (by omega) hq_pos (by omega),
        positiveResidue_identity hq_pos (by omega : 2 ^ (n - 2) ≤ 2 ^ (n - 1))]
      have hhalf := value_half_row (n := n - 1) (b := 2 ^ (n - 2)) (by omega) hq_pos
        (by simp [show n - 1 - 1 = n - 2 by omega])
      simp only [show n - 1 - 1 = n - 2 by omega] at hhalf
      rw [hhalf]; omega
    have hfh : FirstHit (2 ^ n) c0 4 := by
      obtain ⟨p, hp⟩ := firstHit_any_row (N := 2 ^ n) hc0_pos hc0_lt.le
      obtain ⟨t, _, rfl⟩ := firstHit_eq_two_pow hc0_pos hc0_lt.le hp
      have ht_le : t ≤ 2 := by
        have hd := (hit_iff_dvd hc0_pos hc0_lt.le hp (by omega : 0 < 4) (by omega)).mp h4
        have hle : 2 ^ t ≤ 2 ^ 2 := Nat.le_of_dvd (by omega) hd
        exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp hle
      have ht_gt : 1 < t := by
        by_contra! hle
        have htop := (hit_iff_dvd hc0_pos hc0_lt.le hp (by omega : 0 < 2) (by omega)).mpr
          (pow_dvd_pow 2 hle)
        omega
      have : t = 2 := by omega
      rwa [this] at hp
    refine ⟨by simpa using hfh, by simpa using h2, fun b hb hble => ?_⟩
    have hb1 : b = 1 := by simp at hble; omega
    subst hb1; simp only [pow_zero]; change value (2 ^ n) c0 1 = c0 + 1; rw [h1]; omega
  | succ k' ih =>
    intro hk_le
    set k := k' + 1
    set ck := 2 ^ (n - 2) - 2 ^ k
    set cprev := 2 ^ (n - 2) - 2 ^ k'
    have h2k_le_q : 2 ^ (k + 1) ≤ 2 ^ (n - 2) := pow_le_pow_right₀ (by decide) (by omega)
    have h2k_pow : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [pow_succ, Nat.mul_comm]
    have hk_pow : 2 ^ k = 2 * 2 ^ k' := by rw [pow_succ, Nat.mul_comm]
    have hck_pos : 0 < ck := by omega
    have hck_lt1 : ck < 2 ^ (n - 1) := by omega
    have hck_lt : ck < 2 ^ n := by omega
    have hcprev_pos : 0 < cprev := by omega
    have hcprev_lt : cprev < 2 ^ n := by omega
    have ih_prev := ih (by omega)
    -- Step A: `value (2^n) c (2^k) = 2^n` for every `c ∈ (ck, cprev)`.
    have hinterval : ∀ c, ck < c → c < cprev → value (2 ^ n) c (2 ^ k) = 2 ^ n := by
      intro c hc_lo hc_hi
      set b := c - ck
      have hb_pos : 0 < b := by omega
      have hb_lt_half : b < 2 ^ k' := by omega
      have hb_lt : b < 2 ^ k := by omega
      have hc_eq : c = 2 ^ (n - 2) - 2 ^ k + b := by omega
      have hc_pos : 0 < c := by omega
      have hc_lt2 : c < 2 ^ (n - 2) := by omega
      have hc_lt1 : c < 2 ^ (n - 1) := by omega
      have hc_lt : c < 2 ^ n := by omega
      -- Base case `k = 1` (`k' = 0`): interval `(ck, cprev)` is empty!
      by_cases hk1 : k' = 0
      · have h2k' : 2 ^ k' = 1 := by rw [hk1]; rfl
        omega
      -- For `k ≥ 2`: check `value (2^k) b (2^(k-2))` in `A_k`.
      by_cases hdead_k : value (2 ^ k) b (2 ^ (k - 2)) = 2 ^ k
      · -- `p_k(b) ∣ 2^(k-2)` ⇒ `p_{n-2}(c) ∣ 2^(k-2)` ⇒ `p_n(c) ∣ 2^k`.
        obtain ⟨pb, hpb⟩ := firstHit_any_row (N := 2 ^ k) hb_pos hb_lt.le
        have hpc2 : FirstHit (2 ^ (n - 2)) c pb := by
          rw [hc_eq]; exact (firstHit_sub_pow_shift (by omega) (by omega) hb_pos hb_lt).mpr hpb
        have hdvd_b : pb ∣ 2 ^ (k - 2) :=
          (hit_iff_dvd hb_pos hb_lt.le hpb (Nat.two_pow_pos _)
            (pow_le_pow_right₀ (by decide) (by omega))).mp hdead_k
        have hhit2 : value (2 ^ (n - 2)) c (2 ^ (k - 2)) = 2 ^ (n - 2) :=
          (hit_iff_dvd hc_pos hc_lt2.le hpc2 (Nat.two_pow_pos _)
            (pow_le_pow_right₀ (by decide) (by omega))).mpr hdvd_b
        have hhit1 := hit_next_double (n := n - 2) hc_pos hc_lt2.le (by omega) hhit2
        rw [show n - 2 + 1 = n - 1 by omega] at hhit1
        have hhit0 := hit_next_double (n := n - 1) hc_pos hc_lt1.le (by omega) hhit1
        rwa [show n - 1 + 1 = n by omega, show k - 2 + 1 + 1 = k by omega] at hhit0
      · -- `value (2^k) b (2^(k-2)) < 2^k`.
        obtain ⟨_, hv_le_k, _⟩ := value_range hb_pos hb_lt.le (Nat.two_pow_pos (k - 2))
          (pow_le_pow_right₀ (by decide) (by omega))
        have hlive_k : value (2 ^ k) b (2 ^ (k - 2)) < 2 ^ k := lt_of_le_of_ne hv_le_k hdead_k
        -- Split on `k = 2`, `k = 3`, `k ≥ 4` even, `k ≥ 5` odd.
        by_cases hk2 : k = 2
        · -- `k = 2`, `b = 1`, `c = 2^(n-2) - 3`.
          have hk'1 : k' = 1 := by omega
          have h2k' : 2 ^ k' = 2 := by rw [hk'1]; norm_num
          have h2k : 2 ^ k = 4 := by rw [hk2]; norm_num
          have hb1 : b = 1 := by omega
          have hc1_eq : c + 1 = cprev := by omega
          have hstep1 : value (2 ^ n) c 1 = cprev := by
            rw [(value_source (2 ^ n)).first hc_pos hc_lt]; omega
          have hih1 := ih_prev.2 (by rw [hk'1]; exact odd_one)
          have hcprev_hit : value (2 ^ n) cprev 4 = 2 ^ n := by
            have h := hih1.1; rwa [h2k] at h
          have hcprev_gt : 2 ^ (n - 1) < value (2 ^ n) cprev 2 := by
            have h := hih1.2.1; rwa [show k' - 1 = 0 by omega] at h
          have hmod4 : (c + 1) % 4 = 2 % 4 := by
            have h := two_pow_sub_mod (r := 2) (s := n - 2) (c := 2) (by omega) (by norm_num)
            have hc1_rew : c + 1 = 2 ^ (n - 2) - 2 ^ 2 + 2 := by omega
            rw [hc1_rew]; simpa using h
          have hstep2 : 2 ^ (n - 1) < value (2 ^ n) c 2 := by
            rw [(value_source (2 ^ n)).next hc_pos hc_lt (by omega) (by omega), hstep1]
            have heq := value_eq_of_mod_hit (n := n) (a := cprev) (r := 2) (b₁ := c + 1) (b₂ := 2)
              hcprev_pos hcprev_lt (by omega) (by simpa using hcprev_hit)
              (by omega) (by omega) (by omega) (by omega) (by simpa using hmod4)
            rw [heq]; exact hcprev_gt
          -- `p_{n-2}(c) = p_2(1) ∣ 2`, so `p_{n-1}(c) ∣ 4`, `p_n(c) ∣ 8`.
          have hhit2 : value (2 ^ (n - 2)) c 2 = 2 ^ (n - 2) := by
            have h := hit_sub_pow_of_lt (m := n - 2) (k := 2) (r := 1) (by omega) (by omega)
              (by omega) (by norm_num)
            have hc_rew : 2 ^ (n - 2) - 2 ^ 2 + 1 = c := by omega
            rw [hc_rew] at h; simpa using h
          have hhit1 : value (2 ^ (n - 1)) c 4 = 2 ^ (n - 1) := by
            have h := hit_next_double (n := n - 2) (r := 1) hc_pos hc_lt2.le (by omega) (by simpa using hhit2)
            simpa [show n - 2 + 1 = n - 1 by omega] using h
          have hhit0 : value (2 ^ n) c 8 = 2 ^ n := by
            have h := hit_next_double (n := n - 1) (r := 2) hc_pos hc_lt1.le (by omega) (by simpa using hhit1)
            simpa [show n - 1 + 1 = n by omega] using h
          obtain ⟨pc, hpc⟩ := firstHit_any_row (N := 2 ^ n) hc_pos hc_lt.le
          obtain ⟨tc, _, rfl⟩ := firstHit_eq_two_pow hc_pos hc_lt.le hpc
          have htc_le : tc ≤ 3 := by
            have hd := (hit_iff_dvd hc_pos hc_lt.le hpc (by omega : 0 < 8) (by omega)).mp hhit0
            exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp (Nat.le_of_dvd (by omega) hd)
          have htc_ne3 : tc ≠ 3 := by
            intro h3; subst h3
            have hhalf := value_half_of_firstHit_double (n := n) (r := 2) (by omega) hc_pos hc_lt1
              (by omega) (by simpa using hpc) (by simpa using hhit1)
            have hlt := value_strictMono_of_firstHit hc_pos hc_lt hpc (by omega : 0 < 2) (by omega : 2 < 4) (by omega)
            norm_num at hhalf
            omega
          have htc_le2 : tc ≤ 2 := by omega
          simpa [hk2] using (hit_iff_dvd hc_pos hc_lt.le hpc (by omega : 0 < 4) (by omega)).mpr
            (pow_dvd_pow 2 htc_le2)
        · by_cases hk3 : k = 3
          · -- `k = 3`, `b ∈ {1, 2}` (since `b = 3` has `p_3(3) = 1 ∣ 2`, already dead).
            have hb_cases : b = 1 ∨ b = 2 := by
              by_cases hb3 : b = 3
              · exfalso
                have h3 : value 8 3 2 = 8 := by
                  have h1 : value 8 3 1 = 4 := (value_source 8).first (by omega) (by omega)
                  have h2 : value 8 3 2 = 8 := by
                    rw [(value_source 8).next (by omega) (by omega) (by omega) (by omega), h1]
                    simpa using value_half_row (n := 3) (b := 4) (by omega) (by omega) (by norm_num)
                  exact h2
                rw [hk3, hb3] at hdead_k
                exact hdead_k (by simpa using h3)
              · have : k' = 2 := by omega
                rw [this] at hb_lt_half; omega
            -- Use `A = ck = 2^(n-2) - 8` in `A_{n-1}`: `A * b = c` and `FirstHit (2^(n-1)) A 16`.
            have hA_fh : FirstHit (2 ^ (n - 1)) ck 16 := by
              have h := firstHit_half_sub_two_pow (m := n - 1) (j := 3) (by omega) (by omega)
              simpa [ck, hk3, show n - 1 - 1 = n - 2 by omega] using h
            have hA_8 : value (2 ^ (n - 1)) ck 8 = 2 ^ (n - 2) := by
              have h := value_half_sub_two_pow (m := n - 1) (j := 3) (b := 8) (by omega) (by omega)
                (by omega) (by norm_num)
              simp only [show n - 1 - 1 = n - 2 by omega] at h
              rw [show ck = 2 ^ (n - 2) - 2 ^ 3 by simp [ck, hk3], h]; omega
            have hA_12_gt : 2 ^ (n - 2) < value (2 ^ (n - 1)) ck 12 := by
              rw [← hA_8]
              exact value_strictMono_of_firstHit hck_pos hck_lt1 hA_fh (by omega) (by omega) (by omega)
            have hA_2 : value (2 ^ (n - 1)) ck 2 = ck + 2 := by
              have h := value_half_sub_two_pow (m := n - 1) (j := 3) (b := 2) (by omega) (by omega)
                (by omega) (by norm_num)
              simpa [ck, hk3, show n - 1 - 1 = n - 2 by omega] using h
            have hA_1 : value (2 ^ (n - 1)) ck 1 = ck + 1 := by
              have h := value_half_sub_two_pow (m := n - 1) (j := 3) (b := 1) (by omega) (by omega)
                (by omega) (by norm_num)
              simpa [ck, hk3, show n - 1 - 1 = n - 2 by omega] using h
            -- In `A_{n-1}`, `c * (ck + 2) = A * (b * 2) = A * 12 > 2^(n-2)`.
            set c1 := ck + 2
            have hc1_pos : 0 < c1 := by omega
            have hc1_lt1 : c1 < 2 ^ (n - 1) := by omega
            have hb_mul_2_mod : PositiveResidue 16 (value (2 ^ (n - 1)) b 2) = 12 := by
              have hproj := value_proj_le (m := 4) (n := n - 1) (a := b) (b := 2) (by omega)
                hb_pos (by omega) (by omega) (by omega)
              rw [show (2 : ℕ) ^ 4 = 16 by norm_num] at hproj
              rw [positiveResidue_identity hb_pos (by omega : b ≤ 16),
                positiveResidue_identity (by omega : 0 < 2) (by omega : 2 ≤ 16)] at hproj
              rcases hb_cases with hb1 | hb2
              · rw [hb1] at hproj ⊢
                rw [hproj]; exact value_16_base.2.2
              · rw [hb2] at hproj ⊢
                rw [hproj]; exact value_16_base.2.1
            have hAb : value (2 ^ (n - 1)) ck b = c := by
              rcases hb_cases with hb1 | hb2
              · rw [hb1, hA_1]; omega
              · rw [hb2, hA_2]; omega
            have hprod_gt : 2 ^ (n - 2) < value (2 ^ (n - 1)) c c1 := by
              have hld : value (2 ^ (n - 1)) c c1 =
                  value (2 ^ (n - 1)) ck (value (2 ^ (n - 1)) b 2) := by
                rw [← hAb, ← hA_2]
                exact (dyadic_left_distrib (n - 1) hck_pos hck_lt1.le hb_pos (by omega) (by omega) (by omega)).symm
              rw [hld]
              obtain ⟨hv_pos, hv_le, _⟩ := value_range (N := 2 ^ (n - 1)) (a := b) (b := 2)
                hb_pos (by omega) (by omega) (by omega)
              have hmod16 : value (2 ^ (n - 1)) b 2 % 16 = 12 % 16 :=
                mod_eq_of_positiveResidue (by omega) hv_pos (by omega) (by omega) hb_mul_2_mod
              have hA_hit16 : value (2 ^ (n - 1)) ck 16 = 2 ^ (n - 1) :=
                (hit_iff_dvd hck_pos hck_lt1.le hA_fh (by omega : 0 < 16) (by omega)).mpr dvd_rfl
              rw [value_eq_of_mod_hit (r := 4) (b₁ := value (2 ^ (n - 1)) b 2) (b₂ := 12)
                hck_pos hck_lt1 (by omega) (by simpa using hA_hit16)
                hv_pos hv_le (by omega) (by omega) (by simp [hmod16])]
              exact hA_12_gt
            -- Now `p_{n-2}(c) ∣ 4`, so `p_{n-1}(c) ∣ 8`; if `p_{n-1}(c) = 8`, `c * c1 = c * 2 < c * 4 = 2^(n-2)`.
            have hhit2 : value (2 ^ (n - 2)) c 4 = 2 ^ (n - 2) := by
              have h := hit_sub_pow_of_lt (m := n - 2) (k := 3) (r := b) (by omega) (by omega)
                hb_pos (by omega)
              simpa [hc_eq, hk3] using h
            have hhit1_8 : value (2 ^ (n - 1)) c 8 = 2 ^ (n - 1) := by
              have h := hit_next_double (n := n - 2) (r := 2) hc_pos hc_lt2.le (by omega) (by simpa using hhit2)
              simpa [show n - 2 + 1 = n - 1 by omega] using h
            obtain ⟨pc1, hpc1⟩ := firstHit_any_row (N := 2 ^ (n - 1)) hc_pos hc_lt1.le
            obtain ⟨tc1, _, rfl⟩ := firstHit_eq_two_pow hc_pos hc_lt1.le hpc1
            have htc1_le : tc1 ≤ 3 := by
              have hd := (hit_iff_dvd hc_pos hc_lt1.le hpc1 (by omega : 0 < 8) (by omega)).mp hhit1_8
              exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp (Nat.le_of_dvd (by omega) hd)
            have htc1_ne3 : tc1 ≠ 3 := by
              intro h3; subst h3
              have hhalf := value_half_of_firstHit_double (n := n - 1) (r := 2) (by omega) hc_pos hc_lt2
                (by omega) (by simpa using hpc1) (by simpa [show n - 1 - 1 = n - 2 by omega] using hhit2)
              have hc1_mod8 : c1 % 8 = 2 % 8 := by
                have h := two_pow_sub_mod (r := 3) (s := n - 2) (c := 2) (by omega) (by norm_num)
                have hc1_rew : c1 = 2 ^ (n - 2) - 2 ^ 3 + 2 := by simp [c1, ck, hk3]
                rw [hc1_rew]; simpa using h
              have heq2 : value (2 ^ (n - 1)) c c1 = value (2 ^ (n - 1)) c 2 :=
                value_eq_of_mod_hit (r := 3) hc_pos hc_lt1 (by omega) (by simpa using hhit1_8)
                  hc1_pos hc1_lt1.le (by omega) (by omega) (by simpa using hc1_mod8)
              have hlt := value_strictMono_of_firstHit hc_pos hc_lt1 hpc1 (by omega : 0 < 2)
                (by omega : 2 < 4) (by omega)
              rw [heq2] at hprod_gt
              norm_num at hhalf
              simp only [show n - 1 - 1 = n - 2 by omega] at hhalf
              omega
            have hhit1_4 : value (2 ^ (n - 1)) c 4 = 2 ^ (n - 1) :=
              (hit_iff_dvd hc_pos hc_lt1.le hpc1 (by omega : 0 < 4) (by omega)).mpr
                (pow_dvd_pow 2 (by omega : tc1 ≤ 2))
            have hhit0 := hit_next_double (n := n - 1) (r := 2) hc_pos hc_lt1.le (by omega)
              (by simpa using hhit1_4)
            simpa [hk3, show n - 1 + 1 = n by omega] using hhit0
          · -- `k ≥ 4`: use `live_at_sub_two_subset` at `k` + `ih_outer` at `k` and `k + 1`!
            have hk4 : 4 ≤ k := by omega
            have hb_sub := live_at_sub_two_subset hk4 hb_pos hb_lt.le hlive_k
            have hb_two : b = 2 ^ (k - 3) ∨ b = 2 ^ (k - 2) := by
              rcases hb_sub with h1 | h2 | h3 | h4
              · exact Or.inl h1
              · exact Or.inr h2
              · exfalso; rw [show k - 1 = k' by omega] at h3; omega
              · exfalso; omega
            have hA_fh : FirstHit (2 ^ (n - 1)) ck (2 ^ (k + 1)) := by
              have h := firstHit_half_sub_two_pow (m := n - 1) (j := k) (by omega) (by omega)
              simpa [ck, show n - 1 - 1 = n - 2 by omega] using h
            have hA_hit : value (2 ^ (n - 1)) ck (2 ^ (k + 1)) = 2 ^ (n - 1) :=
              (hit_iff_dvd hck_pos hck_lt1.le hA_fh (Nat.two_pow_pos _) (by omega)).mpr dvd_rfl
            have hA_half : value (2 ^ (n - 1)) ck (2 ^ k) = 2 ^ (n - 2) := by
              have h := value_half_sub_two_pow (m := n - 1) (j := k) (b := 2 ^ k) (by omega) (by omega)
                (Nat.two_pow_pos k) le_rfl
              simp only [show n - 1 - 1 = n - 2 by omega] at h
              rw [show ck = 2 ^ (n - 2) - 2 ^ k from rfl, h]; omega
            rcases Nat.even_or_odd k with hk_even | hk_odd
            · -- `k ≥ 4` EVEN: `b = 2^(k-2)` only (since `b = 2^(k-3)` is dead by `ih_outer` at even `k`).
              have hb_eq : b = 2 ^ (k - 2) := by
                rcases hb_two with h1 | h2
                · exfalso
                  have hfh_k := (ih_outer k hk4 (by omega)).1 hk_even
                  have htop := (hit_iff_dvd (Nat.two_pow_pos _) (pow_le_pow_right₀ (by decide) (by omega))
                    hfh_k (Nat.two_pow_pos _) (pow_le_pow_right₀ (by decide) (by omega))).mpr dvd_rfl
                  rw [h1] at hdead_k; exact hdead_k htop
                · exact h2
              set s := 2 ^ (k - 2)
              have hs_pos : 0 < s := Nat.two_pow_pos _
              have h2s : 2 ^ (k - 1) = 2 * s := by
                change 2 ^ (k - 1) = 2 * 2 ^ (k - 2)
                rw [show k - 1 = (k - 2) + 1 by omega, pow_succ, Nat.mul_comm]
              have h4s : 2 ^ k = 4 * s := by
                change 2 ^ k = 4 * 2 ^ (k - 2)
                conv_lhs => rw [show k = (k - 2) + 2 by omega, pow_add]
                ring
              have h8s : 2 ^ (k + 1) = 8 * s := by
                change 2 ^ (k + 1) = 8 * 2 ^ (k - 2)
                rw [show k + 1 = (k - 2) + 3 by omega, pow_add]; ring
              have hAs : value (2 ^ (n - 1)) ck s = c := by
                have h := value_half_sub_two_pow (m := n - 1) (j := k) (b := s) (by omega) (by omega)
                  hs_pos (by omega)
                simp only [show n - 1 - 1 = n - 2 by omega] at h
                rw [show ck = 2 ^ (n - 2) - 2 ^ k from rfl, h]; omega
              have hA2s : value (2 ^ (n - 1)) ck (2 * s) = cprev := by
                have h := value_half_sub_two_pow (m := n - 1) (j := k) (b := 2 * s) (by omega) (by omega)
                  (by omega) (by omega)
                simp only [show n - 1 - 1 = n - 2 by omega] at h
                rw [show ck = 2 ^ (n - 2) - 2 ^ k from rfl, h]
                have : 2 ^ k' = 2 * s := by rw [show k' = k - 1 by omega, h2s]
                omega
              -- Outer IH at odd `k + 1 < n`: `value (2^(k+1)) s s = 2 * s`.
              have hk1_odd : Odd (k + 1) := by
                rcases hk_even with ⟨r, hr⟩; exact ⟨r, by omega⟩
              have hfh_k1 := (ih_outer (k + 1) (by omega) (by omega)).2 hk1_odd
              have hss_k1 : value (2 ^ (k + 1)) s s = 2 * s := by
                have hv := (value_sub_three_of_typeB (n := k + 1) (by omega) hfh_k1).1
                simpa [s, show k + 1 - 3 = k - 2 by omega, show k + 1 - 2 = k - 1 by omega, h2s] using hv
              -- LD in `A_{n-1}`: `c * c = A * (s * s) = A * (2s) = cprev`.
              have hcc_1 : value (2 ^ (n - 1)) c c = cprev := by
                have hld : value (2 ^ (n - 1)) c c =
                    value (2 ^ (n - 1)) ck (value (2 ^ (n - 1)) s s) := by
                  rw [← hAs]
                  exact (dyadic_left_distrib (n - 1) hck_pos hck_lt1.le hs_pos (by omega) hs_pos (by omega)).symm
                rw [hld]
                have hproj := value_proj_le (m := k + 1) (n := n - 1) (by omega) hs_pos (by omega) hs_pos (by omega)
                rw [positiveResidue_identity hs_pos (by omega : s ≤ 2 ^ (k + 1)), hss_k1] at hproj
                obtain ⟨hv_pos, hv_le, _⟩ := value_range hs_pos (by omega : s ≤ 2 ^ (n - 1)) hs_pos (by omega)
                have hmod : value (2 ^ (n - 1)) s s % 2 ^ (k + 1) = (2 * s) % 2 ^ (k + 1) :=
                  mod_eq_of_positiveResidue (Nat.two_pow_pos _) hv_pos (by omega) (by omega) hproj
                rw [value_eq_of_mod_hit (r := k + 1) hck_pos hck_lt1 (by omega) hA_hit
                  hv_pos hv_le (by omega) (by omega) hmod, hA2s]
              -- `p_{n-2}(c) = 2s`, so `p_{n-1}(c) ∣ 4s`, so `c * s = c * c = cprev` in `A_{n-1}`.
              have hhit2 : value (2 ^ (n - 2)) c (2 ^ (k - 1)) = 2 ^ (n - 2) := by
                have h := hit_sub_pow_of_lt (m := n - 2) (k := k) (r := b) (by omega) (by omega)
                  hb_pos hb_lt
                rwa [← hc_eq] at h
              have hhit1 : value (2 ^ (n - 1)) c (2 ^ k) = 2 ^ (n - 1) := by
                have h := hit_next_double (n := n - 2) (r := k - 1) hc_pos hc_lt2.le (by omega) hhit2
                rwa [show n - 2 + 1 = n - 1 by omega, show k - 1 + 1 = k by omega] at h
              have hc_mod4s : c % 2 ^ k = s % 2 ^ k := by
                have h := two_pow_sub_mod (r := k) (s := n - 2) (c := s) (by omega) (by omega)
                rwa [show 2 ^ (n - 2) - 2 ^ k + s = c by omega] at h
              have hcs_1 : value (2 ^ (n - 1)) c s = cprev := by
                rw [← value_eq_of_mod_hit (r := k) hc_pos hc_lt1 (by omega) hhit1
                  hc_pos hc_lt1.le hs_pos (by omega) hc_mod4s, hcc_1]
              -- Now `p_n(c) ∣ 2^(k+1)`; if `p_n(c) = 2^(k+1)`, then `c * (s + 1) > 2^(n-1)`, contradicting `c * (4s) = 2^(n-1)`.
              have hhit0_8s : value (2 ^ n) c (2 ^ (k + 1)) = 2 ^ n := by
                have h := hit_next_double (n := n - 1) (r := k) hc_pos hc_lt1.le (by omega) hhit1
                rwa [show n - 1 + 1 = n by omega] at h
              obtain ⟨pc, hpc⟩ := firstHit_any_row (N := 2 ^ n) hc_pos hc_lt.le
              obtain ⟨tc, _, rfl⟩ := firstHit_eq_two_pow hc_pos hc_lt.le hpc
              have htc_le : tc ≤ k + 1 := by
                have hd := (hit_iff_dvd hc_pos hc_lt.le hpc (Nat.two_pow_pos _) (by omega)).mp hhit0_8s
                exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp (Nat.le_of_dvd (Nat.two_pow_pos _) hd)
              have htc_ne : tc ≠ k + 1 := by
                intro heq; subst heq
                have hhalf := value_half_of_firstHit_double (n := n) (r := k) (by omega) hc_pos hc_lt1
                  (by omega) hpc hhit1
                have hcs_lt : value (2 ^ n) c s < 2 ^ (n - 1) := by
                  rw [← hhalf]
                  exact value_strictMono_of_firstHit hc_pos hc_lt hpc hs_pos (by omega) (by omega)
                have hcs_0 : value (2 ^ n) c s = cprev := by
                  have hproj := value_proj_le (show n - 1 ≤ n by omega) hc_pos hc_lt.le hs_pos (by omega)
                  rw [positiveResidue_identity hc_pos hc_lt1.le,
                    positiveResidue_identity hs_pos (by omega : s ≤ 2 ^ (n - 1)),
                    positiveResidue_identity (value_range hc_pos hc_lt.le hs_pos (by omega)).1 hcs_lt.le,
                    hcs_1] at hproj
                  exact hproj
                have hk'_odd : Odd k' := by
                  rcases hk_even with ⟨r, hr⟩; exact ⟨r - 1, by omega⟩
                have hih_prev := ih_prev.2 hk'_odd
                have hcprev_hit : value (2 ^ n) cprev (2 ^ k) = 2 ^ n := hih_prev.1
                have hcprev_gt : 2 ^ (n - 1) < value (2 ^ n) cprev (s + 1) := by
                  simpa [s, show k' - 1 = k - 2 by omega] using hih_prev.2.1
                have hc1_mod : (c + 1) % 2 ^ k = (s + 1) % 2 ^ k := by
                  have h := two_pow_sub_mod (r := k) (s := n - 2) (c := s + 1) (by omega) (by omega)
                  rwa [show 2 ^ (n - 2) - 2 ^ k + (s + 1) = c + 1 by omega] at h
                have hgt : 2 ^ (n - 1) < value (2 ^ n) c (s + 1) := by
                  rw [(value_source (2 ^ n)).next hc_pos hc_lt hs_pos (by omega), hcs_0,
                    value_eq_of_mod_hit (r := k) hcprev_pos hcprev_lt (by omega) hcprev_hit
                      (by omega) (by omega) (by omega) (by omega) hc1_mod]
                  exact hcprev_gt
                have hlt := value_strictMono_of_firstHit hc_pos hc_lt hpc (by omega : 0 < s + 1)
                  (by omega : s + 1 < 2 ^ k) (by omega)
                omega
              exact (hit_iff_dvd hc_pos hc_lt.le hpc (Nat.two_pow_pos k) (by omega)).mpr
                (pow_dvd_pow 2 (by omega : tc ≤ k))
            · -- `k ≥ 5` ODD: `b = t := 2^(k-3)` or `b = 2t := 2^(k-2)`.
              set t := 2 ^ (k - 3)
              have ht_pos : 0 < t := Nat.two_pow_pos _
              have h2t : 2 ^ (k - 2) = 2 * t := by
                change 2 ^ (k - 2) = 2 * 2 ^ (k - 3)
                rw [show k - 2 = (k - 3) + 1 by omega, pow_succ, Nat.mul_comm]
              have h4t : 2 ^ (k - 1) = 4 * t := by
                change 2 ^ (k - 1) = 4 * 2 ^ (k - 3)
                rw [show k - 1 = (k - 3) + 2 by omega, pow_add]; ring
              have h8t : 2 ^ k = 8 * t := by
                change 2 ^ k = 8 * 2 ^ (k - 3)
                conv_lhs => rw [show k = (k - 3) + 3 by omega, pow_add]
                ring
              have h16t : 2 ^ (k + 1) = 16 * t := by
                change 2 ^ (k + 1) = 16 * 2 ^ (k - 3)
                rw [show k + 1 = (k - 3) + 4 by omega, pow_add]; ring
              -- Outer IH at even `k + 1 < n`: `value (2^(k+1)) (2t) (2t) = 12t`.
              have hk1_even : Even (k + 1) := by
                rcases hk_odd with ⟨r, hr⟩; exact ⟨r + 1, by omega⟩
              have hfh_k1 := (ih_outer (k + 1) (by omega) (by omega)).1 hk1_even
              have h2t2t_k1 : value (2 ^ (k + 1)) (2 * t) (2 * t) = 12 * t := by
                have hv := value_sub_three_of_typeA (n := k + 1) (by omega) hfh_k1
                rw [show k + 1 - 3 = k - 2 by omega, h2t] at hv; omega
              -- Outer IH at odd `k`: `value (2^k) t t = 2t` and `value (2^k) t (2t) = 4t`.
              have hfh_k := (ih_outer k (by omega) (by omega)).2 hk_odd
              obtain ⟨htt_k, ht2t_k⟩ := value_sub_three_of_typeB (n := k) (by omega) hfh_k
              -- Deduce `value (2^(k+1)) t (2t) = 12t` (else `= 4t`, forcing `(2t)*(2t) = 4t`).
              have ht2t_k1 : value (2 ^ (k + 1)) t (2 * t) = 12 * t := by
                have hproj := value_proj_le (m := k) (n := k + 1) (Nat.le_succ k) ht_pos (by omega)
                  (by omega : 0 < 2 * t) (by omega)
                rw [positiveResidue_identity ht_pos (by omega : t ≤ 2 ^ k),
                  positiveResidue_identity (by omega : 0 < 2 * t) (by omega : 2 * t ≤ 2 ^ k)] at hproj
                rw [show 2 ^ (k - 2) = 2 * t from h2t, show 2 ^ (k - 1) = 4 * t from h4t] at ht2t_k
                rw [ht2t_k] at hproj
                set v := value (2 ^ (k + 1)) t (2 * t)
                obtain ⟨hv_pos, hv_le, _⟩ := value_range (N := 2 ^ (k + 1)) (a := t) (b := 2 * t)
                  ht_pos (by omega) (by omega) (by omega)
                have hv_mod : (v - 1) % (8 * t) = 4 * t - 1 := by
                  unfold PositiveResidue at hproj; rw [h8t] at hproj; omega
                have hdiv := Nat.div_add_mod (v - 1) (8 * t)
                have hv_le' : v ≤ 16 * t := by rw [← h16t]; exact hv_le
                have hv_cases : v = 4 * t ∨ v = 12 * t := by
                  have hq_lt : (v - 1) / (8 * t) < 2 := by
                    by_contra! hge
                    have h1 : (8 * t) * 2 ≤ (8 * t) * ((v - 1) / (8 * t)) := Nat.mul_le_mul_left _ hge
                    omega
                  rcases Nat.eq_zero_or_pos ((v - 1) / (8 * t)) with hq | hpos
                  · left; rw [hq, Nat.mul_zero, Nat.zero_add, hv_mod] at hdiv; omega
                  · right
                    have hq1 : (v - 1) / (8 * t) = 1 := by omega
                    rw [hq1, Nat.mul_one, hv_mod] at hdiv; omega
                rcases hv_cases with hv4 | hv12
                · exfalso
                  -- Since `v = 4t < 8t`, `value (2^(k+1)) t t < 4t`, hence `= 2t`.
                  obtain ⟨pt, hpt⟩ := firstHit_any_row (N := 2 ^ (k + 1)) ht_pos (by omega)
                  have hpt_gt : 2 * t < pt := by
                    by_contra! hle
                    have hdvd : pt ∣ 2 * t := by
                      obtain ⟨rt, _, rfl⟩ := firstHit_eq_two_pow ht_pos (by omega) hpt
                      have hrt : rt ≤ k - 2 := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp (by omega)
                      exact h2t ▸ pow_dvd_pow 2 hrt
                    have htop := (hit_iff_dvd ht_pos (by omega) hpt (by omega : 0 < 2 * t) (by omega)).mpr hdvd
                    omega
                  have htt_lt : value (2 ^ (k + 1)) t t < 4 * t := by
                    rw [← hv4]
                    exact value_strictMono_of_firstHit ht_pos (by omega) hpt ht_pos (by omega) (by omega)
                  have htt_k1 : value (2 ^ (k + 1)) t t = 2 * t := by
                    have hp2 := value_proj_le (m := k) (n := k + 1) (Nat.le_succ k) ht_pos (by omega) ht_pos (by omega)
                    rw [positiveResidue_identity ht_pos (by omega : t ≤ 2 ^ k),
                      positiveResidue_identity (value_range ht_pos (by omega : t ≤ 2 ^ (k + 1)) ht_pos (by omega)).1
                        (by omega : value (2 ^ (k + 1)) t t ≤ 2 ^ k), htt_k, h2t] at hp2
                    exact hp2
                  have hld : value (2 ^ (k + 1)) (2 * t) (2 * t) = 4 * t := by
                    calc value (2 ^ (k + 1)) (2 * t) (2 * t)
                        = value (2 ^ (k + 1)) (value (2 ^ (k + 1)) t t) (value (2 ^ (k + 1)) t t) := by
                            rw [htt_k1]
                      _ = value (2 ^ (k + 1)) t (value (2 ^ (k + 1)) t t) :=
                            (dyadic_left_distrib (k + 1) ht_pos (by omega) ht_pos (by omega) ht_pos (by omega)).symm
                      _ = value (2 ^ (k + 1)) t (2 * t) := by rw [htt_k1]
                      _ = 4 * t := hv4
                  omega
                · exact hv12
              -- Now in `A_{n-1}`, let `c1 = ck + 2t = A * (2t)`. For both `b = t` and `b = 2t`,
              -- `c * c1 = A * (b * (2t)) = A * (12t) > A * (8t) = 2^(n-2)`.
              set c1 := ck + 2 * t
              have hc1_pos : 0 < c1 := by omega
              have hc1_lt1 : c1 < 2 ^ (n - 1) := by omega
              have hA_2t : value (2 ^ (n - 1)) ck (2 * t) = c1 := by
                have h := value_half_sub_two_pow (m := n - 1) (j := k) (b := 2 * t) (by omega) (by omega)
                  (by omega) (by omega)
                simpa [ck, c1, show n - 1 - 1 = n - 2 by omega] using h
              have hA_b : value (2 ^ (n - 1)) ck b = c := by
                have h := value_half_sub_two_pow (m := n - 1) (j := k) (b := b) (by omega) (by omega)
                  hb_pos (by omega)
                simp only [show n - 1 - 1 = n - 2 by omega] at h
                rw [show ck = 2 ^ (n - 2) - 2 ^ k from rfl, h]; omega
              have hb2t_k1 : value (2 ^ (k + 1)) b (2 * t) = 12 * t := by
                rcases hb_two with hb1 | hb2
                · rw [hb1]; exact ht2t_k1
                · rw [hb2, h2t]; exact h2t2t_k1
              have hprod_gt : 2 ^ (n - 2) < value (2 ^ (n - 1)) c c1 := by
                have hld : value (2 ^ (n - 1)) c c1 =
                    value (2 ^ (n - 1)) ck (value (2 ^ (n - 1)) b (2 * t)) := by
                  rw [← hA_b, ← hA_2t]
                  exact (dyadic_left_distrib (n - 1) hck_pos hck_lt1.le hb_pos (by omega) (by omega) (by omega)).symm
                rw [hld]
                have hproj := value_proj_le (m := k + 1) (n := n - 1) (by omega) hb_pos (by omega)
                  (by omega : 0 < 2 * t) (by omega)
                rw [positiveResidue_identity hb_pos (by omega : b ≤ 2 ^ (k + 1)),
                  positiveResidue_identity (by omega : 0 < 2 * t) (by omega : 2 * t ≤ 2 ^ (k + 1)),
                  hb2t_k1] at hproj
                obtain ⟨hv_pos, hv_le, _⟩ := value_range (N := 2 ^ (n - 1)) (a := b) (b := 2 * t)
                  hb_pos (by omega) (by omega) (by omega)
                have hmod : value (2 ^ (n - 1)) b (2 * t) % 2 ^ (k + 1) = (12 * t) % 2 ^ (k + 1) :=
                  mod_eq_of_positiveResidue (Nat.two_pow_pos _) hv_pos (by omega) (by omega) hproj
                rw [value_eq_of_mod_hit (r := k + 1) hck_pos hck_lt1 (by omega) hA_hit
                  hv_pos hv_le (by omega) (by omega) hmod, ← hA_half]
                exact value_strictMono_of_firstHit hck_pos hck_lt1 hA_fh (Nat.two_pow_pos k) (by omega) (by omega)
              -- Deduce `p_{n-1}(c) ∣ 4t = 2^(k-1)`, hence `p_n(c) ∣ 8t = 2^k`.
              have hhit2 : value (2 ^ (n - 2)) c (2 ^ (k - 1)) = 2 ^ (n - 2) := by
                have h := hit_sub_pow_of_lt (m := n - 2) (k := k) (r := b) (by omega) (by omega)
                  hb_pos hb_lt
                rwa [← hc_eq] at h
              have hhit1_8t : value (2 ^ (n - 1)) c (2 ^ k) = 2 ^ (n - 1) := by
                have h := hit_next_double (n := n - 2) (r := k - 1) hc_pos hc_lt2.le (by omega) hhit2
                rwa [show n - 2 + 1 = n - 1 by omega, show k - 1 + 1 = k by omega] at h
              obtain ⟨pc1, hpc1⟩ := firstHit_any_row (N := 2 ^ (n - 1)) hc_pos hc_lt1.le
              obtain ⟨tc1, _, rfl⟩ := firstHit_eq_two_pow hc_pos hc_lt1.le hpc1
              have htc1_le : tc1 ≤ k := by
                have hd := (hit_iff_dvd hc_pos hc_lt1.le hpc1 (Nat.two_pow_pos k) (by omega)).mp hhit1_8t
                exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp (Nat.le_of_dvd (Nat.two_pow_pos k) hd)
              have htc1_ne : tc1 ≠ k := by
                intro heq; subst heq
                have hhalf := value_half_of_firstHit_double (n := n - 1) (r := k - 1) (by omega) hc_pos hc_lt2
                  (by omega) (by rwa [show k - 1 + 1 = k by omega])
                  (by rwa [show n - 1 - 1 = n - 2 by omega])
                have hc1_mod : c1 % 2 ^ k = (2 * t) % 2 ^ k := by
                  have h := two_pow_sub_mod (r := k) (s := n - 2) (c := 2 * t) (by omega) (by omega)
                  rwa [show 2 ^ (n - 2) - 2 ^ k + 2 * t = c1 by simp [c1, ck]] at h
                have heq2 : value (2 ^ (n - 1)) c c1 = value (2 ^ (n - 1)) c (2 * t) :=
                  value_eq_of_mod_hit (r := k) hc_pos hc_lt1 (by omega) hhit1_8t
                    hc1_pos hc1_lt1.le (by omega) (by omega) hc1_mod
                have hlt := value_strictMono_of_firstHit hc_pos hc_lt1 hpc1 (by omega : 0 < 2 * t)
                  (by omega : 2 * t < 2 ^ (k - 1)) (by omega)
                rw [heq2] at hprod_gt
                simp only [show n - 1 - 1 = n - 2 by omega] at hhalf
                omega
              have hhit1_4t : value (2 ^ (n - 1)) c (2 ^ (k - 1)) = 2 ^ (n - 1) :=
                (hit_iff_dvd hc_pos hc_lt1.le hpc1 (Nat.two_pow_pos (k - 1)) (by omega)).mpr
                  (pow_dvd_pow 2 (by omega : tc1 ≤ k - 1))
              have hhit0 := hit_next_double (n := n - 1) (r := k - 1) hc_pos hc_lt1.le (by omega) hhit1_4t
              rwa [show n - 1 + 1 = n by omega, show k - 1 + 1 = k by omega] at hhit0
    -- Step B: From `hinterval`, `value (2^n) ck b = ck + b` for all `1 ≤ b ≤ 2^k' = 2^(k-1)`.
    have hlin_half : ∀ b, 0 < b → b ≤ 2 ^ k' → value (2 ^ n) ck b = ck + b := by
      intro b hb
      induction b with
      | zero => omega
      | succ b ihb =>
        intro hb_le
        cases b with
        | zero => exact (value_source (2 ^ n)).first hck_pos hck_lt
        | succ b =>
          rw [(value_source (2 ^ n)).next hck_pos hck_lt (by omega) (by omega),
            ihb (by omega) (by omega)]
          set c := ck + (b + 1)
          have hhit_c : value (2 ^ n) c (2 ^ k) = 2 ^ n := hinterval c (by omega) (by omega)
          have hdvd_ck : 2 ^ k ∣ ck := Nat.dvd_sub (pow_dvd_pow 2 (by omega)) dvd_rfl
          have hmod_ck : (ck + 1) % 2 ^ k = 1 % 2 ^ k := by
            obtain ⟨q, hq⟩ := hdvd_ck; rw [hq, Nat.mul_comm, Nat.mul_add_mod_self_right]
          rw [value_eq_of_mod_hit (r := k) (by omega) (by omega) (by omega) hhit_c
            (by omega) (by omega) (by omega) (by omega) hmod_ck,
            (value_source (2 ^ n)).first (by omega) (by omega)]
          omega
    have hck_at_half : value (2 ^ n) ck (2 ^ k') = cprev := by
      rw [hlin_half (2 ^ k') (Nat.two_pow_pos k') le_rfl]; omega
    -- Also `FirstHit (2^(n-1)) ck (2^(k+1))` by Lemma 0.3, so `p_n(ck) ∣ 2^(k+2)`.
    have hck_fh1 : FirstHit (2 ^ (n - 1)) ck (2 ^ (k + 1)) := by
      have h := firstHit_half_sub_two_pow (m := n - 1) (j := k) (by omega) (by omega)
      simpa [ck, show n - 1 - 1 = n - 2 by omega] using h
    have hck_hit1 : value (2 ^ (n - 1)) ck (2 ^ (k + 1)) = 2 ^ (n - 1) :=
      (hit_iff_dvd hck_pos hck_lt1.le hck_fh1 (Nat.two_pow_pos _) (by omega)).mpr dvd_rfl
    have hck_hit0 : value (2 ^ n) ck (2 ^ (k + 2)) = 2 ^ n := by
      have h := hit_next_double (n := n - 1) (r := k + 1) hck_pos hck_lt1.le (by omega) hck_hit1
      rwa [show n - 1 + 1 = n by omega] at h
    constructor
    · -- Even `k` (`k'` odd): linear all the way to `2^(k+1)`, hitting `2^(n-1)`.
      intro hk_even
      have hk'_odd : Odd k' := by rcases hk_even with ⟨r, hr⟩; exact ⟨r - 1, by omega⟩
      have hih_p := ih_prev.2 hk'_odd
      have hcprev_hit : value (2 ^ n) cprev (2 ^ k) = 2 ^ n := hih_p.1
      have hdvd_ck : 2 ^ k ∣ ck := Nat.dvd_sub (pow_dvd_pow 2 (by omega)) dvd_rfl
      have hmod_ck : (ck + 1) % 2 ^ k = 1 % 2 ^ k := by
        obtain ⟨q, hq⟩ := hdvd_ck; rw [hq, Nat.mul_comm, Nat.mul_add_mod_self_right]
      -- Linear up to `2^k`: `value (2^n) ck b = ck + b` for `1 ≤ b ≤ 2^k`.
      have hlin_full : ∀ b, 0 < b → b ≤ 2 ^ k → value (2 ^ n) ck b = ck + b := by
        intro b hb
        induction b with
        | zero => omega
        | succ b ihb =>
          intro hb_le
          by_cases hle' : b + 1 ≤ 2 ^ k'
          · exact hlin_half (b + 1) hb hle'
          · rw [(value_source (2 ^ n)).next hck_pos hck_lt (by omega) (by omega),
              ihb (by omega) (by omega)]
            set c := ck + b
            have hhit_c : value (2 ^ n) c (2 ^ k) = 2 ^ n := by
              by_cases hceq : c = cprev
              · rw [hceq]; exact hcprev_hit
              · -- `cprev < c < 2^(n-2)`, so `p_{n-2}(c) ∣ 2^(k'-1)` ⇒ `p_n(c) ∣ 2^k`.
                have hk'_pos : 1 ≤ k' := by
                  rcases hk'_odd with ⟨r, hr⟩; omega
                have h2 := hit_sub_pow_of_lt (m := n - 2) (k := k') (r := c - cprev) hk'_pos
                  (by omega) (by omega) (by omega)
                rw [show 2 ^ (n - 2) - 2 ^ k' + (c - cprev) = c by omega] at h2
                have h1 := hit_next_double (n := n - 2) (r := k' - 1) (by omega) (by omega) (by omega) h2
                rw [show n - 2 + 1 = n - 1 by omega] at h1
                have h0 := hit_next_double (n := n - 1) (r := k' - 1 + 1) (by omega) (by omega) (by omega) h1
                rwa [show n - 1 + 1 = n by omega, show k' - 1 + 1 + 1 = k by omega] at h0
            rw [value_eq_of_mod_hit (r := k) (by omega) (by omega) (by omega) hhit_c
              (by omega) (by omega) (by omega) (by omega) hmod_ck,
              (value_source (2 ^ n)).first (by omega) (by omega)]
            omega
      have hck_at_full : value (2 ^ n) ck (2 ^ k) = 2 ^ (n - 2) := by
        rw [hlin_full (2 ^ k) (Nat.two_pow_pos k) le_rfl]; omega
      -- Second half `2^k + 1 .. 2^(k+1)`: `value (2^n) ck (2^k + j) = 2^(n-1) - 2^k + j`.
      have hlin_second : ∀ j, 0 < j → j ≤ 2 ^ k →
          value (2 ^ n) ck (2 ^ k + j) = 2 ^ (n - 1) - 2 ^ k + j := by
        intro j hj
        induction j with
        | zero => omega
        | succ j ihj =>
          intro hj_le
          cases j with
          | zero =>
            rw [(value_source (2 ^ n)).next hck_pos hck_lt (Nat.two_pow_pos k) (by omega),
              hck_at_full, value_quarter_row (by omega) (by omega) (by omega)]
            omega
          | succ j =>
            rw [show 2 ^ k + (j + 1 + 1) = (2 ^ k + (j + 1)) + 1 by omega,
              (value_source (2 ^ n)).next hck_pos hck_lt (by omega) (by omega),
              ihj (by omega) (by omega)]
            set c := 2 ^ (n - 1) - 2 ^ k + (j + 1)
            have h1 := hit_sub_pow_of_lt (m := n - 1) (k := k) (r := j + 1) (by omega)
              (by omega) (by omega) (by omega)
            have h0 := hit_next_double (n := n - 1) (r := k - 1) (by omega) (by omega) (by omega) h1
            rw [show n - 1 + 1 = n by omega, show k - 1 + 1 = k by omega] at h0
            rw [value_eq_of_mod_hit (r := k) (by omega) (by omega) (by omega) h0
              (by omega) (by omega) (by omega) (by omega) hmod_ck,
              (value_source (2 ^ n)).first (by omega) (by omega)]
            omega
      have hck_at_2k : value (2 ^ n) ck (2 ^ (k + 1)) = 2 ^ (n - 1) := by
        have h := hlin_second (2 ^ k) (Nat.two_pow_pos k) le_rfl
        have hkk : 2 ^ k + 2 ^ k = 2 ^ (k + 1) := by omega
        rw [hkk] at h
        omega
      have hck_fh : FirstHit (2 ^ n) ck (2 ^ (k + 2)) := by
        obtain ⟨p, hp⟩ := firstHit_any_row (N := 2 ^ n) hck_pos hck_lt.le
        obtain ⟨t, _, rfl⟩ := firstHit_eq_two_pow hck_pos hck_lt.le hp
        have ht_le : t ≤ k + 2 := by
          have hd := (hit_iff_dvd hck_pos hck_lt.le hp (Nat.two_pow_pos _)
            (pow_le_pow_right₀ (by decide) (by omega))).mp hck_hit0
          exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp (Nat.le_of_dvd (Nat.two_pow_pos _) hd)
        have ht_gt : k + 1 < t := by
          by_contra! hle
          have htop := (hit_iff_dvd hck_pos hck_lt.le hp (Nat.two_pow_pos _) (by omega)).mpr
            (pow_dvd_pow 2 hle)
          omega
        have : t = k + 2 := by omega
        rwa [this] at hp
      exact ⟨hck_fh, hck_at_2k, hlin_full⟩
    · -- Odd `k` (`k'` even): `ck * (2^k' + 1) > 2^(n-1)`, forcing `p_n(ck) ∣ 2^(k+1)`.
      intro hk_odd
      have hk'_even : Even k' := by rcases hk_odd with ⟨r, hr⟩; exact ⟨r, by omega⟩
      have hih_p := ih_prev.1 hk'_even
      have hcprev_fh : FirstHit (2 ^ n) cprev (2 ^ (k + 1)) := by
        simpa [k, show k' + 2 = k + 1 by omega] using hih_p.1
      have hcprev_half : value (2 ^ n) cprev (2 ^ k) = 2 ^ (n - 1) := hih_p.2.1
      have hcprev_hit : value (2 ^ n) cprev (2 ^ (k + 1)) = 2 ^ n :=
        (hit_iff_dvd hcprev_pos hcprev_lt.le hcprev_fh (Nat.two_pow_pos _) (by omega)).mpr dvd_rfl
      have hmod_ck : (ck + 1) % 2 ^ (k + 1) = (2 ^ k + 1) % 2 ^ (k + 1) := by
        have h2_le_k : 2 ≤ 2 ^ k := by
          have : 2 ^ 1 ≤ 2 ^ k := pow_le_pow_right₀ (by decide) (by omega)
          simpa using this
        have h := two_pow_sub_mod (r := k + 1) (s := n - 2) (c := 2 ^ k + 1) (by omega) (by omega)
        have heq : 2 ^ (n - 2) - 2 ^ (k + 1) + (2 ^ k + 1) = ck + 1 := by
          change 2 ^ (n - 2) - 2 ^ (k + 1) + (2 ^ k + 1) = 2 ^ (n - 2) - 2 ^ k + 1
          omega
        rwa [heq] at h
      have hgt : 2 ^ (n - 1) < value (2 ^ n) ck (2 ^ k' + 1) := by
        rw [(value_source (2 ^ n)).next hck_pos hck_lt (Nat.two_pow_pos k') (by omega),
          hck_at_half,
          value_eq_of_mod_hit (r := k + 1) hcprev_pos hcprev_lt (by omega) hcprev_hit
            (by omega) (by omega) (by omega) (by omega) hmod_ck,
          ← hcprev_half]
        exact value_strictMono_of_firstHit hcprev_pos hcprev_lt hcprev_fh (Nat.two_pow_pos k)
          (by omega) (by omega)
      have hhit_odd : value (2 ^ n) ck (2 ^ (k + 1)) = 2 ^ n := by
        obtain ⟨p, hp⟩ := firstHit_any_row (N := 2 ^ n) hck_pos hck_lt.le
        obtain ⟨t, _, rfl⟩ := firstHit_eq_two_pow hck_pos hck_lt.le hp
        have ht_le : t ≤ k + 2 := by
          have hd := (hit_iff_dvd hck_pos hck_lt.le hp (Nat.two_pow_pos _)
            (pow_le_pow_right₀ (by decide) (by omega))).mp hck_hit0
          exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp (Nat.le_of_dvd (Nat.two_pow_pos _) hd)
        have ht_ne : t ≠ k + 2 := by
          intro heq; subst heq
          have hhalf := value_half_of_firstHit_double (n := n) (r := k + 1) (by omega) hck_pos hck_lt1
            (by omega) hp hck_hit1
          have hlt := value_strictMono_of_firstHit hck_pos hck_lt hp (by omega : 0 < 2 ^ k' + 1)
            (by omega : 2 ^ k' + 1 < 2 ^ (k + 1)) (by
              have : 2 ^ (k + 1) < 2 ^ (k + 2) := Nat.pow_lt_pow_right (by decide) (by omega)
              omega)
          omega
        exact (hit_iff_dvd hck_pos hck_lt.le hp (Nat.two_pow_pos _) (by omega)).mpr
          (pow_dvd_pow 2 (by omega : t ≤ k + 1))
      exact ⟨hhit_odd, by simpa [show k - 1 = k' by omega] using hgt,
        by simpa [show k - 1 = k' by omega] using hlin_half⟩

/-- **All-`n` Eighth-Row Parity Theorem**: for every `n ≥ 4`,
    - even `n` ⇒ `FirstHit (2^n) (2^(n-3)) (2^(n-2))` (Type A),
    - odd `n` ⇒ `FirstHit (2^n) (2^(n-3)) (2^(n-1))` (Type B). -/
theorem eighth_row_parity (n : ℕ) (hn : 4 ≤ n) :
    (Even n → FirstHit (2 ^ n) (2 ^ (n - 3)) (2 ^ (n - 2))) ∧
    (Odd n → FirstHit (2 ^ n) (2 ^ (n - 3)) (2 ^ (n - 1))) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    by_cases hn4 : n = 4
    · subst hn4
      exact ⟨fun _ => value_16_base.1, fun hodd => absurd hodd (by decide)⟩
    · have hn5 : 5 ≤ n := by omega
      have hq := quarter_sub_two_pow_parity_aux hn5 (fun m hm4 hmn => ih m hmn hm4) (n - 3) le_rfl
      have hsub : 2 ^ (n - 2) - 2 ^ (n - 3) = 2 ^ (n - 3) := by
        have : 2 ^ (n - 2) = 2 * 2 ^ (n - 3) := by
          rw [show n - 2 = (n - 3) + 1 by omega, pow_succ, Nat.mul_comm]
        omega
      constructor
      · intro hn_even
        have hk_odd : Odd (n - 3) := by rcases hn_even with ⟨r, hr⟩; exact ⟨r - 2, by omega⟩
        have hhit := (hq.2 hk_odd).1
        rw [hsub, show n - 3 + 1 = n - 2 by omega] at hhit
        rcases firstHit_sub_three_dichotomy hn with hA | hB
        · exact hA
        · exfalso
          have hd := (hit_iff_dvd (Nat.two_pow_pos _) (pow_le_pow_right₀ (by decide) (by omega))
            hB (Nat.two_pow_pos _) (pow_le_pow_right₀ (by decide) (by omega))).mp hhit
          have hle := Nat.le_of_dvd (Nat.two_pow_pos _) hd
          have hlt : 2 ^ (n - 2) < 2 ^ (n - 1) := Nat.pow_lt_pow_right (by decide) (by omega)
          omega
      · intro hn_odd
        have hk_even : Even (n - 3) := by rcases hn_odd with ⟨r, hr⟩; exact ⟨r - 1, by omega⟩
        have hfh := (hq.1 hk_even).1
        rwa [hsub, show n - 3 + 2 = n - 1 by omega] at hfh

/-- Full `c_k = 2^(n-2) - 2^k` parity theorem for all `n ≥ 5` and `k ≤ n - 3`. -/
theorem quarter_sub_two_pow_parity {n k : ℕ} (hn : 5 ≤ n) (hk : k ≤ n - 3) :
    (Even k →
      FirstHit (2 ^ n) (2 ^ (n - 2) - 2 ^ k) (2 ^ (k + 2)) ∧
      value (2 ^ n) (2 ^ (n - 2) - 2 ^ k) (2 ^ (k + 1)) = 2 ^ (n - 1) ∧
      ∀ b, 0 < b → b ≤ 2 ^ k →
        value (2 ^ n) (2 ^ (n - 2) - 2 ^ k) b = 2 ^ (n - 2) - 2 ^ k + b) ∧
    (Odd k →
      value (2 ^ n) (2 ^ (n - 2) - 2 ^ k) (2 ^ (k + 1)) = 2 ^ n ∧
      2 ^ (n - 1) < value (2 ^ n) (2 ^ (n - 2) - 2 ^ k) (2 ^ (k - 1) + 1) ∧
      ∀ b, 0 < b → b ≤ 2 ^ (k - 1) →
        value (2 ^ n) (2 ^ (n - 2) - 2 ^ k) b = 2 ^ (n - 2) - 2 ^ k + b) :=
  quarter_sub_two_pow_parity_aux hn (fun m hm4 _ => eighth_row_parity m hm4) k hk

/-- **Branch A holds unconditionally for every even `n ≥ 4`**. -/
theorem branchA_of_even {n : ℕ} (hn : 4 ≤ n) (heven : Even n) :
    value (2 ^ n) (2 ^ (n - 3)) (2 ^ (n - 2)) = 2 ^ n ∧
    value (2 ^ (n + 1)) (2 ^ (n - 2)) (2 ^ (n - 1)) = 2 ^ n := by
  have hfh_n := (eighth_row_parity n hn).1 heven
  have h1 : value (2 ^ n) (2 ^ (n - 3)) (2 ^ (n - 2)) = 2 ^ n :=
    (hit_iff_dvd (Nat.two_pow_pos _) (pow_le_pow_right₀ (by decide) (by omega)) hfh_n
      (Nat.two_pow_pos _) (pow_le_pow_right₀ (by decide) (by omega))).mpr dvd_rfl
  have hodd : Odd (n + 1) := by rcases heven with ⟨r, hr⟩; exact ⟨r, by omega⟩
  have hfh_n1 := (eighth_row_parity (n + 1) (by omega)).2 hodd
  have h2 := (value_sub_three_of_typeB (n := n + 1) (by omega) hfh_n1).2
  simp only [show n + 1 - 3 = n - 2 by omega, show n + 1 - 2 = n - 1 by omega,
    show n + 1 - 1 = n by omega] at h2
  exact ⟨h1, h2⟩

/-- **Forbidden Band Theorem**: for every even `m ≥ 6`, every `y ∈ [2^(m-4), 2^(m-3))`,
    and every `1 ≤ r ≤ 2^m`, `value (2^m) y r` never lands in `(2^(m-3), 2^(m-1)]`. -/
theorem forbidden_band_even {m : ℕ} (hm : 6 ≤ m) (heven : Even m) :
    ∀ y, 2 ^ (m - 4) ≤ y → y < 2 ^ (m - 3) →
      ∀ r, 0 < r → r ≤ 2 ^ m →
        value (2 ^ m) y r ≤ 2 ^ (m - 3) ∨ 2 ^ (m - 1) < value (2 ^ m) y r := by
  set a := 2 ^ (m - 4)
  have ha_pos : 0 < a := Nat.two_pow_pos _
  have h2a : 2 ^ (m - 3) = 2 * a := by
    change 2 ^ (m - 3) = 2 * 2 ^ (m - 4)
    rw [show m - 3 = (m - 4) + 1 by omega, pow_succ, Nat.mul_comm]
  have h4a : 2 ^ (m - 2) = 4 * a := by
    change 2 ^ (m - 2) = 4 * 2 ^ (m - 4)
    rw [show m - 2 = (m - 4) + 2 by omega, pow_add]; ring
  have h8a : 2 ^ (m - 1) = 8 * a := by
    change 2 ^ (m - 1) = 8 * 2 ^ (m - 4)
    rw [show m - 1 = (m - 4) + 3 by omega, pow_add]; ring
  have h16a : 2 ^ m = 16 * a := by
    change 2 ^ m = 16 * 2 ^ (m - 4)
    conv_lhs => rw [show m = (m - 4) + 4 by omega, pow_add]
    ring
  -- Key base fact at `y = 2a = 2^(m-3)`: for all `u ∈ [a + 1, 2a]`, `value (2^m) (2a) u > 8a`.
  have h2a_gt : ∀ u, a + 1 ≤ u → u ≤ 2 * a → 2 ^ (m - 1) < value (2 ^ m) (2 ^ (m - 3)) u := by
    have hk_odd : Odd (m - 3) := by rcases heven with ⟨r, hr⟩; exact ⟨r - 2, by omega⟩
    have hq := (quarter_sub_two_pow_parity (n := m) (k := m - 3) (by omega) le_rfl).2 hk_odd
    have hbase : 2 ^ (m - 1) < value (2 ^ m) (2 ^ (m - 3)) (a + 1) := by
      have h := hq.2.1
      rwa [show 2 ^ (m - 2) - 2 ^ (m - 3) = 2 ^ (m - 3) by omega,
        show m - 3 - 1 = m - 4 by omega] at h
    have hfh := (eighth_row_parity m (by omega)).1 heven
    intro u hu1 hu2
    rcases hu1.eq_or_lt with rfl | hlt
    · exact hbase
    · exact hbase.trans (value_strictMono_of_firstHit (by omega) (by omega) hfh
        (by omega) hlt (by omega))
  -- Backward induction on `d = 2^(m-3) - y` (`1 ≤ d ≤ a`).
  suffices hback : ∀ d, 0 < d → d ≤ a →
      ∀ r, 0 < r → r ≤ 2 ^ m →
        value (2 ^ m) (2 ^ (m - 3) - d) r ≤ 2 ^ (m - 3) ∨
        2 ^ (m - 1) < value (2 ^ m) (2 ^ (m - 3) - d) r by
    intro y hy1 hy2 r hr1 hr2
    have h := hback (2 ^ (m - 3) - y) (by omega) (by omega) r hr1 hr2
    rwa [show 2 ^ (m - 3) - (2 ^ (m - 3) - y) = y by omega] at h
  intro d
  induction d using Nat.strong_induction_on with
  | _ d ih =>
    intro hd1 hd2 r hr1 hr2
    set y := 2 ^ (m - 3) - d
    have hy_pos : 0 < y := by omega
    have hy_lt : y < 2 ^ m := by omega
    induction r with
    | zero => omega
    | succ r ihr =>
      cases r with
      | zero =>
        left
        rw [(value_source (2 ^ m)).first hy_pos hy_lt]
        omega
      | succ r =>
        have hprev := ihr (by omega) (by omega)
        set z := value (2 ^ m) y (r + 1)
        obtain ⟨hz_pos, hz_le, hz_gt⟩ := value_range hy_pos hy_lt.le (by omega : 0 < r + 1) (by omega)
        have hz_gt_y : y < z := hz_gt hy_lt
        rw [(value_source (2 ^ m)).next hy_pos hy_lt (by omega) (by omega)]
        rcases hprev with hle | hgt
        · rcases hle.eq_or_lt with heq | hlt
          · right
            have heq' : value (2 ^ m) y (r + 1) = 2 ^ (m - 3) := heq
            rw [heq']
            exact h2a_gt (y + 1) (by omega) (by omega)
          · have hsub := ih (2 ^ (m - 3) - z) (by omega) (by omega) (by omega) (y + 1) (by omega) (by omega)
            rwa [show 2 ^ (m - 3) - (2 ^ (m - 3) - z) = z by omega] at hsub
        · rcases hz_le.eq_or_lt with htop | hlt_top
          · left
            rw [htop, (value_source (2 ^ m)).top (by omega) (by omega)]
            omega
          · right
            have hstep := (value_range hz_pos hz_le (by omega : 0 < y + 1) (by omega)).2.2 hlt_top
            omega

/-- For odd `n ≥ 5`, `value (2^(n+1)) (2^(n-3)) (2^(n-3)) = 2^(n-2)`. -/
theorem value_sub_four_diag_odd {n : ℕ} (hn : 5 ≤ n) (hodd : Odd n) :
    value (2 ^ (n + 1)) (2 ^ (n - 3)) (2 ^ (n - 3)) = 2 ^ (n - 2) := by
  set a := 2 ^ (n - 3)
  have ha_pos : 0 < a := Nat.two_pow_pos _
  have h2a : 2 ^ (n - 2) = 2 * a := by
    change 2 ^ (n - 2) = 2 * 2 ^ (n - 3)
    rw [show n - 2 = (n - 3) + 1 by omega, pow_succ, Nat.mul_comm]
  have h4a : 2 ^ (n - 1) = 4 * a := by
    change 2 ^ (n - 1) = 4 * 2 ^ (n - 3)
    rw [show n - 1 = (n - 3) + 2 by omega, pow_add]; ring
  have h8a : 2 ^ n = 8 * a := by
    change 2 ^ n = 8 * 2 ^ (n - 3)
    conv_lhs => rw [show n = (n - 3) + 3 by omega, pow_add]
    ring
  have h16a : 2 ^ (n + 1) = 16 * a := by
    change 2 ^ (n + 1) = 16 * 2 ^ (n - 3)
    rw [show n + 1 = (n - 3) + 4 by omega, pow_add]; ring
  have heven_m : Even (n + 1) := by rcases hodd with ⟨r, hr⟩; exact ⟨r + 1, by omega⟩
  have hk_even : Even (n - 3) := by rcases hodd with ⟨r, hr⟩; exact ⟨r - 1, by omega⟩
  have hlin_n : ∀ b, 0 < b → b ≤ a → value (2 ^ n) a b = a + b := by
    have hq := (quarter_sub_two_pow_parity (n := n) (k := n - 3) hn le_rfl).1 hk_even
    intro b hb1 hb2
    have h := hq.2.2 b hb1 hb2
    rwa [show 2 ^ (n - 2) - 2 ^ (n - 3) = a by omega] at h
  -- Every `y ∈ (a, 2a)` has `p_n(y) ∣ a` (from `y * (a + 1) = y + 1 = y * 1` in `A_n`),
  -- hence `p_{n+1}(y) ∣ 2a`, and by `forbidden_band_even`, `p_{n+1}(y) ≠ 2a`, so `p_{n+1}(y) ∣ a`!
  have hhit_m : ∀ y, a < y → y < 2 * a → value (2 ^ (n + 1)) y a = 2 ^ (n + 1) := by
    intro y hy1 hy2
    have hy_pos : 0 < y := by omega
    have hy_lt_n : y < 2 ^ n := by omega
    have hy_lt_m : y < 2 ^ (n + 1) := by omega
    -- First show `value (2^n) y a = 2^n`.
    have hstep_n : value (2 ^ n) y (a + 1) = y + 1 := by
      have h1 := (value_source (2 ^ n)).next ha_pos (by omega : a < 2 ^ n) (by omega : 0 < y - a) (by omega)
      rw [hlin_n (y - a) (by omega) (by omega), hlin_n (y - a + 1) (by omega) (by omega)] at h1
      rw [show a + (y - a) = y by omega, show a + (y - a + 1) = y + 1 by omega] at h1
      exact h1.symm
    have hhit_n : value (2 ^ n) y a = 2 ^ n := by
      obtain ⟨py, hpy⟩ := firstHit_any_row (N := 2 ^ n) hy_pos hy_lt_n.le
      obtain ⟨ty, _, rfl⟩ := firstHit_eq_two_pow hy_pos hy_lt_n.le hpy
      have hty_le : ty ≤ n - 3 := by
        by_contra! hgt
        have hge : 2 * a ≤ 2 ^ ty := by
          rw [← h2a]; exact pow_le_pow_right₀ (by decide) (by omega)
        have hlt := value_strictMono_of_firstHit hy_pos hy_lt_n hpy (by omega : 0 < 1)
          (by omega : 1 < a + 1) (by omega)
        rw [(value_source (2 ^ n)).first hy_pos hy_lt_n, hstep_n] at hlt
        omega
      exact (hit_iff_dvd hy_pos hy_lt_n.le hpy ha_pos (by omega)).mpr (pow_dvd_pow 2 hty_le)
    -- Double to `A_{n+1}`: `p_{n+1}(y) ∣ 2a`.
    have hhit_2a : value (2 ^ (n + 1)) y (2 ^ (n - 2)) = 2 ^ (n + 1) := by
      have h := hit_next_double (n := n) (r := n - 3) hy_pos hy_lt_n.le (by omega) hhit_n
      rwa [show n - 3 + 1 = n - 2 by omega] at h
    obtain ⟨pm, hpm⟩ := firstHit_any_row (N := 2 ^ (n + 1)) hy_pos hy_lt_m.le
    obtain ⟨tm, _, rfl⟩ := firstHit_eq_two_pow hy_pos hy_lt_m.le hpm
    have htm_le : tm ≤ n - 2 := by
      have hd := (hit_iff_dvd hy_pos hy_lt_m.le hpm (Nat.two_pow_pos _) (by omega)).mp hhit_2a
      exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp (Nat.le_of_dvd (Nat.two_pow_pos _) hd)
    have htm_ne : tm ≠ n - 2 := by
      intro heq; subst heq
      have hhalf := value_half_of_firstHit_double (n := n + 1) (r := n - 3) (by omega) hy_pos hy_lt_n
        (by omega) (by rwa [show n - 3 + 1 = n - 2 by omega])
        (by simpa using hhit_n)
      have hfb := forbidden_band_even (m := n + 1) (by omega) heven_m y
        (by simp [show n + 1 - 4 = n - 3 by omega]; omega)
        (by simp [show n + 1 - 3 = n - 2 by omega]; omega)
        a ha_pos (by omega)
      simp only [show n + 1 - 3 = n - 2 by omega, show n + 1 - 1 = n by omega] at hfb hhalf
      rw [hhalf] at hfb
      omega
    exact (hit_iff_dvd hy_pos hy_lt_m.le hpm ha_pos (by omega)).mpr (pow_dvd_pow 2 (by omega : tm ≤ n - 3))
  -- Now by induction on `b ≤ a`, `value (2^(n+1)) a b = a + b`.
  have hlin_m : ∀ b, 0 < b → b ≤ a → value (2 ^ (n + 1)) a b = a + b := by
    intro b hb
    induction b with
    | zero => omega
    | succ b ihb =>
      intro hb_le
      cases b with
      | zero => exact (value_source (2 ^ (n + 1))).first ha_pos (by omega)
      | succ b =>
        rw [(value_source (2 ^ (n + 1))).next ha_pos (by omega) (by omega) (by omega),
          ihb (by omega) (by omega)]
        set y := a + (b + 1)
        have hhit_y := hhit_m y (by omega) (by omega)
        have hmod : (a + 1) % a = 1 % a := by
          have h1 : a + 1 = 1 * a + 1 := by omega
          rw [h1, Nat.mul_add_mod_self_right]
        rw [value_eq_of_mod_hit (r := n - 3) (by omega) (by omega) (by omega) hhit_y
          (by omega) (by omega) (by omega) (by omega) hmod,
          (value_source (2 ^ (n + 1))).first (by omega) (by omega)]
        omega
  rw [hlin_m a ha_pos le_rfl]; omega

end AllNParityAndUnconditionalUpperBand

section ProjectionPeriod

/-- Projection period bound:
    `p_n(a) ≤ 2^(n - m) * p_m(PositiveResidue (2^m) a)`. -/
theorem period_le_two_pow_mul_proj {m n a p q : ℕ} (h : m ≤ n)
    (ha : 0 < a) (haN : a ≤ 2 ^ n)
    (hp : FirstHit (2 ^ n) a p)
    (hq : FirstHit (2 ^ m) (PositiveResidue (2 ^ m) a) q) :
    p ≤ 2 ^ (n - m) * q := by
  have heval_m : evalL m (shiftWord (a - 1)) = PositiveResidue (2 ^ m) a := by
    rw [shiftWord_eval, Nat.sub_add_cancel ha]
  have heval_n : evalL n (shiftWord (a - 1)) = a := by
    rw [shiftWord_eval, Nat.sub_add_cancel ha]
    exact positiveResidue_identity ha haN
  suffices ∀ d p', FirstHit (2 ^ (m + d)) (evalL (m + d) (shiftWord (a - 1))) p' →
      p' ≤ 2 ^ d * q by
    have hmn : m + (n - m) = n := Nat.add_sub_of_le h
    have hp' : FirstHit (2 ^ (m + (n - m))) (evalL (m + (n - m)) (shiftWord (a - 1))) p := by
      rw [hmn, heval_n]; exact hp
    exact this (n - m) p hp'
  intro d
  induction d with
  | zero =>
    intro p' hp'
    simp only [Nat.add_zero, pow_zero, Nat.one_mul] at hp' ⊢
    rw [heval_m] at hp'
    have hpos := positiveResidue_pos (2 ^ m) a
    have hle := positiveResidue_le (Nat.two_pow_pos m) a
    have h1 : p' ∣ q := (hit_iff_dvd hpos hle hp' hq.1 hq.2.1).mp hq.2.2.1
    exact Nat.le_of_dvd hq.1 h1
  | succ d ih =>
    intro p' hp'
    have hpos := (evalL_range (m + d) (shiftWord (a - 1))).1
    have hle := (evalL_range (m + d) (shiftWord (a - 1))).2
    obtain ⟨pk, hpk⟩ := firstHit_any_row hpos hle
    have hstep : p' ≤ 2 * pk := period_next hpk (by simpa [Nat.add_assoc] using hp')
    have hih := ih pk hpk
    calc p' ≤ 2 * pk := hstep
      _ ≤ 2 * (2 ^ d * q) := Nat.mul_le_mul_left 2 hih
      _ = 2 ^ (d + 1) * q := by rw [pow_succ]; ring

/-- If `a mod 2^m` dies at `2^k` in `A_m`, then `a` dies at `2^(k + (n - m))` in `A_n`. -/
theorem value_eq_top_of_proj_eq_top {m n a k : ℕ} (h : m ≤ n) (hk : k ≤ m)
    (ha : 0 < a) (haN : a ≤ 2 ^ n)
    (hdead : value (2 ^ m) (PositiveResidue (2 ^ m) a) (2 ^ k) = 2 ^ m) :
    value (2 ^ n) a (2 ^ (k + (n - m))) = 2 ^ n := by
  have hpos_m := positiveResidue_pos (2 ^ m) a
  have hle_m := positiveResidue_le (Nat.two_pow_pos m) a
  obtain ⟨q, hq⟩ := firstHit_any_row hpos_m hle_m
  obtain ⟨p, hp⟩ := firstHit_any_row ha haN
  have hq_dvd : q ∣ 2 ^ k :=
    (hit_iff_dvd hpos_m hle_m hq (Nat.two_pow_pos k) (pow_le_pow_right₀ (by decide) hk)).mp hdead
  have hq_le : q ≤ 2 ^ k := Nat.le_of_dvd (Nat.two_pow_pos k) hq_dvd
  have hp_le_mul := period_le_two_pow_mul_proj h ha haN hp hq
  obtain ⟨t, _, rfl⟩ := firstHit_eq_two_pow ha haN hp
  have hp_le : 2 ^ t ≤ 2 ^ (k + (n - m)) := by
    calc 2 ^ t ≤ 2 ^ (n - m) * q := hp_le_mul
      _ ≤ 2 ^ (n - m) * 2 ^ k := Nat.mul_le_mul_left _ hq_le
      _ = 2 ^ (k + (n - m)) := by rw [pow_add, Nat.mul_comm]
  have ht_le : t ≤ k + (n - m) := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp hp_le
  have hdvd : 2 ^ t ∣ 2 ^ (k + (n - m)) := pow_dvd_pow 2 ht_le
  exact (hit_iff_dvd ha haN hp (Nat.two_pow_pos _)
    (pow_le_pow_right₀ (by decide) (by omega))).mpr hdvd

/-- **Divisibility Propagation**: any divisor `d ∣ 2^m` forced on all rows live at `2^k` in `A_m`
    is automatically forced on all rows live at `2^(k + r)` in `A_{m + r}` for every `r : ℕ`. -/
theorem divisibility_propagates_up {m k d : ℕ} (hk : k ≤ m) (hd : d ∣ 2 ^ m)
    (hbase : ∀ a, 0 < a → a ≤ 2 ^ m → value (2 ^ m) a (2 ^ k) < 2 ^ m → d ∣ a) :
    ∀ r a, 0 < a → a ≤ 2 ^ (m + r) → value (2 ^ (m + r)) a (2 ^ (k + r)) < 2 ^ (m + r) → d ∣ a := by
  intro r a ha haN hlive
  set a' := PositiveResidue (2 ^ m) a
  have ha'_pos : 0 < a' := positiveResidue_pos (2 ^ m) a
  have ha'_le : a' ≤ 2 ^ m := positiveResidue_le (Nat.two_pow_pos m) a
  have hlive_m : value (2 ^ m) a' (2 ^ k) < 2 ^ m := by
    obtain ⟨_, hle, _⟩ := value_range ha'_pos ha'_le (Nat.two_pow_pos k) (pow_le_pow_right₀ (by decide) hk)
    refine lt_of_le_of_ne hle fun heq => ?_
    have htop := value_eq_top_of_proj_eq_top (Nat.le_add_right m r) hk ha haN heq
    rw [Nat.add_sub_cancel_left] at htop
    omega
  have hd_a' : d ∣ a' := hbase a' ha'_pos ha'_le hlive_m
  -- Since `a' = (a - 1) % 2^m + 1`, we have `a = ((a - 1) / 2^m) * 2^m + a'`.
  have ha_decomp : a = (a - 1) / 2 ^ m * 2 ^ m + a' := by
    have hdiv := Nat.div_add_mod (a - 1) (2 ^ m)
    have hcomm : 2 ^ m * ((a - 1) / 2 ^ m) = (a - 1) / 2 ^ m * 2 ^ m := Nat.mul_comm _ _
    have : a' = (a - 1) % 2 ^ m + 1 := rfl
    omega
  rw [ha_decomp]
  exact dvd_add (dvd_mul_of_dvd_right hd _) hd_a'

/-- **Automatic `NoLowLiveEven (m + 1)` from `AllLiveMult m`**:
    If every row in `A_m` live at `2^(m - 3)` is a multiple of `2^(m - 3)` (e.g. `m = 7`),
    then in `A_{m + 1}` every row strictly below `2^((m + 1) - 4)` dies at `2^((m + 1) - 3)`. -/
theorem noLowLiveEven_of_allLiveMult {m : ℕ} (hm : 3 ≤ m)
    (hall : ∀ a, 0 < a → a ≤ 2 ^ m → value (2 ^ m) a (2 ^ (m - 3)) < 2 ^ m → 2 ^ (m - 3) ∣ a) :
    ∀ a, 0 < a → a < 2 ^ ((m + 1) - 4) →
      value (2 ^ (m + 1)) a (2 ^ ((m + 1) - 3)) = 2 ^ (m + 1) := by
  intro a ha ha_lt
  have hsub1 : (m + 1) - 4 = m - 3 := by omega
  have hsub2 : (m + 1) - 3 = (m - 3) + 1 := by omega
  rw [hsub1] at ha_lt
  rw [hsub2]
  have haN : a ≤ 2 ^ (m + 1) := by
    have h1 : 2 ^ (m - 3) ≤ 2 ^ (m + 1) := pow_le_pow_right₀ (by decide) (by omega)
    omega
  obtain ⟨_, hle, _⟩ := value_range ha haN (Nat.two_pow_pos ((m - 3) + 1))
    (pow_le_pow_right₀ (by decide) (show (m - 3) + 1 ≤ m + 1 by omega))
  by_contra hne
  have hlive : value (2 ^ (m + 1)) a (2 ^ ((m - 3) + 1)) < 2 ^ (m + 1) := lt_of_le_of_ne hle hne
  have hdvd : 2 ^ (m - 3) ∣ a :=
    divisibility_propagates_up (by omega) (pow_dvd_pow 2 (by omega)) hall 1 a ha haN hlive
  have hge := Nat.le_of_dvd ha hdvd
  omega

end ProjectionPeriod

/-! ## Section 2. Exact Scaling Embedding Equivalence, Period Scaling & Upper-Half Lift -/

section ScalingEmbedding

/-- Left-iterated application in a magma `f`: `iterApp f a 1 = a`,
    `iterApp f a (k + 1) = f (iterApp f a k) a`. -/
def iterApp (f : ℕ → ℕ → ℕ) (a : ℕ) : ℕ → ℕ
  | 0 => a
  | 1 => a
  | k + 2 => f (iterApp f a (k + 1)) a

theorem iterApp_range {N a : ℕ} (ha : 0 < a) (haN : a ≤ N) (k : ℕ) :
    0 < iterApp (value N) a k ∧ iterApp (value N) a k ≤ N := by
  induction k with
  | zero => exact ⟨ha, haN⟩
  | succ k ih =>
    cases k with
    | zero => exact ⟨ha, haN⟩
    | succ k =>
      have hr := value_range ih.1 ih.2 ha haN
      exact ⟨hr.1, hr.2.1⟩

/-- Full `2^m × 2^m` Laver-table scaling embedding `2^r * A_m ↪ A_{m + r}`. -/
def ScalingEmbed (m r : ℕ) : Prop :=
  ∀ a b, 0 < a → a ≤ 2 ^ m → 0 < b → b ≤ 2 ^ m →
    value (2 ^ (m + r)) (a * 2 ^ r) (b * 2 ^ r) = 2 ^ r * value (2 ^ m) a b

/-- Single-column block-shift law for `2^r` in `A_{m + r}`. -/
def BlockShift (m r : ℕ) : Prop :=
  ∀ a, 0 < a → a < 2 ^ m →
    value (2 ^ (m + r)) (a * 2 ^ r) (2 ^ r) = (a + 1) * 2 ^ r

/-- Linear left-iteration of `2^r` in `A_{m + r}` through `k = 2^m`. -/
def IterAppLinear (m r : ℕ) : Prop :=
  ∀ k, 0 < k → k ≤ 2 ^ m →
    iterApp (value (2 ^ (m + r))) (2 ^ r) k = k * 2 ^ r

/-- **Exact Scaling Embedding Equivalence**: for all `m, r : ℕ`,
    the full `2^m × 2^m` scaling isomorphism `ScalingEmbed m r` holds iff
    the single-column block-shift law `BlockShift m r` holds. -/
theorem scalingEmbed_iff_blockShift {m r : ℕ} :
    ScalingEmbed m r ↔ BlockShift m r := by
  constructor
  · intro hE a ha ha_lt
    have h1 := hE a 1 ha ha_lt.le Nat.one_pos (Nat.one_le_two_pow)
    rw [Nat.one_mul, (value_source (2 ^ m)).first ha ha_lt] at h1
    rw [h1, Nat.mul_comm]
  · intro hB
    have hpow : 2 ^ (m + r) = 2 ^ m * 2 ^ r := by rw [pow_add]
    have hr_pos : 0 < 2 ^ r := Nat.two_pow_pos r
    -- Strong downward induction on `d = 2^m - a`.
    suffices ∀ d a, 0 < a → a ≤ 2 ^ m → 2 ^ m - a = d →
        ∀ b, 0 < b → b ≤ 2 ^ m →
          value (2 ^ (m + r)) (a * 2 ^ r) (b * 2 ^ r) = 2 ^ r * value (2 ^ m) a b by
      intro a b ha ha_le hb hb_le
      exact this (2 ^ m - a) a ha ha_le rfl b hb hb_le
    intro d
    induction d using Nat.strong_induction_on with
    | _ d ih_d =>
      intro a ha ha_le hd b hb hb_le
      by_cases hatop : a = 2 ^ m
      · subst hatop
        rw [← hpow, (value_source (2 ^ (m + r))).top (Nat.mul_pos hb hr_pos)
          (by rw [hpow]; exact Nat.mul_le_mul_right _ hb_le),
          (value_source (2 ^ m)).top hb hb_le, Nat.mul_comm]
      · have ha_lt : a < 2 ^ m := lt_of_le_of_ne ha_le hatop
        induction b with
        | zero => omega
        | succ b ih_b =>
          cases b with
          | zero =>
            rw [Nat.one_mul, hB a ha ha_lt, (value_source (2 ^ m)).first ha ha_lt, Nat.mul_comm]
          | succ b =>
            have hb1 : 0 < b + 1 := Nat.succ_pos b
            have hb1_lt : b + 1 < 2 ^ m := by omega
            have hshift_b : (b + 2) * 2 ^ r =
                value (2 ^ (m + r)) ((b + 1) * 2 ^ r) (2 ^ r) :=
              (hB (b + 1) hb1 hb1_lt).symm
            have ha_pos' : 0 < a * 2 ^ r := Nat.mul_pos ha hr_pos
            have ha_le' : a * 2 ^ r ≤ 2 ^ (m + r) := by
              rw [hpow]; exact Nat.mul_le_mul_right _ ha_le
            have hb1_pos' : 0 < (b + 1) * 2 ^ r := Nat.mul_pos hb1 hr_pos
            have hb1_le' : (b + 1) * 2 ^ r ≤ 2 ^ (m + r) := by
              rw [hpow]; exact Nat.mul_le_mul_right _ hb1_lt.le
            have hr_le' : 2 ^ r ≤ 2 ^ (m + r) := by
              rw [hpow]; exact Nat.le_mul_of_pos_left _ (Nat.two_pow_pos m)
            rw [hshift_b,
              dyadic_left_distrib (m + r) ha_pos' ha_le' hb1_pos' hb1_le' hr_pos hr_le',
              ih_b hb1 hb1_lt.le, hB a ha ha_lt]
            set c := value (2 ^ m) a (b + 1)
            have hc_range := value_range ha ha_le hb1 hb1_lt.le
            have hc_gt : a < c := hc_range.2.2 ha_lt
            have hd_lt : 2 ^ m - c < d := by omega
            rw [Nat.mul_comm (2 ^ r) c]
            rw [ih_d (2 ^ m - c) hd_lt c hc_range.1 hc_range.2.1 rfl (a + 1)
              (Nat.succ_pos a) (by omega)]
            rw [(value_source (2 ^ m)).next ha ha_lt hb1 hb1_lt]

/-- `BlockShift m r` is equivalent to linear left-iteration `IterAppLinear m r`. -/
theorem blockShift_iff_iterAppLinear {m r : ℕ} :
    BlockShift m r ↔ IterAppLinear m r := by
  constructor
  · intro hB k hk hk_le
    induction k with
    | zero => omega
    | succ k ih =>
      cases k with
      | zero => simp [iterApp]
      | succ k =>
        change value (2 ^ (m + r)) (iterApp (value (2 ^ (m + r))) (2 ^ r) (k + 1)) (2 ^ r) =
          (k + 2) * 2 ^ r
        rw [ih (Nat.succ_pos k) (by omega)]
        exact hB (k + 1) (Nat.succ_pos k) (by omega)
  · intro hI a ha ha_lt
    have h1 := hI a ha ha_lt.le
    have h2 := hI (a + 1) (Nat.succ_pos a) (by omega)
    cases a with
    | zero => omega
    | succ a' =>
      change value (2 ^ (m + r)) (iterApp (value (2 ^ (m + r))) (2 ^ r) (a' + 1)) (2 ^ r) =
        (a' + 1 + 1) * 2 ^ r at h2
      rwa [h1] at h2

/-- The top block `2^(m+r) - 2^r` always increases linearly by 1 on `[1, 2^r]`. -/
theorem value_top_sub_two_pow {m r b : ℕ} (hm : 1 ≤ m) (hb : 0 < b) (hb_le : b ≤ 2 ^ r) :
    value (2 ^ (m + r)) (2 ^ (m + r) - 2 ^ r) b = 2 ^ (m + r) - 2 ^ r + b := by
  have hpow : 2 ^ (m + r) = 2 ^ m * 2 ^ r := by rw [pow_add]
  have hm2 : 2 ≤ 2 ^ m := by
    calc 2 = 2 ^ 1 := by decide
      _ ≤ 2 ^ m := pow_le_pow_right₀ (by decide) hm
  have hr_pos : 0 < 2 ^ r := Nat.two_pow_pos r
  have ha_pos : 0 < 2 ^ (m + r) - 2 ^ r := by
    have : 2 * 2 ^ r ≤ 2 ^ (m + r) := by rw [hpow]; exact Nat.mul_le_mul_right _ hm2
    omega
  have ha_lt : 2 ^ (m + r) - 2 ^ r < 2 ^ (m + r) := by omega
  induction b with
  | zero => omega
  | succ b ih =>
    cases b with
    | zero => exact (value_source (2 ^ (m + r))).first ha_pos ha_lt
    | succ b =>
      rw [(value_source (2 ^ (m + r))).next ha_pos ha_lt (Nat.succ_pos b) (by omega),
        ih (Nat.succ_pos b) (by omega)]
      set c := 2 ^ (m + r) - 2 ^ r + (b + 1)
      have hc_pos : 0 < c := by omega
      have hc_lt : c < 2 ^ (m + r) := by omega
      obtain ⟨q, hq⟩ := firstHit_any_row hc_pos hc_lt.le
      obtain ⟨t, _, rfl⟩ := firstHit_eq_two_pow hc_pos hc_lt.le hq
      have hq_le : 2 ^ t ≤ 2 ^ (m + r) - c := firstHit_le_sub hc_pos hc_lt hq
      have ht_lt : t < r := by
        by_contra! hge
        have h1 : 2 ^ r ≤ 2 ^ t := pow_le_pow_right₀ (by decide) hge
        omega
      have hdvd_r : 2 ^ t ∣ 2 ^ r := pow_dvd_pow 2 ht_lt.le
      have hdvd_a : 2 ^ t ∣ 2 ^ (m + r) - 2 ^ r := by
        have : 2 ^ (m + r) - 2 ^ r = (2 ^ m - 1) * 2 ^ r := by
          rw [Nat.sub_mul, Nat.one_mul, ← hpow]
        rw [this]
        exact dvd_mul_of_dvd_right hdvd_r _
      obtain ⟨k, hk⟩ := hdvd_a
      have hk' : k * 2 ^ t = 2 ^ (m + r) - 2 ^ r := by rw [hk]; ring
      have hstep := value_add_mul_period hc_pos hc_lt hq Nat.one_pos (by omega : 1 + k * 2 ^ t ≤ 2 ^ (m + r))
      have heq : 2 ^ (m + r) - 2 ^ r + 1 = 1 + k * 2 ^ t := by omega
      rw [heq, hstep, (value_source (2 ^ (m + r))).first hc_pos hc_lt]
      omega

/-- **Exact Period Scaling**: whenever `ScalingEmbed m r` holds, for every non-top row
    `1 ≤ a < 2^m`, its period scales verbatim by `2^r`:
    `FirstHit (2^m) a p ↔ FirstHit (2^(m + r)) (a * 2^r) (p * 2^r)`. -/
theorem scalingEmbed_firstHit_iff {m r a p : ℕ} (hm : 1 ≤ m)
    (hE : ScalingEmbed m r) (ha : 0 < a) (ha_lt : a < 2 ^ m) :
    FirstHit (2 ^ m) a p ↔ FirstHit (2 ^ (m + r)) (a * 2 ^ r) (p * 2 ^ r) := by
  have hpow : 2 ^ (m + r) = 2 ^ m * 2 ^ r := by rw [pow_add]
  have hr_pos : 0 < 2 ^ r := Nat.two_pow_pos r
  have ha_pos' : 0 < a * 2 ^ r := Nat.mul_pos ha hr_pos
  have ha_lt' : a * 2 ^ r < 2 ^ (m + r) := by
    rw [hpow]; exact Nat.mul_lt_mul_of_pos_right ha_lt hr_pos
  constructor
  · intro hp
    refine ⟨Nat.mul_pos hp.1 hr_pos, by rw [hpow]; exact Nat.mul_le_mul_right _ hp.2.1, ?_, ?_⟩
    · rw [hE a p ha ha_lt.le hp.1 hp.2.1, hp.2.2.1, hpow, Nat.mul_comm]
    · intro c hc hc_lt
      have hp_le' : p * 2 ^ r ≤ 2 ^ (m + r) := by rw [hpow]; exact Nat.mul_le_mul_right _ hp.2.1
      have hc_le' : c ≤ 2 ^ (m + r) := le_trans hc_lt.le hp_le'
      obtain ⟨_, hle_top, _⟩ := value_range ha_pos' ha_lt'.le hc hc_le'
      refine lt_of_le_of_ne hle_top fun heq => ?_
      -- Case `a = 2^m - 1`: `p = 1`, `a * 2^r = 2^(m+r) - 2^r`, linear on `[1, 2^r]`.
      by_cases htop1 : a + 1 = 2 ^ m
      · have hp1 : p = 1 := by
          have h1 : value (2 ^ m) a 1 = 2 ^ m := by
            rw [(value_source (2 ^ m)).first ha ha_lt, htop1]
          have hdvd := (hit_iff_dvd ha ha_lt.le hp Nat.one_pos Nat.one_le_two_pow).mp h1
          have hle := Nat.le_of_dvd Nat.one_pos hdvd
          have := hp.1; omega
        rw [hp1, Nat.one_mul] at hc_lt
        have ha_eq : a * 2 ^ r = 2 ^ (m + r) - 2 ^ r := by
          rw [hpow]
          have : a = 2 ^ m - 1 := by omega
          rw [this, Nat.sub_mul, Nat.one_mul]
        rw [ha_eq, value_top_sub_two_pow hm hc hc_lt.le] at heq
        omega
      · -- Case `a + 1 < 2^m`: the period `q = 2^t` of `a * 2^r` satisfies `r ≤ t`.
        obtain ⟨q, hq⟩ := firstHit_any_row ha_pos' ha_lt'.le
        have hq_dvd_c : q ∣ c := (hit_iff_dvd ha_pos' ha_lt'.le hq hc hc_le').mp heq
        have hq_lt : q < p * 2 ^ r := lt_of_le_of_lt (Nat.le_of_dvd hc hq_dvd_c) hc_lt
        obtain ⟨t, ht, rfl⟩ := firstHit_eq_two_pow ha_pos' ha_lt'.le hq
        have hr_le_t : r ≤ t := by
          by_contra! hlt
          have hdvd_r : 2 ^ t ∣ 2 ^ r := pow_dvd_pow 2 hlt.le
          have hhit_r := (hit_iff_dvd ha_pos' ha_lt'.le hq hr_pos
            (by rw [hpow]; exact Nat.le_mul_of_pos_left _ (Nat.two_pow_pos m))).mpr hdvd_r
          have hB := scalingEmbed_iff_blockShift.mp hE a ha ha_lt
          rw [hB, hpow] at hhit_r
          have : a + 1 = 2 ^ m := Nat.eq_of_mul_eq_mul_right hr_pos hhit_r
          exact htop1 this
        set d := 2 ^ (t - r)
        have hq_eq : 2 ^ t = d * 2 ^ r := by
          rw [← pow_add, Nat.sub_add_cancel hr_le_t]
        have hd_pos : 0 < d := Nat.two_pow_pos _
        have hd_lt : d < p := by
          rw [hq_eq] at hq_lt
          exact Nat.lt_of_mul_lt_mul_right hq_lt
        have hd_le : d ≤ 2 ^ m := le_trans hd_lt.le hp.2.1
        have hval := hE a d ha ha_lt.le hd_pos hd_le
        rw [← hq_eq, hq.2.2.1, hpow, Nat.mul_comm (2 ^ m) (2 ^ r)] at hval
        have hhit_d : value (2 ^ m) a d = 2 ^ m := Nat.eq_of_mul_eq_mul_left hr_pos hval.symm
        exact (hp.2.2.2 d hd_pos hd_lt).ne hhit_d
  · intro hp'
    have hp_pos : 0 < p := by
      by_contra! h0
      have : p = 0 := by omega
      rw [this, Nat.zero_mul] at hp'
      exact Nat.lt_irrefl 0 hp'.1
    have hp_le : p ≤ 2 ^ m := by
      have h1 := hp'.2.1
      rw [hpow] at h1
      exact Nat.le_of_mul_le_mul_right h1 hr_pos
    refine ⟨hp_pos, hp_le, ?_, ?_⟩
    · have hval := hE a p ha ha_lt.le hp_pos hp_le
      rw [hp'.2.2.1, hpow, Nat.mul_comm (2 ^ m) (2 ^ r)] at hval
      exact Nat.eq_of_mul_eq_mul_left hr_pos hval.symm
    · intro c hc hc_lt
      have hval := hE a c ha ha_lt.le hc (le_trans hc_lt.le hp_le)
      have hlt' := hp'.2.2.2 (c * 2 ^ r) (Nat.mul_pos hc hr_pos)
        (Nat.mul_lt_mul_of_pos_right hc_lt hr_pos)
      rw [hval, hpow, Nat.mul_comm (2 ^ m) (2 ^ r)] at hlt'
      exact Nat.lt_of_mul_lt_mul_left hlt'

/-- Upper-half block-shift follows from `ScalingEmbed m r`. -/
theorem blockShift_upper_half_of_scalingEmbed {m r : ℕ} (hm : 1 ≤ m)
    (hE : ScalingEmbed m r) :
    ∀ a, 2 ^ m ≤ a → a < 2 ^ (m + 1) →
      value (2 ^ (m + 1 + r)) (a * 2 ^ r) (2 ^ r) = (a + 1) * 2 ^ r := by
  intro a ha_ge ha_lt
  have hpow_mr : 2 ^ (m + r) = 2 ^ m * 2 ^ r := by rw [pow_add]
  have hpow_succ : 2 ^ (m + 1 + r) = 2 * 2 ^ (m + r) := by
    rw [show m + 1 + r = (m + r) + 1 by omega, pow_succ, Nat.mul_comm]
  have hr_pos : 0 < 2 ^ r := Nat.two_pow_pos r
  by_cases heq : a = 2 ^ m
  · subst heq
    rw [← hpow_mr]
    have h1 := value_half_row (n := m + 1 + r) (b := 2 ^ r) (by omega) hr_pos
      (by rw [show m + 1 + r - 1 = m + r by omega, hpow_mr]; exact Nat.le_mul_of_pos_left _ (Nat.two_pow_pos m))
    rw [show m + 1 + r - 1 = m + r by omega] at h1
    rw [h1, hpow_mr]; ring
  · have ha_gt : 2 ^ m < a := lt_of_le_of_ne ha_ge (Ne.symm heq)
    set a' := a - 2 ^ m
    have ha'_pos : 0 < a' := by omega
    have ha'_lt : a' < 2 ^ m := by
      have : 2 ^ (m + 1) = 2 * 2 ^ m := by rw [pow_succ, Nat.mul_comm]
      omega
    have ha_decomp : a * 2 ^ r = 2 ^ (m + r) + a' * 2 ^ r := by
      rw [hpow_mr]
      conv_lhs => rw [show a = 2 ^ m + a' by omega]
      rw [Nat.add_mul]
    have ha_pos' : 0 < a * 2 ^ r := Nat.mul_pos (by omega) hr_pos
    have ha_lt' : a * 2 ^ r < 2 ^ (m + 1 + r) := by
      rw [hpow_succ, hpow_mr]
      have : 2 * (2 ^ m * 2 ^ r) = 2 ^ (m + 1) * 2 ^ r := by rw [pow_succ]; ring
      rw [this]; exact Nat.mul_lt_mul_of_pos_right ha_lt hr_pos
    have hr_le' : 2 ^ r ≤ 2 ^ (m + 1 + r) := by
      rw [hpow_succ, hpow_mr]; have := Nat.two_pow_pos m; nlinarith
    -- Project `value (2^(m+1+r)) (a * 2^r) (2^r)` mod `2^(m+r)`.
    have hproj := value_proj_le (m := m + r) (n := m + 1 + r) (by omega)
      ha_pos' ha_lt'.le hr_pos hr_le'
    have hres_a : PositiveResidue (2 ^ (m + r)) (a * 2 ^ r) = a' * 2 ^ r := by
      unfold PositiveResidue
      have h1 : a * 2 ^ r - 1 = 2 ^ (m + r) + (a' * 2 ^ r - 1) := by
        have : 0 < a' * 2 ^ r := Nat.mul_pos ha'_pos hr_pos
        omega
      have h2 : a' * 2 ^ r - 1 < 2 ^ (m + r) := by
        rw [hpow_mr]
        have : a' * 2 ^ r < 2 ^ m * 2 ^ r := Nat.mul_lt_mul_of_pos_right ha'_lt hr_pos
        omega
      rw [h1, Nat.add_mod_left, Nat.mod_eq_of_lt h2]
      have : 0 < a' * 2 ^ r := Nat.mul_pos ha'_pos hr_pos
      omega
    have hres_r : PositiveResidue (2 ^ (m + r)) (2 ^ r) = 2 ^ r :=
      positiveResidue_identity hr_pos (by rw [hpow_mr]; exact Nat.le_mul_of_pos_left _ (Nat.two_pow_pos m))
    rw [hres_a, hres_r, scalingEmbed_iff_blockShift.mp hE a' ha'_pos ha'_lt] at hproj
    -- Now `v := value (2^(m+1+r)) (a * 2^r) (2^r)` lies in `(2^(m+r), 2 * 2^(m+r)]`
    -- and has `PositiveResidue (2^(m+r)) v = (a' + 1) * 2^r`, uniquely forcing `v = (a + 1) * 2^r`.
    set v := value (2 ^ (m + 1 + r)) (a * 2 ^ r) (2 ^ r)
    have hv_range := value_range ha_pos' ha_lt'.le hr_pos hr_le'
    have ha_gt' : 2 ^ (m + r) < a * 2 ^ r := by
      rw [ha_decomp]
      have : 0 < a' * 2 ^ r := Nat.mul_pos ha'_pos hr_pos
      omega
    have hv_gt : 2 ^ (m + r) < v := lt_trans ha_gt' (hv_range.2.2 ha_lt')
    have hv_le : v ≤ 2 * 2 ^ (m + r) := by rw [← hpow_succ]; exact hv_range.2.1
    have hv_mod : (v - 1) % 2 ^ (m + r) = (a' + 1) * 2 ^ r - 1 := by
      unfold PositiveResidue at hproj
      omega
    have hv_sub : v - 1 = 2 ^ (m + r) + (v - 1 - 2 ^ (m + r)) := by omega
    have hv_lt2 : v - 1 - 2 ^ (m + r) < 2 ^ (m + r) := by omega
    have hrem : (v - 1) % 2 ^ (m + r) = v - 1 - 2 ^ (m + r) := by
      conv_lhs => rw [hv_sub]
      rw [Nat.add_mod_left, Nat.mod_eq_of_lt hv_lt2]
    have hv_eq : v = 2 ^ (m + r) + (a' + 1) * 2 ^ r := by
      have : 0 < (a' + 1) * 2 ^ r := Nat.mul_pos (Nat.succ_pos _) hr_pos
      omega
    rw [hv_eq, hpow_mr]
    have : a + 1 = 2 ^ m + (a' + 1) := by omega
    rw [this]; ring

/-- **Lower-Half Reduction**: given `ScalingEmbed m r`, `ScalingEmbed (m + 1) r` is equivalent
    to `BlockShift` on the lower half `1 ≤ a < 2^m` alone. -/
theorem scalingEmbed_succ_iff_lower_half {m r : ℕ} (hm : 1 ≤ m)
    (hE : ScalingEmbed m r) :
    ScalingEmbed (m + 1) r ↔
      ∀ a, 0 < a → a < 2 ^ m →
        value (2 ^ (m + 1 + r)) (a * 2 ^ r) (2 ^ r) = (a + 1) * 2 ^ r := by
  rw [scalingEmbed_iff_blockShift]
  constructor
  · intro hB a ha ha_lt
    have hlt2 : a < 2 ^ (m + 1) := by
      have : 2 ^ m < 2 ^ (m + 1) := Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self m)
      omega
    exact hB a ha hlt2
  · intro hlow a ha ha_lt
    by_cases hlt : a < 2 ^ m
    · exact hlow a ha hlt
    · exact blockShift_upper_half_of_scalingEmbed hm hE a (by omega) ha_lt

end ScalingEmbedding

section UnconditionalFamiliesAndMovers

/-- **Unconditional Top-Block Shift Law**: for all `0 < m < n`,
    `value (2^(n + 1)) (2^n - 2^m) (2^m) = 2^n`. -/
theorem value_top_block_shift {m n : ℕ} (hmn : m < n) :
    value (2 ^ (n + 1)) (2 ^ n - 2 ^ m) (2 ^ m) = 2 ^ n := by
  have hm_pos : 0 < 2 ^ m := Nat.two_pow_pos m
  have hm_lt_n : 2 ^ m < 2 ^ n := Nat.pow_lt_pow_right (by decide) hmn
  have ha_pos : 0 < 2 ^ n - 2 ^ m := by omega
  have ha_lt : 2 ^ n - 2 ^ m < 2 ^ (n + 1) := by
    have : 2 ^ n < 2 ^ (n + 1) := Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self n)
    omega
  suffices ∀ b, 0 < b → b ≤ 2 ^ m → value (2 ^ (n + 1)) (2 ^ n - 2 ^ m) b = 2 ^ n - 2 ^ m + b by
    rw [this (2 ^ m) hm_pos le_rfl]; omega
  intro b hb hb_le
  induction b with
  | zero => omega
  | succ b ih =>
    cases b with
    | zero => exact (value_source (2 ^ (n + 1))).first ha_pos ha_lt
    | succ b =>
      rw [(value_source (2 ^ (n + 1))).next ha_pos ha_lt (Nat.succ_pos b) (by omega),
        ih (Nat.succ_pos b) (by omega)]
      set c := 2 ^ n - 2 ^ m + (b + 1)
      have hc_pos : 0 < c := by omega
      have hc_lt_n : c < 2 ^ n := by omega
      have hc_lt : c < 2 ^ (n + 1) := by
        have : 2 ^ n < 2 ^ (n + 1) := Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self n)
        omega
      obtain ⟨q1, hq1⟩ := firstHit_any_row (N := 2 ^ n) hc_pos hc_lt_n.le
      obtain ⟨t1, _, rfl⟩ := firstHit_eq_two_pow hc_pos hc_lt_n.le hq1
      have hq1_le : 2 ^ t1 ≤ 2 ^ n - c := firstHit_le_sub hc_pos hc_lt_n hq1
      have ht1_lt : t1 < m := by
        by_contra! hge
        have h1 : 2 ^ m ≤ 2 ^ t1 := pow_le_pow_right₀ (by decide) hge
        omega
      obtain ⟨q, hq⟩ := firstHit_any_row (N := 2 ^ (n + 1)) hc_pos hc_lt.le
      have hproj_c : PositiveResidue (2 ^ n) c = c := positiveResidue_identity hc_pos hc_lt_n.le
      have hnext := period_le_two_pow_mul_proj (m := n) (n := n + 1) (Nat.le_succ n)
        hc_pos hc_lt.le hq (by rwa [hproj_c])
      rw [show n + 1 - n = 1 by omega, pow_one] at hnext
      obtain ⟨t, _, rfl⟩ := firstHit_eq_two_pow hc_pos hc_lt.le hq
      have ht_le : t ≤ m := by
        have h1 : 2 ^ t ≤ 2 ^ (t1 + 1) := by rw [pow_succ, Nat.mul_comm]; exact hnext
        have h2 : t ≤ t1 + 1 := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp h1
        omega
      have hdvd_m : 2 ^ t ∣ 2 ^ m := pow_dvd_pow 2 ht_le
      have hdvd_n : 2 ^ t ∣ 2 ^ n := pow_dvd_pow 2 (by omega)
      have hdvd_a : 2 ^ t ∣ 2 ^ n - 2 ^ m := Nat.dvd_sub hdvd_n hdvd_m
      obtain ⟨k, hk⟩ := hdvd_a
      have hk' : k * 2 ^ t = 2 ^ n - 2 ^ m := by rw [hk]; ring
      have hstep := value_add_mul_period hc_pos hc_lt hq Nat.one_pos (by omega : 1 + k * 2 ^ t ≤ 2 ^ (n + 1))
      have heq : 2 ^ n - 2 ^ m + 1 = 1 + k * 2 ^ t := by omega
      rw [heq, hstep, (value_source (2 ^ (n + 1))).first hc_pos hc_lt]
      omega

/-- **Unconditional `A_1` Scaling Embedding**: `2^r * A_1 ↪ A_{1 + r}` for every `r : ℕ`. -/
theorem scalingEmbed_one (r : ℕ) : ScalingEmbed 1 r := by
  rw [scalingEmbed_iff_blockShift]
  intro a ha ha_lt
  have ha1 : a = 1 := by omega
  subst ha1
  rw [Nat.one_mul]
  have h := value_half_row (n := 1 + r) (b := 2 ^ r) (by omega) (Nat.two_pow_pos r)
    (by simp)
  simp only [Nat.add_sub_cancel_left] at h
  rw [h]; ring

/-- **Unconditional `A_2` Scaling Embedding**: `2^r * A_2 ↪ A_{2 + r}` for every `r : ℕ`. -/
theorem scalingEmbed_two (r : ℕ) : ScalingEmbed 2 r := by
  rw [scalingEmbed_succ_iff_lower_half le_rfl (scalingEmbed_one r)]
  intro a ha ha_lt
  have ha1 : a = 1 := by omega
  subst ha1
  rw [Nat.one_mul]
  have h := value_quarter_row (n := 2 + r) (b := 2 ^ r) (by omega) (Nat.two_pow_pos r)
    (by simp)
  simp only [Nat.add_sub_cancel_left] at h
  rw [h]; ring

/-- **Single-Entry Characterization of `A_3` Scaling Embedding**:
    For every `r : ℕ`, the full `8 × 8` scaling isomorphism `2^r * A_3 ↪ A_{3 + r}` holds
    iff the single diagonal entry `value (2^(3 + r)) (2^r) (2^r) = 2 * 2^r` holds. -/
theorem scalingEmbed_three_iff_self (r : ℕ) :
    ScalingEmbed 3 r ↔ value (2 ^ (3 + r)) (2 ^ r) (2 ^ r) = 2 * 2 ^ r := by
  rw [scalingEmbed_succ_iff_lower_half (by decide : 1 ≤ 2) (scalingEmbed_two r)]
  constructor
  · intro hlow
    have h1 := hlow 1 Nat.one_pos (by decide)
    simpa [Nat.one_mul] using h1
  · intro hself a ha ha_lt
    have hcases : a = 1 ∨ a = 2 ∨ a = 3 := by omega
    rcases hcases with rfl | rfl | rfl
    · simpa [Nat.one_mul] using hself
    · -- `a = 2`: quarter row of `A_{3 + r}`.
      have hq := value_quarter_row (n := 3 + r) (b := 2 ^ r) (by omega) (Nat.two_pow_pos r)
        (by
          rw [show 3 + r - 2 = r + 1 by omega, pow_succ]
          omega)
      rw [show 3 + r - 2 = r + 1 by omega, pow_succ, Nat.mul_comm] at hq
      rw [hq]; ring
    · -- `a = 3`: top-block shift at `(m, n) = (r, r + 2)`.
      have ht := value_top_block_shift (m := r) (n := r + 2) (by omega)
      rw [show r + 2 + 1 = 3 + r by omega] at ht
      have heq1 : 3 * 2 ^ r = 2 ^ (r + 2) - 2 ^ r := by
        rw [pow_add]; ring_nf; omega
      have heq2 : (3 + 1) * 2 ^ r = 2 ^ (r + 2) := by
        rw [pow_add]; ring
      rw [heq1, ht, ← heq2]

/-- Left-iterated numerals of `g := num z a` agree with `num z (iterApp (value (2^(n+1))) a k)`
    up to `γ_z(n)`. -/
theorem num_iterApp_agree {o : Ordinal.{u}} {ho : Order.IsSuccPrelimit o} (z : Self ho)
    {n a : ℕ} (ha : 0 < a) (haN : a ≤ 2 ^ (n + 1)) :
    ∀ k, 0 < k →
      Agree (universeAlgebra ho) (gamma (universeAlgebra ho) z n)
        (num (universeAlgebra ho) (num (universeAlgebra ho) z a) k)
        (num (universeAlgebra ho) z (iterApp (value (2 ^ (n + 1))) a k)) := by
  intro k
  induction k with
  | zero => intro h; omega
  | succ k ih =>
    intro _
    cases k with
    | zero => exact Agree.refl _ _
    | succ k =>
      rw [RealizeAbstractTables.succ (universeAlgebra ho) _ (Nat.succ_pos k)]
      have hih := (ih (Nat.succ_pos k)).right (num (universeAlgebra ho) z a)
      have hr := iterApp_range (N := 2 ^ (n + 1)) ha haN (k + 1)
      have hmul := table_mul (universeAlgebra ho) z (2 ^ (n + 1))
        (strict (universeAlgebra ho) z (Nat.lt_succ_self n))
        (iterApp (value (2 ^ (n + 1))) a (k + 1)) a hr.1 hr.2 ha haN
      exact hih.trans hmul

/-- **Strong-Mover Numeral Alignment from `ScalingEmbed`**:
    For any limit rank `o`, any strong mover `z : Self ho`, and any `m, r, n : ℕ` with
    `m + r = n + 1`, `ScalingEmbed m r` implies that the first `2^m` numerals of
    `g := num z (2^r)` agree with `num z (k * 2^r)` up to `γ_z(n)`. -/
theorem num_mul_agree_of_scalingEmbed {o : Ordinal.{u}} {ho : Order.IsSuccPrelimit o} (z : Self ho)
    {m r n : ℕ} (hn : m + r = n + 1) (hE : ScalingEmbed m r) :
    ∀ k, 0 < k → k ≤ 2 ^ m →
      Agree (universeAlgebra ho) (gamma (universeAlgebra ho) z n)
        (num (universeAlgebra ho) (num (universeAlgebra ho) z (2 ^ r)) k)
        (num (universeAlgebra ho) z (k * 2 ^ r)) := by
  intro k hk hk_le
  have hr_pos : 0 < 2 ^ r := Nat.two_pow_pos r
  have hr_le : 2 ^ r ≤ 2 ^ (n + 1) := by
    rw [← hn]; exact pow_le_pow_right₀ (by decide) (Nat.le_add_left r m)
  have hI := (blockShift_iff_iterAppLinear.mp (scalingEmbed_iff_blockShift.mp hE)) k hk hk_le
  rw [hn] at hI
  have hag := num_iterApp_agree z hr_pos hr_le k hk
  rwa [hI] at hag

/-- **Equivalence with `ShiftMatches4`**: for any `n ≥ 4`, given `ScalingEmbed 4 (n - 4)` in `A_n`,
    the stage-`n` `ShiftMatches4` hypothesis (`∀ k ∈ [1, 16], iterApp (value (2^(n+1))) (2^(n-4)) k = k * 2^(n-4)`)
    is equivalent to the full `32 × 32` scaling embedding `ScalingEmbed 5 (n - 4)` in `A_{n + 1}`. -/
theorem shiftMatches4_iff_scalingEmbed_five {n : ℕ} (hn : 4 ≤ n)
    (hE4 : ScalingEmbed 4 (n - 4)) :
    (∀ k, 1 ≤ k → k ≤ 16 →
      iterApp (value (2 ^ (n + 1))) (2 ^ (n - 4)) k = k * 2 ^ (n - 4)) ↔
      ScalingEmbed 5 (n - 4) := by
  have hexp : 5 + (n - 4) = n + 1 := by omega
  rw [scalingEmbed_succ_iff_lower_half (m := 4) (r := n - 4) (by decide) hE4]
  simp only [show 4 + 1 + (n - 4) = n + 1 by omega]
  constructor
  · intro hS a ha ha_lt
    have h1 := hS a ha ha_lt.le
    have h2 := hS (a + 1) (by omega) (by omega)
    cases a with
    | zero => omega
    | succ a' =>
      change value (2 ^ (n + 1)) (iterApp (value (2 ^ (n + 1))) (2 ^ (n - 4)) (a' + 1))
        (2 ^ (n - 4)) = (a' + 1 + 1) * 2 ^ (n - 4) at h2
      rwa [h1] at h2
  · intro hlow k hk hk_le
    induction k with
    | zero => omega
    | succ k ih =>
      cases k with
      | zero => simp [iterApp]
      | succ k =>
        change value (2 ^ (n + 1)) (iterApp (value (2 ^ (n + 1))) (2 ^ (n - 4)) (k + 1))
          (2 ^ (n - 4)) = (k + 2) * 2 ^ (n - 4)
        rw [ih (by omega) (by omega)]
        exact hlow (k + 1) (Nat.succ_pos k) (by omega)

end UnconditionalFamiliesAndMovers

/-! ## Section 5. Universal All-`(m, r)` Quarter, Eighth, and Even-Sixteenth Lifting Laws -/

section UniversalScalingEmbedLift

/-- For every even `m ≥ 6` and every `1 ≤ b ≤ 2^(m - 4)`,
    row `2^(m - 4)` of `A_m` is linear: `value (2^m) (2^(m-4)) b = 2^(m-4) + b`. -/
theorem value_sub_four_linear_of_even {m : ℕ} (hm : 6 ≤ m) (heven : Even m) :
    ∀ b, 0 < b → b ≤ 2 ^ (m - 4) →
      value (2 ^ m) (2 ^ (m - 4)) b = 2 ^ (m - 4) + b := by
  set n := m - 1
  have hm_eq : m = n + 1 := by omega
  have hn : 5 ≤ n := by omega
  have hodd : Odd n := by rcases heven with ⟨r, hr⟩; exact ⟨r - 1, by omega⟩
  set a := 2 ^ (n - 3)
  have ha_eq : 2 ^ (m - 4) = a := by simp [a, n, show m - 4 = m - 1 - 3 by omega]
  rw [ha_eq, hm_eq]
  have ha_pos : 0 < a := Nat.two_pow_pos _
  have h2a : 2 ^ (n - 2) = 2 * a := by
    change 2 ^ (n - 2) = 2 * 2 ^ (n - 3)
    rw [show n - 2 = (n - 3) + 1 by omega, pow_succ, Nat.mul_comm]
  have h4a : 2 ^ (n - 1) = 4 * a := by
    change 2 ^ (n - 1) = 4 * 2 ^ (n - 3)
    rw [show n - 1 = (n - 3) + 2 by omega, pow_add]; ring
  have h8a : 2 ^ n = 8 * a := by
    change 2 ^ n = 8 * 2 ^ (n - 3)
    conv_lhs => rw [show n = (n - 3) + 3 by omega, pow_add]
    ring
  have h16a : 2 ^ (n + 1) = 16 * a := by
    change 2 ^ (n + 1) = 16 * 2 ^ (n - 3)
    rw [show n + 1 = (n - 3) + 4 by omega, pow_add]; ring
  have heven_m : Even (n + 1) := by rwa [← hm_eq]
  have hk_even : Even (n - 3) := by rcases hodd with ⟨r, hr⟩; exact ⟨r - 1, by omega⟩
  have hlin_n : ∀ b, 0 < b → b ≤ a → value (2 ^ n) a b = a + b := by
    have hq := (quarter_sub_two_pow_parity (n := n) (k := n - 3) hn le_rfl).1 hk_even
    intro b hb1 hb2
    have h := hq.2.2 b hb1 hb2
    rwa [show 2 ^ (n - 2) - 2 ^ (n - 3) = a by omega] at h
  -- Every `y ∈ (a, 2a)` has `p_{n+1}(y) ∣ a` via `forbidden_band_even`.
  have hhit_m : ∀ y, a < y → y < 2 * a → value (2 ^ (n + 1)) y a = 2 ^ (n + 1) := by
    intro y hy1 hy2
    have hy_pos : 0 < y := by omega
    have hy_lt_n : y < 2 ^ n := by omega
    have hy_lt_m : y < 2 ^ (n + 1) := by omega
    have hstep_n : value (2 ^ n) y (a + 1) = y + 1 := by
      have h1 := hlin_n (y - a) (by omega) (by omega)
      have h2 := hlin_n (y - a + 1) (by omega) (by omega)
      have hnext := (value_source (2 ^ n)).next ha_pos (by omega) (by omega : 0 < y - a) (by omega)
      rw [h1, h2] at hnext
      have hy_rew : a + (y - a) = y := by omega
      have hy1_rew : a + (y - a + 1) = y + 1 := by omega
      rw [hy_rew, hy1_rew] at hnext
      exact hnext.symm
    have hhit_n : value (2 ^ n) y a = 2 ^ n := by
      obtain ⟨py, hpy⟩ := firstHit_any_row (N := 2 ^ n) hy_pos hy_lt_n.le
      obtain ⟨ty, _, rfl⟩ := firstHit_eq_two_pow hy_pos hy_lt_n.le hpy
      have hty_le : ty ≤ n - 3 := by
        by_contra! hgt
        have hge : 2 * a ≤ 2 ^ ty := by
          rw [← h2a]; exact pow_le_pow_right₀ (by decide) (by omega)
        have hlt := value_strictMono_of_firstHit hy_pos hy_lt_n hpy (by omega : 0 < 1)
          (by omega : 1 < a + 1) (by omega)
        rw [(value_source (2 ^ n)).first hy_pos hy_lt_n, hstep_n] at hlt
        omega
      exact (hit_iff_dvd hy_pos hy_lt_n.le hpy ha_pos (by omega)).mpr (pow_dvd_pow 2 hty_le)
    have hhit_2a : value (2 ^ (n + 1)) y (2 ^ (n - 2)) = 2 ^ (n + 1) := by
      have h := hit_next_double (n := n) (r := n - 3) hy_pos hy_lt_n.le (by omega) hhit_n
      rwa [show n - 3 + 1 = n - 2 by omega] at h
    obtain ⟨pm, hpm⟩ := firstHit_any_row (N := 2 ^ (n + 1)) hy_pos hy_lt_m.le
    obtain ⟨tm, _, rfl⟩ := firstHit_eq_two_pow hy_pos hy_lt_m.le hpm
    have htm_le : tm ≤ n - 2 := by
      have hd := (hit_iff_dvd hy_pos hy_lt_m.le hpm (Nat.two_pow_pos _) (by omega)).mp hhit_2a
      exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp (Nat.le_of_dvd (Nat.two_pow_pos _) hd)
    have htm_ne : tm ≠ n - 2 := by
      intro heq; subst heq
      have hhalf := value_half_of_firstHit_double (n := n + 1) (r := n - 3) (by omega) hy_pos hy_lt_n
        (by omega) (by rwa [show n - 3 + 1 = n - 2 by omega])
        (by simpa using hhit_n)
      have hfb := forbidden_band_even (m := n + 1) (by omega) heven_m y
        (by simp [show n + 1 - 4 = n - 3 by omega]; omega)
        (by simp [show n + 1 - 3 = n - 2 by omega]; omega)
        a ha_pos (by omega)
      simp only [show n + 1 - 3 = n - 2 by omega, show n + 1 - 1 = n by omega] at hfb hhalf
      rw [hhalf] at hfb
      omega
    exact (hit_iff_dvd hy_pos hy_lt_m.le hpm ha_pos (by omega)).mpr (pow_dvd_pow 2 (by omega : tm ≤ n - 3))
  intro b hb
  induction b with
  | zero => omega
  | succ b ihb =>
    intro hb_le
    cases b with
    | zero => exact (value_source (2 ^ (n + 1))).first ha_pos (by omega)
    | succ b =>
      rw [(value_source (2 ^ (n + 1))).next ha_pos (by omega) (by omega) (by omega),
        ihb (by omega) (by omega)]
      set y := a + (b + 1)
      have hhit_y := hhit_m y (by omega) (by omega)
      have hmod : (a + 1) % a = 1 % a := by
        have h1 : a + 1 = 1 * a + 1 := by omega
        rw [h1, Nat.mul_add_mod_self_right]
      rw [value_eq_of_mod_hit (r := n - 3) (by omega) (by omega) (by omega) hhit_y
        (by omega) (by omega) (by omega) (by omega) hmod,
        (value_source (2 ^ (n + 1))).first (by omega) (by omega)]
      omega

/-- For every even `m ≥ 6`, row `2^(m - 4)` of `A_m` hits `2^m` by `2^(m - 2)`:
    `value (2^m) (2^(m-4)) (2^(m-2)) = 2^m`. -/
theorem value_sub_four_hit_of_even {m : ℕ} (hm : 6 ≤ m) (heven : Even m) :
    value (2 ^ m) (2 ^ (m - 4)) (2 ^ (m - 2)) = 2 ^ m := by
  set n := m - 1
  have hm_eq : m = n + 1 := by omega
  have hn : 5 ≤ n := by omega
  have hodd : Odd n := by rcases heven with ⟨r, hr⟩; exact ⟨r - 1, by omega⟩
  set a := 2 ^ (m - 4)
  have ha_pos : 0 < a := Nat.two_pow_pos _
  have h2a : 2 ^ (m - 3) = 2 * a := by
    change 2 ^ (m - 3) = 2 * 2 ^ (m - 4)
    rw [show m - 3 = (m - 4) + 1 by omega, pow_succ, Nat.mul_comm]
  have h4a : 2 ^ (m - 2) = 4 * a := by
    change 2 ^ (m - 2) = 4 * 2 ^ (m - 4)
    rw [show m - 2 = (m - 4) + 2 by omega, pow_add]; ring
  have h8a : 2 ^ (m - 1) = 8 * a := by
    change 2 ^ (m - 1) = 8 * 2 ^ (m - 4)
    rw [show m - 1 = (m - 4) + 3 by omega, pow_add]; ring
  have h16a : 2 ^ m = 16 * a := by
    change 2 ^ m = 16 * 2 ^ (m - 4)
    conv_lhs => rw [show m = (m - 4) + 4 by omega, pow_add]
    ring
  -- Step 1: `a * a = 2a` in `A_m`.
  have haa : value (2 ^ m) a a = 2 * a := by
    have h := value_sub_four_linear_of_even hm heven a ha_pos le_rfl
    change value (2 ^ m) a a = a + a at h
    omega
  -- Step 2: `(2a) * (2a) > 2^(m-1)` in `A_m` via `quarter_sub_two_pow_parity` at odd `k = m - 3`.
  have hk_odd : Odd (m - 3) := by rcases heven with ⟨r, hr⟩; exact ⟨r - 2, by omega⟩
  have hq := (quarter_sub_two_pow_parity (n := m) (k := m - 3) (by omega) le_rfl).2 hk_odd
  have h2a_gt_succ : 2 ^ (m - 1) < value (2 ^ m) (2 * a) (a + 1) := by
    have h := hq.2.1
    rw [show 2 ^ (m - 2) - 2 ^ (m - 3) = 2 * a by omega,
        show m - 3 - 1 = m - 4 by omega] at h
    exact h
  have h2a_fh : FirstHit (2 ^ m) (2 * a) (2 ^ (m - 2)) := by
    have h := (eighth_row_parity m (by omega)).1 heven
    rwa [h2a] at h
  have h2a_2a_gt : 2 ^ (m - 1) < value (2 ^ m) (2 * a) (2 * a) := by
    by_cases ha1 : a = 1
    · rw [ha1] at h2a_gt_succ ⊢; exact h2a_gt_succ
    · have hmono := value_strictMono_of_firstHit (n := m) (by omega) (by omega) h2a_fh
        (by omega : 0 < a + 1) (by omega : a + 1 < 2 * a) (by omega)
      omega
  -- Step 3: by left distributivity, `a * (2a) = (a * a) * (a * a) = (2a) * (2a) > 2^(m-1)`.
  have ha_2a_gt : 2 ^ (m - 1) < value (2 ^ m) a (2 * a) := by
    have hld : value (2 ^ m) a (2 * a) = value (2 ^ m) (2 * a) (2 * a) := by
      calc value (2 ^ m) a (2 * a)
          = value (2 ^ m) a (value (2 ^ m) a a) := by rw [haa]
        _ = value (2 ^ m) (value (2 ^ m) a a) (value (2 ^ m) a a) :=
            dyadic_left_distrib m ha_pos (by omega) ha_pos (by omega) ha_pos (by omega)
        _ = value (2 ^ m) (2 * a) (2 * a) := by rw [haa]
    rw [hld]; exact h2a_2a_gt
  -- Step 4: in `A_{m-1}` (`n` odd), `a = 2^(n-3)` has `FirstHit (2^n) a (2^(n-1)) = 2^(m-2)`.
  have hfh_prev : FirstHit (2 ^ (m - 1)) a (2 ^ (m - 2)) := by
    have h := (eighth_row_parity n (by omega)).2 hodd
    simpa [a, n, show m - 1 - 3 = m - 4 by omega, show m - 1 - 1 = m - 2 by omega] using h
  have hhit_prev : value (2 ^ (m - 1)) a (2 ^ (m - 2)) = 2 ^ (m - 1) :=
    (hit_iff_dvd ha_pos (by omega) hfh_prev (Nat.two_pow_pos _) (by omega)).mpr dvd_rfl
  -- Double to `A_m`: `value (2^m) a (2^(m-1)) = 2^m`.
  have hhit_double : value (2 ^ m) a (2 ^ (m - 1)) = 2 ^ m := by
    have h := hit_next_double (n := m - 1) (r := m - 2) ha_pos (by omega) (by omega) hhit_prev
    simpa [show m - 1 + 1 = m by omega, show m - 2 + 1 = m - 1 by omega] using h
  -- Step 5: `p_m(a) = 2^t` with `t ≤ m - 1`; if `t = m - 1` then `a * 4a = 2^(m-1)` contradicts `a * 2a > 2^(m-1)`.
  obtain ⟨p, hp⟩ := firstHit_any_row (N := 2 ^ m) ha_pos (by omega : a ≤ 2 ^ m)
  obtain ⟨t, _, rfl⟩ := firstHit_eq_two_pow ha_pos (by omega : a ≤ 2 ^ m) hp
  have ht_le : t ≤ m - 1 := by
    have hd := (hit_iff_dvd ha_pos (by omega) hp (Nat.two_pow_pos _) (by omega)).mp hhit_double
    exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp (Nat.le_of_dvd (Nat.two_pow_pos _) hd)
  have ht_ne : t ≠ m - 1 := by
    intro heq; subst heq
    have hhalf := value_half_of_firstHit_double (n := m) (r := m - 2) (by omega) ha_pos (by omega)
      (by omega) (by rwa [show m - 2 + 1 = m - 1 by omega]) hhit_prev
    have hmono := value_strictMono_of_firstHit ha_pos (by omega) hp
      (by omega : 0 < 2 * a) (by omega : 2 * a < 2 ^ (m - 2)) (by omega)
    omega
  exact (hit_iff_dvd ha_pos (by omega) hp (Nat.two_pow_pos _) (by omega)).mpr
    (pow_dvd_pow 2 (by omega : t ≤ m - 2))

/-- If row `q` of `A_n` is linear up to `L`, then every strictly intermediate row
    `q + r` (`0 < r < L`) satisfies `value (2^n) (q + r) q = 2^n`. -/
theorem hit_of_linear_prefix {n q L r : ℕ} (hq : 0 < q) (hqN : q < 2 ^ n)
    (hr : 0 < r) (hrL : r < L) (hL : q + L ≤ 2 ^ n)
    (hlin : ∀ b, 0 < b → b ≤ L → value (2 ^ n) q b = q + b) :
    value (2 ^ n) (q + r) q = 2 ^ n := by
  have hy_pos : 0 < q + r := by omega
  have hy_lt : q + r < 2 ^ n := by omega
  have hnext := (value_source (2 ^ n)).next hq hqN hr (by omega : r < 2 ^ n)
  rw [hlin r hr (by omega), hlin (r + 1) (by omega) (by omega)] at hnext
  have hstep : value (2 ^ n) (q + r) (q + 1) = q + r + 1 := by omega
  have hrec := (value_source (2 ^ n)).next hy_pos hy_lt hq hqN
  obtain ⟨hv_pos, hv_le, hv_gt⟩ := value_range hy_pos hy_lt.le hq hqN.le
  by_contra hne
  have hv_lt : value (2 ^ n) (q + r) q < 2 ^ n := lt_of_le_of_ne hv_le hne
  have hgt1 : q + r < value (2 ^ n) (q + r) q := hv_gt hy_lt
  have hgt2 : value (2 ^ n) (q + r) q < value (2 ^ n) (value (2 ^ n) (q + r) q) (q + r + 1) :=
    (value_range hv_pos hv_le (by omega) (by omega)).2.2 hv_lt
  omega

/-- **Universal Linear-Anchor Lifting Lemma**:
    Assuming `ScalingEmbed m r` (`n = m + 1 + r`, `d = 2^r`), if an anchor `q = A * d`
    is linear up to `L * d` (`L < 2^m`, `A + L ≤ 2^(m+1)`) and hits `2^n` by `2^(n-1)`,
    then `BlockShift (m + 1) r` holds on the ENTIRE interval `A ≤ a < A + L`. -/
theorem blockShift_of_linear_anchor {m r A L : ℕ}
    (hE : ScalingEmbed m r)
    (hA : 0 < A) (hL : 0 < L) (hL_lt : L < 2 ^ m) (hAL : A + L ≤ 2 ^ (m + 1))
    (hlin : ∀ b, 0 < b → b ≤ L * 2 ^ r →
      value (2 ^ (m + 1 + r)) (A * 2 ^ r) b = A * 2 ^ r + b)
    (hhit : value (2 ^ (m + 1 + r)) (A * 2 ^ r) (2 ^ (m + r)) = 2 ^ (m + 1 + r)) :
    ∀ a, A ≤ a → a < A + L →
      value (2 ^ (m + 1 + r)) (a * 2 ^ r) (2 ^ r) = (a + 1) * 2 ^ r := by
  set n := m + 1 + r
  set d := 2 ^ r
  set q := A * d
  have hd_pos : 0 < d := Nat.two_pow_pos r
  have hpow_n1 : 2 ^ (m + r) = 2 ^ m * d := by rw [pow_add]
  have hpow_n : 2 ^ n = 2 ^ (m + 1) * d := by rw [pow_add]
  have h2_le : 2 ^ (m + r) ≤ 2 ^ n := pow_le_pow_right₀ (by decide) (by omega)
  have hq_pos : 0 < q := Nat.mul_pos hA hd_pos
  have hqL_le : q + L * d ≤ 2 ^ n := by
    have : q + L * d = (A + L) * d := by ring
    rw [this, hpow_n]
    exact Nat.mul_le_mul_right d hAL
  have hq_lt : q < 2 ^ n := by
    have : 0 < L * d := Nat.mul_pos hL hd_pos
    omega
  have hB : BlockShift m r := scalingEmbed_iff_blockShift.mp hE
  intro a ha_lo ha_hi
  by_cases haA : a = A
  · rw [haA, hlin d hd_pos (by nlinarith)]
    ring
  · set u := a - A
    have hu_pos : 0 < u := by omega
    have hu_lt_L : u < L := by omega
    have hu_lt_m : u < 2 ^ m := by omega
    have ha_eq : a * d = q + u * d := by
      have : a = A + u := by omega
      rw [this]; ring
    have ha_pos : 0 < a * d := by omega
    have ha_lt : a * d < 2 ^ n := by
      have : u * d < L * d := Nat.mul_lt_mul_of_pos_right hu_lt_L hd_pos
      omega
    have hqu : value (2 ^ n) q (u * d) = a * d := by
      rw [hlin (u * d) (Nat.mul_pos hu_pos hd_pos) (Nat.mul_le_mul_right d hu_lt_L.le), ha_eq]
    have hqd : value (2 ^ n) q d = q + d := hlin d hd_pos (by nlinarith)
    -- Step 1: `value (2^n) (a * d) q = 2^n`, so `p_n(a * d) ∣ q`, hence `(a*d)*(q + d) = (a*d)*d`.
    have hhit_ad : value (2 ^ n) (a * d) q = 2 ^ n := by
      rw [ha_eq]
      exact hit_of_linear_prefix hq_pos hq_lt (Nat.mul_pos hu_pos hd_pos)
        (Nat.mul_lt_mul_of_pos_right hu_lt_L hd_pos) hqL_le hlin
    obtain ⟨pa, hpa⟩ := firstHit_any_row (N := 2 ^ n) ha_pos ha_lt.le
    have hdvd_q : pa ∣ q :=
      (hit_iff_dvd ha_pos ha_lt.le hpa hq_pos hq_lt.le).mp hhit_ad
    obtain ⟨kq, hkq⟩ := hdvd_q
    have hqd_le : q + d ≤ 2 ^ n := by
      have : d ≤ L * d := Nat.le_mul_of_pos_left d hL
      omega
    have hper : value (2 ^ n) (a * d) (q + d) = value (2 ^ n) (a * d) d := by
      have hcomm : q + d = d + kq * pa := by rw [hkq]; ring
      rw [hcomm]
      exact value_add_mul_period ha_pos ha_lt hpa hd_pos (by omega)
    -- Step 2: left distributivity `(a*d)*d = (a*d)*(q+d) = (q*(u*d))*(q*d) = q*((u*d)*d)`.
    have hud_lt_n1 : u * d < 2 ^ (m + r) := by
      rw [hpow_n1]; exact Nat.mul_lt_mul_of_pos_right hu_lt_m hd_pos
    have hd_le_n1 : d ≤ 2 ^ (m + r) := by
      rw [hpow_n1]; exact Nat.le_mul_of_pos_left d (Nat.two_pow_pos m)
    have hud_le_n : u * d ≤ 2 ^ n := le_trans hud_lt_n1.le h2_le
    have hd_le_n : d ≤ 2 ^ n := le_trans hd_le_n1 h2_le
    have hld : value (2 ^ n) (a * d) d = value (2 ^ n) q (value (2 ^ n) (u * d) d) := by
      rw [← hper, ← hqu, ← hqd]
      exact (dyadic_left_distrib n hq_pos hq_lt.le (Nat.mul_pos hu_pos hd_pos) hud_le_n
        hd_pos hd_le_n).symm
    -- Step 3: project `(u*d)*d` from `A_n` to `A_{m+r}` using `BlockShift m r`.
    have hproj := value_proj_le (m := m + r) (n := n) (a := u * d) (b := d)
      (by omega) (Nat.mul_pos hu_pos hd_pos) hud_le_n hd_pos hd_le_n
    rw [positiveResidue_identity (Nat.mul_pos hu_pos hd_pos) hud_lt_n1.le,
        positiveResidue_identity hd_pos hd_le_n1,
        hB u hu_pos hu_lt_m] at hproj
    obtain ⟨hv_pos, hv_le, _⟩ := value_range (N := 2 ^ n) (a := u * d) (b := d)
      (Nat.mul_pos hu_pos hd_pos) hud_le_n hd_pos hd_le_n
    have hu1d_lt_n1 : (u + 1) * d < 2 ^ (m + r) := by
      rw [hpow_n1]; exact Nat.mul_lt_mul_of_pos_right (by omega : u + 1 < 2 ^ m) hd_pos
    have hu1d_le_n : (u + 1) * d ≤ 2 ^ n := le_trans hu1d_lt_n1.le h2_le
    have hmod : value (2 ^ n) (u * d) d % 2 ^ (m + r) = ((u + 1) * d) % 2 ^ (m + r) :=
      mod_eq_of_positiveResidue (Nat.two_pow_pos _) hv_pos (Nat.mul_pos (by omega) hd_pos)
        hu1d_lt_n1 hproj
    -- Step 4: reduce mod `2^(m+r)` via `hhit` and evaluate `q * ((u+1)*d)` via `hlin`.
    rw [hld, value_eq_of_mod_hit (r := m + r) hq_pos hq_lt (by omega) hhit
        hv_pos hv_le (Nat.mul_pos (by omega) hd_pos) hu1d_le_n hmod,
        hlin ((u + 1) * d) (Nat.mul_pos (by omega) hd_pos)
          (Nat.mul_le_mul_right d (by omega))]
    have : q + (u + 1) * d = (a + 1) * d := by
      have : a = A + u := by omega
      rw [this]; ring
    exact this

/-- **Universal Quarter Reduction (all `m ≥ 2`, all `r : ℕ`)**:
    Given `ScalingEmbed m r`, `ScalingEmbed (m + 1) r` holds if and only if
    `BlockShift (m + 1) r` holds on the first quarter `1 ≤ a < 2^(m - 1)`
    (3/4 of the table is automatic). -/
theorem scalingEmbed_succ_iff_quarter {m r : ℕ} (hm : 2 ≤ m) (hE : ScalingEmbed m r) :
    ScalingEmbed (m + 1) r ↔
      ∀ a, 0 < a → a < 2 ^ (m - 1) →
        value (2 ^ (m + 1 + r)) (a * 2 ^ r) (2 ^ r) = (a + 1) * 2 ^ r := by
  rw [scalingEmbed_succ_iff_lower_half (by omega) hE]
  constructor
  · intro h a ha ha_lt
    exact h a ha (lt_of_lt_of_le ha_lt (pow_le_pow_right₀ (by decide) (by omega)))
  · intro hQ a ha ha_lt
    by_cases hlt : a < 2 ^ (m - 1)
    · exact hQ a ha hlt
    · -- Anchor `A = 2^(m - 1)`, `L = 2^(m - 1)` (`q = 2^(n - 2)`).
      set n := m + 1 + r
      have hpow_m : 2 ^ m = 2 ^ (m - 1) + 2 ^ (m - 1) := by
        conv_lhs => rw [show m = (m - 1) + 1 by omega, pow_succ]
        omega
      have hpow_m1 : 2 ^ (m + 1) = 2 * 2 ^ m := by rw [pow_succ, Nat.mul_comm]
      have hq_eq : 2 ^ (m - 1) * 2 ^ r = 2 ^ (n - 2) := by
        rw [← pow_add]; congr 1; omega
      have hlin : ∀ b, 0 < b → b ≤ 2 ^ (m - 1) * 2 ^ r →
          value (2 ^ n) (2 ^ (m - 1) * 2 ^ r) b = 2 ^ (m - 1) * 2 ^ r + b := by
        intro b hb1 hb2
        rw [hq_eq] at hb2 ⊢
        exact value_quarter_row (n := n) (by omega) hb1 hb2
      have hhit : value (2 ^ n) (2 ^ (m - 1) * 2 ^ r) (2 ^ (m + r)) = 2 ^ n := by
        rw [hq_eq]
        have hfh := firstHit_quarter_row (n := n) (by omega)
        have h1 : value (2 ^ n) (2 ^ (n - 2)) (2 ^ (n - 1)) = 2 ^ n :=
          (hit_iff_dvd (Nat.two_pow_pos (n - 2)) (pow_le_pow_right₀ (by decide) (by omega)) hfh
            (Nat.two_pow_pos (n - 1)) (pow_le_pow_right₀ (by decide) (by omega))).mpr dvd_rfl
        rwa [show n - 1 = m + r by omega] at h1
      exact blockShift_of_linear_anchor hE (Nat.two_pow_pos _) (Nat.two_pow_pos _)
        (Nat.pow_lt_pow_right (by decide) (by omega)) (by omega) hlin hhit a (by omega) (by omega)

/-- **Universal Eighth Reduction (all `m ≥ 4`, all `r : ℕ`)**:
    Given `ScalingEmbed m r`, `ScalingEmbed (m + 1) r` holds if and only if
    `BlockShift (m + 1) r` holds on the first eighth `1 ≤ a < 2^(m - 2)`
    (7/8 of the table is automatic, for both odd and even `m + 1 + r`). -/
theorem scalingEmbed_succ_iff_eighth {m r : ℕ} (hm : 4 ≤ m) (hE : ScalingEmbed m r) :
    ScalingEmbed (m + 1) r ↔
      ∀ a, 0 < a → a < 2 ^ (m - 2) →
        value (2 ^ (m + 1 + r)) (a * 2 ^ r) (2 ^ r) = (a + 1) * 2 ^ r := by
  rw [scalingEmbed_succ_iff_quarter (by omega) hE]
  constructor
  · intro h a ha ha_lt
    exact h a ha (lt_of_lt_of_le ha_lt (pow_le_pow_right₀ (by decide) (by omega)))
  · intro hE8 a ha ha_lt
    by_cases hlt : a < 2 ^ (m - 2)
    · exact hE8 a ha hlt
    · set n := m + 1 + r
      have hn5 : 5 ≤ n := by omega
      have hpow_m2 : 2 ^ (m - 1) = 2 ^ (m - 2) + 2 ^ (m - 2) := by
        conv_lhs => rw [show m - 1 = (m - 2) + 1 by omega, pow_succ]
        omega
      have hpow_m3 : 2 ^ (m - 2) = 2 ^ (m - 3) + 2 ^ (m - 3) := by
        conv_lhs => rw [show m - 2 = (m - 3) + 1 by omega, pow_succ]
        omega
      have hpow_m : 2 ^ m = 2 * 2 ^ (m - 1) := by
        conv_lhs => rw [show m = (m - 1) + 1 by omega, pow_succ, Nat.mul_comm]
      have hpow_m1 : 2 ^ (m + 1) = 2 * 2 ^ m := by rw [pow_succ, Nat.mul_comm]
      have hq3_eq : 2 ^ (m - 2) * 2 ^ r = 2 ^ (n - 3) := by
        rw [← pow_add]; congr 1; omega
      have hq4_eq : 2 ^ (m - 3) * 2 ^ r = 2 ^ (n - 4) := by
        rw [← pow_add]; congr 1; omega
      have hsub3 : 2 ^ (n - 2) - 2 ^ (n - 3) = 2 ^ (n - 3) := by
        have : 2 ^ (n - 2) = 2 * 2 ^ (n - 3) := by
          conv_lhs => rw [show n - 2 = (n - 3) + 1 by omega, pow_succ, Nat.mul_comm]
        omega
      rcases Nat.even_or_odd n with heven | hodd
      · -- Even `n ≥ 6`: split `[2^(m-2), 2^(m-1))` at `3 * 2^(m-3)`.
        have hn6 : 6 ≤ n := by rcases heven with ⟨k, hk⟩; omega
        have hk3_odd : Odd (n - 3) := by rcases heven with ⟨k, hk⟩; exact ⟨k - 2, by omega⟩
        have hk4_even : Even (n - 4) := by rcases heven with ⟨k, hk⟩; exact ⟨k - 2, by omega⟩
        by_cases hmid : a < 3 * 2 ^ (m - 3)
        · -- Sub-anchor 1: `A = 2^(m-2)`, `L = 2^(m-3)` (`q = 2^(n-3)`).
          have hq := (quarter_sub_two_pow_parity (n := n) (k := n - 3) hn5 le_rfl).2 hk3_odd
          have hlin : ∀ b, 0 < b → b ≤ 2 ^ (m - 3) * 2 ^ r →
              value (2 ^ n) (2 ^ (m - 2) * 2 ^ r) b = 2 ^ (m - 2) * 2 ^ r + b := by
            intro b hb1 hb2
            rw [hq3_eq]
            rw [hq4_eq] at hb2
            have h := hq.2.2 b hb1 (by rwa [show n - 3 - 1 = n - 4 by omega])
            rwa [hsub3] at h
          have hhit : value (2 ^ n) (2 ^ (m - 2) * 2 ^ r) (2 ^ (m + r)) = 2 ^ n := by
            rw [hq3_eq]
            have hhit2 : value (2 ^ n) (2 ^ (n - 3)) (2 ^ (n - 2)) = 2 ^ n := by
              have h := hq.1
              rwa [hsub3, show n - 3 + 1 = n - 2 by omega] at h
            obtain ⟨p, hp⟩ := firstHit_any_row (N := 2 ^ n) (Nat.two_pow_pos (n - 3))
              (pow_le_pow_right₀ (by decide) (by omega))
            have hd := (hit_iff_dvd (Nat.two_pow_pos (n - 3)) (pow_le_pow_right₀ (by decide) (by omega))
              hp (Nat.two_pow_pos (n - 2)) (pow_le_pow_right₀ (by decide) (by omega))).mp hhit2
            exact (hit_iff_dvd (Nat.two_pow_pos (n - 3)) (pow_le_pow_right₀ (by decide) (by omega))
              hp (Nat.two_pow_pos (m + r)) (pow_le_pow_right₀ (by decide) (by omega))).mpr
              (dvd_trans hd (pow_dvd_pow 2 (by omega)))
          exact blockShift_of_linear_anchor hE (Nat.two_pow_pos _) (Nat.two_pow_pos _)
            (Nat.pow_lt_pow_right (by decide) (by omega)) (by omega) hlin hhit a (by omega) (by omega)
        · -- Sub-anchor 2: `A = 3 * 2^(m-3)`, `L = 2^(m-3)` (`q = 3 * 2^(n-4) = 2^(n-2) - 2^(n-4)`).
          have hq34_eq : 3 * 2 ^ (m - 3) * 2 ^ r = 2 ^ (n - 2) - 2 ^ (n - 4) := by
            have h1 : 3 * 2 ^ (m - 3) * 2 ^ r = 3 * 2 ^ (n - 4) := by rw [Nat.mul_assoc, hq4_eq]
            have h2 : 2 ^ (n - 2) = 4 * 2 ^ (n - 4) := by
              conv_lhs => rw [show n - 2 = (n - 4) + 2 by omega, pow_add]
              omega
            omega
          have hq := (quarter_sub_two_pow_parity (n := n) (k := n - 4) hn5 (by omega)).1 hk4_even
          have hlin : ∀ b, 0 < b → b ≤ 2 ^ (m - 3) * 2 ^ r →
              value (2 ^ n) (3 * 2 ^ (m - 3) * 2 ^ r) b = 3 * 2 ^ (m - 3) * 2 ^ r + b := by
            intro b hb1 hb2
            rw [hq34_eq]
            rw [hq4_eq] at hb2
            exact hq.2.2 b hb1 hb2
          have hhit : value (2 ^ n) (3 * 2 ^ (m - 3) * 2 ^ r) (2 ^ (m + r)) = 2 ^ n := by
            rw [hq34_eq]
            have hfh := hq.1
            have hpos : 0 < 2 ^ (n - 2) - 2 ^ (n - 4) := by
              have : 2 ^ (n - 4) < 2 ^ (n - 2) := Nat.pow_lt_pow_right (by decide) (by omega)
              omega
            have hle : 2 ^ (n - 2) - 2 ^ (n - 4) ≤ 2 ^ n :=
              le_trans (Nat.sub_le _ _) (pow_le_pow_right₀ (by decide) (by omega))
            exact (hit_iff_dvd hpos hle hfh (Nat.two_pow_pos (m + r))
              (pow_le_pow_right₀ (by decide) (by omega))).mpr
              (pow_dvd_pow 2 (by omega))
          exact blockShift_of_linear_anchor hE (by positivity) (Nat.two_pow_pos _)
            (Nat.pow_lt_pow_right (by decide) (by omega)) (by omega) hlin hhit a (by omega) (by omega)
      · -- Odd `n ≥ 5`: single anchor `A = 2^(m-2)`, `L = 2^(m-2)` (`q = 2^(n-3)`).
        have hk3_even : Even (n - 3) := by rcases hodd with ⟨k, hk⟩; exact ⟨k - 1, by omega⟩
        have hq := (quarter_sub_two_pow_parity (n := n) (k := n - 3) hn5 le_rfl).1 hk3_even
        have hlin : ∀ b, 0 < b → b ≤ 2 ^ (m - 2) * 2 ^ r →
            value (2 ^ n) (2 ^ (m - 2) * 2 ^ r) b = 2 ^ (m - 2) * 2 ^ r + b := by
          intro b hb1 hb2
          rw [hq3_eq] at hb2 ⊢
          have h := hq.2.2 b hb1 hb2
          rwa [hsub3] at h
        have hhit : value (2 ^ n) (2 ^ (m - 2) * 2 ^ r) (2 ^ (m + r)) = 2 ^ n := by
          rw [hq3_eq]
          have hfh : FirstHit (2 ^ n) (2 ^ (n - 3)) (2 ^ (n - 1)) := by
            have h := hq.1
            rwa [hsub3, show n - 3 + 2 = n - 1 by omega] at h
          have h1 : value (2 ^ n) (2 ^ (n - 3)) (2 ^ (n - 1)) = 2 ^ n :=
            (hit_iff_dvd (Nat.two_pow_pos (n - 3)) (pow_le_pow_right₀ (by decide) (by omega)) hfh
              (Nat.two_pow_pos (n - 1)) (pow_le_pow_right₀ (by decide) (by omega))).mpr dvd_rfl
          rwa [show n - 1 = m + r by omega] at h1
        exact blockShift_of_linear_anchor hE (Nat.two_pow_pos _) (Nat.two_pow_pos _)
          (Nat.pow_lt_pow_right (by decide) (by omega)) (by omega) hlin hhit a (by omega) (by omega)

/-- **Universal Even-Sixteenth Reduction (all `m ≥ 4`, `r : ℕ` with `Even (m + 1 + r)`)**:
    Given `ScalingEmbed m r`, if `m + 1 + r` is even then `ScalingEmbed (m + 1) r` holds
    if and only if `BlockShift (m + 1) r` holds on the first sixteenth `1 ≤ a < 2^(m - 3)`
    (15/16 of the table is automatic). -/
theorem scalingEmbed_succ_iff_sixteenth_of_even {m r : ℕ} (hm : 4 ≤ m)
    (heven : Even (m + 1 + r)) (hE : ScalingEmbed m r) :
    ScalingEmbed (m + 1) r ↔
      ∀ a, 0 < a → a < 2 ^ (m - 3) →
        value (2 ^ (m + 1 + r)) (a * 2 ^ r) (2 ^ r) = (a + 1) * 2 ^ r := by
  rw [scalingEmbed_succ_iff_eighth hm hE]
  constructor
  · intro h a ha ha_lt
    exact h a ha (lt_of_lt_of_le ha_lt (pow_le_pow_right₀ (by decide) (by omega)))
  · intro h16 a ha ha_lt
    by_cases hlt : a < 2 ^ (m - 3)
    · exact h16 a ha hlt
    · set n := m + 1 + r
      have hn6 : 6 ≤ n := by rcases heven with ⟨k, hk⟩; omega
      have hpow_m3 : 2 ^ (m - 2) = 2 ^ (m - 3) + 2 ^ (m - 3) := by
        conv_lhs => rw [show m - 2 = (m - 3) + 1 by omega, pow_succ]
        omega
      have hpow_m2 : 2 ^ (m - 1) = 2 * 2 ^ (m - 2) := by
        conv_lhs => rw [show m - 1 = (m - 2) + 1 by omega, pow_succ, Nat.mul_comm]
      have hpow_m : 2 ^ m = 2 * 2 ^ (m - 1) := by
        conv_lhs => rw [show m = (m - 1) + 1 by omega, pow_succ, Nat.mul_comm]
      have hpow_m1 : 2 ^ (m + 1) = 2 * 2 ^ m := by rw [pow_succ, Nat.mul_comm]
      have hq4_eq : 2 ^ (m - 3) * 2 ^ r = 2 ^ (n - 4) := by
        rw [← pow_add]; congr 1; omega
      have hlin : ∀ b, 0 < b → b ≤ 2 ^ (m - 3) * 2 ^ r →
          value (2 ^ n) (2 ^ (m - 3) * 2 ^ r) b = 2 ^ (m - 3) * 2 ^ r + b := by
        intro b hb1 hb2
        rw [hq4_eq] at hb2 ⊢
        exact value_sub_four_linear_of_even hn6 heven b hb1 hb2
      have hhit : value (2 ^ n) (2 ^ (m - 3) * 2 ^ r) (2 ^ (m + r)) = 2 ^ n := by
        rw [hq4_eq]
        have hhit2 := value_sub_four_hit_of_even hn6 heven
        obtain ⟨p, hp⟩ := firstHit_any_row (N := 2 ^ n) (Nat.two_pow_pos (n - 4))
          (pow_le_pow_right₀ (by decide) (by omega))
        have hd := (hit_iff_dvd (Nat.two_pow_pos (n - 4)) (pow_le_pow_right₀ (by decide) (by omega))
          hp (Nat.two_pow_pos (n - 2)) (pow_le_pow_right₀ (by decide) (by omega))).mp hhit2
        exact (hit_iff_dvd (Nat.two_pow_pos (n - 4)) (pow_le_pow_right₀ (by decide) (by omega))
          hp (Nat.two_pow_pos (m + r)) (pow_le_pow_right₀ (by decide) (by omega))).mpr
          (dvd_trans hd (pow_dvd_pow 2 (by omega)))
      exact blockShift_of_linear_anchor hE (Nat.two_pow_pos _) (Nat.two_pow_pos _)
        (Nat.pow_lt_pow_right (by decide) (by omega)) (by omega) hlin hhit a (by omega) (by omega)

/-- **60-of-63 Row Reduction for `ScalingEmbed 6 (2 * t)`**:
    For every `t : ℕ`, assuming `ScalingEmbed 5 (2 * t)`, the full `64 × 64` scaling
    embedding `ScalingEmbed 6 (2 * t)` holds if and only if the three entries `a ∈ {1, 2, 3}`
    satisfy `value (2^(6 + 2*t)) (a * 2^(2*t)) (2^(2*t)) = (a + 1) * 2^(2*t)`. -/
theorem scalingEmbed_six_even_iff_three_entries (t : ℕ) (hE5 : ScalingEmbed 5 (2 * t)) :
    ScalingEmbed 6 (2 * t) ↔
      ∀ a, (a = 1 ∨ a = 2 ∨ a = 3) →
        value (2 ^ (6 + 2 * t)) (a * 2 ^ (2 * t)) (2 ^ (2 * t)) = (a + 1) * 2 ^ (2 * t) := by
  have heven : Even (5 + 1 + 2 * t) := ⟨3 + t, by omega⟩
  rw [scalingEmbed_succ_iff_sixteenth_of_even (m := 5) (r := 2 * t) (by decide) heven hE5]
  constructor
  · intro h a ha
    exact h a (by omega) (by norm_num; omega)
  · intro h a ha1 ha2
    have ha_lt4 : a < 4 := by simpa using ha2
    exact h a (by omega)

/-- **Strong-Mover Alignment Lifting (Quarter Reduction)**:
    Given `ScalingEmbed m r` (`m ≥ 2`) and the first-quarter check `1 ≤ a < 2^(m - 1)`,
    every strong mover `z : Self ho` satisfies numeral alignment up to `γ_z(m + r)` for all
    `1 ≤ k ≤ 2^(m + 1)`. -/
theorem num_mul_agree_succ_of_quarter {o : Ordinal.{u}} {ho : Order.IsSuccPrelimit o} (z : Self ho)
    {m r : ℕ} (hm : 2 ≤ m) (hE : ScalingEmbed m r)
    (hQ : ∀ a, 0 < a → a < 2 ^ (m - 1) →
      value (2 ^ (m + 1 + r)) (a * 2 ^ r) (2 ^ r) = (a + 1) * 2 ^ r) :
    ∀ k, 0 < k → k ≤ 2 ^ (m + 1) →
      Agree (universeAlgebra ho) (gamma (universeAlgebra ho) z (m + r))
        (num (universeAlgebra ho) (num (universeAlgebra ho) z (2 ^ r)) k)
        (num (universeAlgebra ho) z (k * 2 ^ r)) :=
  num_mul_agree_of_scalingEmbed z (m := m + 1) (r := r) (n := m + r) (by omega)
    ((scalingEmbed_succ_iff_quarter hm hE).mpr hQ)

/-- **Strong-Mover Alignment Lifting (Eighth Reduction)**:
    Given `ScalingEmbed m r` (`m ≥ 4`) and the first-eighth check `1 ≤ a < 2^(m - 2)`,
    every strong mover `z : Self ho` satisfies numeral alignment up to `γ_z(m + r)` for all
    `1 ≤ k ≤ 2^(m + 1)`. -/
theorem num_mul_agree_succ_of_eighth {o : Ordinal.{u}} {ho : Order.IsSuccPrelimit o} (z : Self ho)
    {m r : ℕ} (hm : 4 ≤ m) (hE : ScalingEmbed m r)
    (hE8 : ∀ a, 0 < a → a < 2 ^ (m - 2) →
      value (2 ^ (m + 1 + r)) (a * 2 ^ r) (2 ^ r) = (a + 1) * 2 ^ r) :
    ∀ k, 0 < k → k ≤ 2 ^ (m + 1) →
      Agree (universeAlgebra ho) (gamma (universeAlgebra ho) z (m + r))
        (num (universeAlgebra ho) (num (universeAlgebra ho) z (2 ^ r)) k)
        (num (universeAlgebra ho) z (k * 2 ^ r)) :=
  num_mul_agree_of_scalingEmbed z (m := m + 1) (r := r) (n := m + r) (by omega)
    ((scalingEmbed_succ_iff_eighth hm hE).mpr hE8)

/-- **Strong-Mover Alignment Lifting (Even-Sixteenth Reduction)**:
    Given `ScalingEmbed m r` (`m ≥ 4`, `Even (m + 1 + r)`) and the first-sixteenth check
    `1 ≤ a < 2^(m - 3)`, every strong mover `z : Self ho` satisfies numeral alignment up to
    `γ_z(m + r)` for all `1 ≤ k ≤ 2^(m + 1)`. -/
theorem num_mul_agree_succ_of_sixteenth_of_even {o : Ordinal.{u}} {ho : Order.IsSuccPrelimit o}
    (z : Self ho) {m r : ℕ} (hm : 4 ≤ m) (heven : Even (m + 1 + r)) (hE : ScalingEmbed m r)
    (h16 : ∀ a, 0 < a → a < 2 ^ (m - 3) →
      value (2 ^ (m + 1 + r)) (a * 2 ^ r) (2 ^ r) = (a + 1) * 2 ^ r) :
    ∀ k, 0 < k → k ≤ 2 ^ (m + 1) →
      Agree (universeAlgebra ho) (gamma (universeAlgebra ho) z (m + r))
        (num (universeAlgebra ho) (num (universeAlgebra ho) z (2 ^ r)) k)
        (num (universeAlgebra ho) z (k * 2 ^ r)) :=
  num_mul_agree_of_scalingEmbed z (m := m + 1) (r := r) (n := m + r) (by omega)
    ((scalingEmbed_succ_iff_sixteenth_of_even hm heven hE).mpr h16)

end UniversalScalingEmbedLift

#print axioms value_sub_four_linear_of_even
#print axioms value_sub_four_hit_of_even
#print axioms blockShift_of_linear_anchor
#print axioms scalingEmbed_succ_iff_quarter
#print axioms scalingEmbed_succ_iff_eighth
#print axioms scalingEmbed_succ_iff_sixteenth_of_even
#print axioms scalingEmbed_six_even_iff_three_entries
#print axioms num_mul_agree_succ_of_quarter
#print axioms num_mul_agree_succ_of_eighth
#print axioms num_mul_agree_succ_of_sixteenth_of_even

end LogicUnity.CrossRepo.GeminiRecoverScalingEmbedLift
