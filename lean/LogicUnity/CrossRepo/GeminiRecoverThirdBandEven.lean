import LogicUnity.CrossRepo.GeminiRecoverAtlasBridge

/-!
# RECOVER (Row 12): Even-`n` Third-Band Period Classification, All-`n` `ShiftMatches4` Reduction,
# and Unconditional Stage-8 `[γ 5, o)` Atlas Invariance

1. **All-even-`n` third-band Laver period classification (`live_at_sub_three_even_subset`)**:
   For every even `n ≥ 4` and every `a ∈ [2^(n-4), 2^n]`,
   `value (2^n) a (2^(n-3)) < 2^n` implies `a = k * 2^(n-4)` with
   `k ∈ {1, 2, 3, 4, 5, 6, 8, 9, 10, 12, 16}`.
2. **All-`n` `ShiftMatches4` third-band atlas invariance (`thirdBandAtlas_eq_of_shiftMatches4`,
   `thirdBandAtlas_eq_even_of_shiftMatches4_and_no_low`, `separating_lt_gamma_sub_three_even`)**:
   Whenever `ShiftMatches4 n` (`∀ k ∈ [1, 16], iterApp (value (2^(n+1))) (2^(n-4)) k = k * 2^(n-4)`)
   and `NoLowLiveEven n` (`∀ a ∈ (0, 2^(n-4)), value (2^n) a (2^(n-3)) = 2^n`) hold for even `n ≥ 4`,
   `sig z n x` on `[γ(n-3), o)` is a deterministic mover-independent lift of `sig (num z (2^(n-4))) 4 x`
   on `[γ g 1, o)`. By `GeminiRecoverUnrelatedMovers.atlas_eq_of_le_four`, `ThirdBandAtlas z n = ThirdBandAtlas z' n`
   for all limit ranks `o, o'` and all strong movers `z : Self ho`, `z' : Self ho'`, forcing every
   stage-`n` separating point strictly below `γ z (n - 3)`.
3. **Pure kernel verification of `A_8` (`N = 256`) and `A_9` (`a ≥ 16`, `N = 512`)** (`no_low_live_eight`,
   `shiftMatches4_eight`), yielding **unconditional stage-8 third-band invariance**
   (`thirdBandAtlas_eight_eq`, `separating_eight_lt_gamma_five`).
-/

set_option maxHeartbeats 2000000
set_option maxRecDepth 2048

namespace LogicUnity.CrossRepo.GeminiRecoverThirdBandEven

open LogicUnity.TrackA ZFSet Ordinal Order Function Proofs.III25
open LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages
open LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy
open Horizon LaverFBridge AppRibbonCopy RealizeQiSource RealizeAbstractTables AppDyadicCritical
open RealizeAbstractRestriction DotRecoverFullOrbitAtlas GeminiRecoverAtlasBridge
open scoped Classical

universe u v

/-! ## Section 0. Laver-Table Period & Parity Infrastructure -/

section LaverFoundation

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


end LaverFoundation

/-! ## Section 1. All-Even-`n` Third-Band Laver Period Classification -/

section EvenThirdBandClassification

/-- Base case `n = 4`: live elements at `b = 2` in `A_4` (`N = 16`). -/
private theorem live_at_sub_three_four {a : ℕ} (ha : 1 ≤ a) (haN : a ≤ 16)
    (hlive : value 16 a 2 < 16) :
    a = 1 ∨ a = 2 ∨ a = 3 ∨ a = 4 ∨ a = 5 ∨ a = 6 ∨
    a = 8 ∨ a = 9 ∨ a = 10 ∨ a = 12 ∨ a = 16 := by
  have h16 : value 16 7 2 = 16 ∧ value 16 11 2 = 16 ∧ value 16 13 2 = 16 ∧
      value 16 14 2 = 16 ∧ value 16 15 2 = 16 := by
    have hv7 : value 16 7 2 = 16 := by
      have hq := (value_quarter_row (n := 4) (by decide) (by decide : 0 < 3) (by decide : 3 ≤ 4))
      -- Direct via value_half_sub_two_pow / value_source
      have h71 : value 16 7 1 = 8 := (value_source 16).first (by decide) (by decide)
      have h88 : value 16 8 8 = 16 := by
        have h := value_half_row (n := 4) (by decide) (by decide : 0 < 8) (by decide : 8 ≤ 8)
        simpa using h
      rw [(value_source 16).next (by decide) (by decide) (by decide) (by decide), h71, h88]
    have hv15 : value 16 15 2 = 16 := by
      rw [(value_source 16).next (by decide) (by decide) (by decide) (by decide),
        (value_source 16).first (by decide) (by decide),
        (value_source 16).top (by decide) (by decide)]
    have hv14 : value 16 14 2 = 16 := by
      have h15_15 : value 16 15 15 = 16 := by
        have hfh := firstHit_half_sub_two_pow (m := 4) (j := 0) (by decide) (by decide)
        -- 15 has period 2, wait 15 is odd, value 16 15 1 = 16!
        have h1 : value 16 15 1 = 16 := (value_source 16).first (by decide) (by decide)
        have hfh15 : FirstHit 16 15 1 := ⟨by decide, by decide, h1, fun b hb hlt => by omega⟩
        exact (hit_iff_dvd (by decide) (by decide) hfh15 (by decide) (by decide)).mpr (one_dvd _)
      rw [(value_source 16).next (by decide) (by decide) (by decide) (by decide),
        (value_source 16).first (by decide) (by decide), h15_15]
    have hv13 : value 16 13 2 = 16 := by
      have h14_14 : value 16 14 14 = 16 := by
        have h1 : value 16 14 1 = 15 := (value_source 16).first (by decide) (by decide)
        have hfh14 : FirstHit 16 14 2 := ⟨by decide, by decide, hv14, fun b hb hlt => by
          have : b = 1 := by omega
          subst this; rw [h1]; decide⟩
        exact (hit_iff_dvd (by decide) (by decide) hfh14 (by decide) (by decide)).mpr (by decide)
      rw [(value_source 16).next (by decide) (by decide) (by decide) (by decide),
        (value_source 16).first (by decide) (by decide), h14_14]
    have hv11 : value 16 11 2 = 16 := by
      have h12_12 : value 16 12 12 = 16 := by
        have hfh12 : FirstHit 16 12 4 := by
          have := (firstHit_upper_half_shift (m := 4) (x := 4) (p := 4) (by decide) (by decide) (by decide)).mpr
            (by simpa using firstHit_half_row (n := 3) (by decide))
          simpa using this
        exact (hit_iff_dvd (by decide) (by decide) hfh12 (by decide) (by decide)).mpr (by decide)
      rw [(value_source 16).next (by decide) (by decide) (by decide) (by decide),
        (value_source 16).first (by decide) (by decide), h12_12]
    exact ⟨hv7, hv11, hv13, hv14, hv15⟩
  by_contra hnot
  have hcases : a = 7 ∨ a = 11 ∨ a = 13 ∨ a = 14 ∨ a = 15 := by omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl <;> omega

/-- **All-Even-`n` Third-Band Laver Period Classification**:
    For every even `n ≥ 4` and every `a ∈ [2^(n-4), 2^n]`, if `value (2^n) a (2^(n-3)) < 2^n`,
    then `a = k * 2^(n-4)` with `k ∈ {1, 2, 3, 4, 5, 6, 8, 9, 10, 12, 16}`. -/
theorem live_at_sub_three_even_subset {n a : ℕ} (hn : 4 ≤ n) (heven : Even n)
    (ha : 2 ^ (n - 4) ≤ a) (haN : a ≤ 2 ^ n)
    (hlive : value (2 ^ n) a (2 ^ (n - 3)) < 2 ^ n) :
    ∃ k, 1 ≤ k ∧ k ≤ 16 ∧ a = k * 2 ^ (n - 4) ∧
      (k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨
       k = 8 ∨ k = 9 ∨ k = 10 ∨ k = 12 ∨ k = 16) := by
  by_cases hn4 : n = 4
  · subst hn4
    have h := live_at_sub_three_four (by simpa using ha) (by simpa using haN) (by simpa using hlive)
    exact ⟨a, by omega, by omega, by simp, h⟩
  · have hn6 : 6 ≤ n := by rcases heven with ⟨r, hr⟩; omega
    set u := 2 ^ (n - 4)
    have hu_pos : 0 < u := Nat.two_pow_pos _
    have h2u : 2 ^ (n - 3) = 2 * u := by
      change 2 ^ (n - 3) = 2 * 2 ^ (n - 4)
      rw [show n - 3 = (n - 4) + 1 by omega, pow_succ, Nat.mul_comm]
    have h4u : 2 ^ (n - 2) = 4 * u := by
      change 2 ^ (n - 2) = 4 * 2 ^ (n - 4)
      rw [show n - 2 = (n - 4) + 2 by omega, pow_add]; ring
    have h8u : 2 ^ (n - 1) = 8 * u := by
      change 2 ^ (n - 1) = 8 * 2 ^ (n - 4)
      rw [show n - 1 = (n - 4) + 3 by omega, pow_add]; ring
    have h16u : 2 ^ n = 16 * u := by
      change 2 ^ n = 16 * 2 ^ (n - 4)
      conv_lhs => rw [show n = (n - 4) + 4 by omega, pow_add]
      ring
    -- Split `a ∈ [u, 16u]` into bands.
    by_cases htop : a = 2 ^ n
    · exact ⟨16, by decide, by decide, by rw [htop, h16u], by simp⟩
    · by_cases hhi : 2 ^ (n - 1) < a
      · -- Upper half `(8u, 16u)`: reduce via `value_upper_half_shift` to `A_{n-1}`.
        set x := a - 2 ^ (n - 1)
        have hx1 : 0 < x := by omega
        have hx2 : x < 2 ^ (n - 1) := by omega
        have ha_eq : a = 2 ^ (n - 1) + x := by omega
        have hshift := value_upper_half_shift (m := n) (x := x) (b := 2 ^ (n - 3))
          (by omega) hx1 hx2 (Nat.two_pow_pos _) (pow_le_pow_right₀ (by decide) (by omega))
        rw [← ha_eq, positiveResidue_identity (Nat.two_pow_pos _)
          (pow_le_pow_right₀ (by decide) (by omega))] at hshift
        have hlive_x : value (2 ^ (n - 1)) x (2 ^ ((n - 1) - 2)) < 2 ^ (n - 1) := by
          rw [show (n - 1) - 2 = n - 3 by omega]; omega
        have hsub := live_at_sub_two_subset (n := n - 1) (a := x) (by omega) hx1 hx2.le hlive_x
        simp only [show (n - 1) - 3 = n - 4 by omega, show (n - 1) - 2 = n - 3 by omega,
          show (n - 1) - 1 = n - 2 by omega] at hsub
        rcases hsub with hx | hx | hx | hbad
        · exact ⟨9, by decide, by decide, by omega, by simp⟩
        · exact ⟨10, by decide, by decide, by omega, by simp⟩
        · exact ⟨12, by decide, by decide, by omega, by simp⟩
        · omega
      · by_cases hmid : a = 2 ^ (n - 1)
        · exact ⟨8, by decide, by decide, by rw [hmid, h8u], by simp⟩
        · by_cases hqtr : 2 ^ (n - 2) < a
          · -- Band `(4u, 8u)`: project to `A_{n-1}` via `hit_next_double`, then shift to `A_{n-2}`.
            set x := a - 2 ^ (n - 2)
            have hx1 : 0 < x := by omega
            have hx2 : x < 2 ^ (n - 2) := by omega
            have ha_eq : a = 2 ^ (n - 2) + x := by omega
            have hlive_prev : value (2 ^ (n - 1)) a (2 ^ (n - 4)) < 2 ^ (n - 1) := by
              by_contra! hge
              have hhit_prev : value (2 ^ (n - 1)) a (2 ^ (n - 4)) = 2 ^ (n - 1) :=
                le_antisymm (value_range (by omega) (by omega) (Nat.two_pow_pos _)
                  (pow_le_pow_right₀ (by decide) (by omega))).2.1 hge
              have hhit_n := hit_next_double (n := n - 1) (a := a) (r := n - 4)
                (by omega) (by omega) (by omega) hhit_prev
              rw [show n - 1 + 1 = n by omega, show n - 4 + 1 = n - 3 by omega] at hhit_n
              omega
            have hshift := value_upper_half_shift (m := n - 1) (x := x) (b := 2 ^ (n - 4))
              (by omega) hx1 (by simpa [show n - 1 - 1 = n - 2 by omega] using hx2)
              (Nat.two_pow_pos _) (pow_le_pow_right₀ (by decide) (by omega))
            rw [show n - 1 - 1 = n - 2 by omega, ← ha_eq,
              positiveResidue_identity (Nat.two_pow_pos _)
                (pow_le_pow_right₀ (by decide) (by omega))] at hshift
            have hlive_x : value (2 ^ (n - 2)) x (2 ^ ((n - 2) - 2)) < 2 ^ (n - 2) := by
              rw [show (n - 2) - 2 = n - 4 by omega]; omega
            have hsub := live_at_sub_two_subset (n := n - 2) (a := x) (by omega) hx1 hx2.le hlive_x
            simp only [show (n - 2) - 3 = n - 5 by omega, show (n - 2) - 2 = n - 4 by omega,
              show (n - 2) - 1 = n - 3 by omega] at hsub
            rcases hsub with hx | hx | hx | hbad
            · exfalso
              have heven2 : Even (n - 2) := by rcases heven with ⟨r, hr⟩; exact ⟨r - 1, by omega⟩
              have hfh8 := (eighth_row_parity (n - 2) (by omega)).1 heven2
              have hhit8 : value (2 ^ (n - 2)) (2 ^ ((n - 2) - 3)) (2 ^ ((n - 2) - 2)) = 2 ^ (n - 2) :=
                hfh8.2.2.1
              rw [show (n - 2) - 3 = n - 5 by omega] at hhit8
              rw [hx] at hlive_x
              omega
            · exact ⟨5, by decide, by decide, by omega, by simp⟩
            · exact ⟨6, by decide, by decide, by omega, by simp⟩
            · omega
          · by_cases h4 : a = 2 ^ (n - 2)
            · exact ⟨4, by decide, by decide, by rw [h4, h4u], by simp⟩
            · by_cases h3 : a = 3 * u
              · exact ⟨3, by decide, by decide, h3, by simp⟩
              · by_cases h2 : a = 2 ^ (n - 3)
                · exact ⟨2, by decide, by decide, by rw [h2, h2u], by simp⟩
                · by_cases h1 : a = u
                  · exact ⟨1, by decide, by decide, by omega, by simp⟩
                  · -- Remaining three open intervals are all dead at `2^(n-3)`!
                    exfalso
                    by_cases hgt3 : 3 * u < a
                    · -- Interval `(3u, 4u)`: `3u` is linear on `1..u`, so `value (2^n) a (3u + 1) = a + 1`.
                      set x := a - 3 * u
                      have hx1 : 0 < x := by omega
                      have hx2 : x < u := by omega
                      have hk_even : Even (n - 4) := by rcases heven with ⟨r, hr⟩; exact ⟨r - 2, by omega⟩
                      have hq := (quarter_sub_two_pow_parity (n := n) (k := n - 4) (by omega) (by omega)).1 hk_even
                      have h3u_eq : 2 ^ (n - 2) - 2 ^ (n - 4) = 3 * u := by omega
                      have hlin : ∀ b, 0 < b → b ≤ u → value (2 ^ n) (3 * u) b = 3 * u + b := by
                        intro b hb1 hb2
                        have h := hq.2.2 b hb1 hb2
                        rwa [h3u_eq] at h
                      have hstep : value (2 ^ n) a (3 * u + 1) = a + 1 := by
                        have h1 := (value_source (2 ^ n)).next (by omega : 0 < 3 * u) (by omega : 3 * u < 2 ^ n)
                          hx1 (by omega)
                        rw [hlin x hx1 hx2.le, hlin (x + 1) (by omega) (by omega)] at h1
                        rw [show 3 * u + x = a by omega, show 3 * u + (x + 1) = a + 1 by omega] at h1
                        exact h1.symm
                      obtain ⟨pa, hpa⟩ := firstHit_any_row (N := 2 ^ n) (by omega : 0 < a) haN
                      obtain ⟨ta, _, rfl⟩ := firstHit_eq_two_pow (by omega) haN hpa
                      have hta_le : ta ≤ n - 3 := by
                        by_contra! hgt
                        have hge : 4 * u ≤ 2 ^ ta := by
                          rw [← h4u]; exact pow_le_pow_right₀ (by decide) (by omega)
                        have hu4 : 4 ≤ u := by
                          change 2 ^ 2 ≤ 2 ^ (n - 4); exact pow_le_pow_right₀ (by decide) (by omega)
                        have hlt := value_strictMono_of_firstHit (by omega : 0 < a) (by omega : a < 2 ^ n)
                          hpa (by omega : 0 < 1) (by omega : 1 < 3 * u + 1) (by omega)
                        rw [(value_source (2 ^ n)).first (by omega) (by omega), hstep] at hlt
                        omega
                      have hhit := (hit_iff_dvd (by omega) haN hpa (Nat.two_pow_pos _)
                        (pow_le_pow_right₀ (by decide) (by omega))).mpr (pow_dvd_pow 2 hta_le)
                      omega
                    · by_cases hgt2 : 2 ^ (n - 3) < a
                      · -- Interval `(2u, 3u)`: `2u` is linear on `1..u`, so `value (2^n) a (2u + 1) = a + 1`.
                        set x := a - 2 ^ (n - 3)
                        have hx1 : 0 < x := by omega
                        have hx2 : x < u := by omega
                        have hk_odd : Odd (n - 3) := by rcases heven with ⟨r, hr⟩; exact ⟨r - 2, by omega⟩
                        have hq := (quarter_sub_two_pow_parity (n := n) (k := n - 3) (by omega) le_rfl).2 hk_odd
                        have h2u_eq : 2 ^ (n - 2) - 2 ^ (n - 3) = 2 ^ (n - 3) := by omega
                        have hlin : ∀ b, 0 < b → b ≤ u → value (2 ^ n) (2 ^ (n - 3)) b = 2 ^ (n - 3) + b := by
                          intro b hb1 hb2
                          have h := hq.2.2 b hb1 (by rw [show n - 3 - 1 = n - 4 by omega]; exact hb2)
                          rwa [h2u_eq] at h
                        have hstep : value (2 ^ n) a (2 ^ (n - 3) + 1) = a + 1 := by
                          have h1 := (value_source (2 ^ n)).next (Nat.two_pow_pos _) (by omega : 2 ^ (n - 3) < 2 ^ n)
                            hx1 (by omega)
                          rw [hlin x hx1 hx2.le, hlin (x + 1) (by omega) (by omega)] at h1
                          rw [show 2 ^ (n - 3) + x = a by omega, show 2 ^ (n - 3) + (x + 1) = a + 1 by omega] at h1
                          exact h1.symm
                        obtain ⟨pa, hpa⟩ := firstHit_any_row (N := 2 ^ n) (by omega : 0 < a) haN
                        obtain ⟨ta, _, rfl⟩ := firstHit_eq_two_pow (by omega) haN hpa
                        have hta_le : ta ≤ n - 3 := by
                          by_contra! hgt
                          have hge : 4 * u ≤ 2 ^ ta := by
                            rw [← h4u]; exact pow_le_pow_right₀ (by decide) (by omega)
                          have hu4 : 4 ≤ u := by
                            change 2 ^ 2 ≤ 2 ^ (n - 4); exact pow_le_pow_right₀ (by decide) (by omega)
                          have hlt := value_strictMono_of_firstHit (by omega : 0 < a) (by omega : a < 2 ^ n)
                            hpa (by omega : 0 < 1) (by omega : 1 < 2 ^ (n - 3) + 1) (by omega)
                          rw [(value_source (2 ^ n)).first (by omega) (by omega), hstep] at hlt
                          omega
                        have hhit := (hit_iff_dvd (by omega) haN hpa (Nat.two_pow_pos _)
                          (pow_le_pow_right₀ (by decide) (by omega))).mpr (pow_dvd_pow 2 hta_le)
                        omega
                      · -- Interval `(u, 2u)`: in `A_{n-1}` (`n-1` odd), `p_{n-1}(a) ∣ u`, so by `hit_next_double`, `value (2^n) a (2u) = 2^n`.
                        have ha1 : u < a := by omega
                        have ha2 : a < 2 * u := by omega
                        have hk_even : Even ((n - 1) - 3) := by rcases heven with ⟨r, hr⟩; exact ⟨r - 2, by omega⟩
                        have hq := (quarter_sub_two_pow_parity (n := n - 1) (k := (n - 1) - 3)
                          (by omega) le_rfl).1 hk_even
                        have hlin : ∀ b, 0 < b → b ≤ u → value (2 ^ (n - 1)) u b = u + b := by
                          intro b hb1 hb2
                          have h := hq.2.2 b hb1 (by simpa [show (n - 1) - 3 = n - 4 by omega] using hb2)
                          have hsub : 2 ^ ((n - 1) - 2) - 2 ^ ((n - 1) - 3) = u := by
                            rw [show (n - 1) - 2 = n - 3 by omega, show (n - 1) - 3 = n - 4 by omega]; omega
                          rwa [hsub] at h
                        have hstep : value (2 ^ (n - 1)) a (u + 1) = a + 1 := by
                          have h1 := (value_source (2 ^ (n - 1))).next hu_pos (by omega : u < 2 ^ (n - 1))
                            (by omega : 0 < a - u) (by omega)
                          rw [hlin (a - u) (by omega) (by omega), hlin (a - u + 1) (by omega) (by omega)] at h1
                          rw [show u + (a - u) = a by omega, show u + (a - u + 1) = a + 1 by omega] at h1
                          exact h1.symm
                        have hhit_prev : value (2 ^ (n - 1)) a u = 2 ^ (n - 1) := by
                          obtain ⟨pa, hpa⟩ := firstHit_any_row (N := 2 ^ (n - 1)) (by omega : 0 < a) (by omega)
                          obtain ⟨ta, _, rfl⟩ := firstHit_eq_two_pow (by omega) (by omega) hpa
                          have hta_le : ta ≤ n - 4 := by
                            by_contra! hgt
                            have hge : 2 * u ≤ 2 ^ ta := by
                              rw [← h2u]; exact pow_le_pow_right₀ (by decide) (by omega)
                            have hlt := value_strictMono_of_firstHit (by omega : 0 < a) (by omega : a < 2 ^ (n - 1))
                              hpa (by omega : 0 < 1) (by omega : 1 < u + 1) (by omega)
                            rw [(value_source (2 ^ (n - 1))).first (by omega) (by omega), hstep] at hlt
                            omega
                          exact (hit_iff_dvd (by omega) (by omega) hpa hu_pos (by omega)).mpr (pow_dvd_pow 2 hta_le)
                        have hhit_n := hit_next_double (n := n - 1) (a := a) (r := n - 4)
                          (by omega) (by omega) (by omega) hhit_prev
                        rw [show n - 1 + 1 = n by omega, show n - 4 + 1 = n - 3 by omega] at hhit_n
                        omega

end EvenThirdBandClassification

/-! ## Section 2. All-`n` `ShiftMatches4` Third-Band Atlas Reduction -/

section ThirdBandShiftMatches4

variable {o : Ordinal.{u}} {ho : IsSuccPrelimit o}
variable {o' : Ordinal.{v}} {ho' : IsSuccPrelimit o'}

/-- Left-iterated application in a magma `f`: `iterApp f a 1 = a`,
    `iterApp f a (k+1) = f (iterApp f a k) a`. -/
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

/-- Left-iterated numerals of `g := num z a` agree with `num z (iterApp (value (2^(n+1))) a k)`
    up to `γ z n`. -/
theorem num_sub_agree (z : Self ho) {n a : ℕ} (ha : 0 < a) (haN : a ≤ 2 ^ (n + 1)) :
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

/-- If `value (2^n) a (2^k) = 2^n`, then `num a` pushes `γ k` to at least `γ n`. -/
theorem act_num_gamma_ge_of_value_eq_top (z : Self ho) {n k a : ℕ}
    (ha : 0 < a) (haN : a ≤ 2 ^ n) (hk : k ≤ n)
    (hval : value (2 ^ n) a (2 ^ k) = 2 ^ n) :
    gamma (universeAlgebra ho) z n ≤
      (universeAlgebra ho).act (num (universeAlgebra ho) z a) (gamma (universeAlgebra ho) z k) := by
  by_contra! hlt
  have hmul := table_mul (universeAlgebra ho) z (2 ^ n) hlt a (2 ^ k) ha haN
    (Nat.two_pow_pos k) (pow_le_pow_right₀ (by decide) hk)
  rw [hval] at hmul
  have hcrit := hmul.crit (.inl (by rw [(universeAlgebra ho).crit_app]; exact le_rfl))
  rw [(universeAlgebra ho).crit_app] at hcrit
  exact hlt.ne hcrit

/-- The third-band slice of the stage-`n` atlas: signatures of points `x ≥ γ(n-3)`. -/
def ThirdBandAtlas (z : Self ho) (n : ℕ) : Set (Signature n) :=
  { s : Signature n | ∃ x : Set.Iio o, gamma (universeAlgebra ho) z (n - 3) ≤ x ∧ sig z n x = s }

/-- Stage-`n` sub-algebra scaling condition for `g = num z (2^(n-4))` through `k = 16`. -/
def ShiftMatches4 (n : ℕ) : Prop :=
  ∀ k, 1 ≤ k → k ≤ 16 → iterApp (value (2 ^ (n + 1))) (2 ^ (n - 4)) k = k * 2 ^ (n - 4)

/-- No numeral strictly below `2^(n-4)` is live at `2^(n-3)` in `A_n`. -/
def NoLowLiveEven (n : ℕ) : Prop :=
  ∀ a, 0 < a → a < 2 ^ (n - 4) → value (2 ^ n) a (2 ^ (n - 3)) = 2 ^ n

/-- Purely combinatorial lift of a stage-4 signature `s : Signature 4` to stage `n ≥ 4`,
    placing `s` on multiples of `2^(n-4)` and marking all non-multiples dead. -/
def liftSig4 (n : ℕ) (s : Signature 4) : Signature n :=
  (fun a =>
    if h : (a.val + 1) % 2 ^ (n - 4) = 0 ∧ (a.val + 1) / 2 ^ (n - 4) - 1 < 16 then
      s.1 ⟨(a.val + 1) / 2 ^ (n - 4) - 1, h.2⟩
    else false,
   fun a b =>
    if ha : (a.val + 1) % 2 ^ (n - 4) = 0 ∧ (a.val + 1) / 2 ^ (n - 4) - 1 < 16 then
      if hb : (b.val + 1) % 2 ^ (n - 4) = 0 ∧ (b.val + 1) / 2 ^ (n - 4) - 1 < 16 then
        s.2 ⟨(a.val + 1) / 2 ^ (n - 4) - 1, ha.2⟩ ⟨(b.val + 1) / 2 ^ (n - 4) - 1, hb.2⟩
      else false
    else false)

/-- Purely combinatorial predicate on `Signature 4` detecting `γ g 1 ≤ x`:
    either `x ≥ γ g 4` (`16` dead), or `2` is dead, or `output 16 < output 2`. -/
def isAboveGamma1 (s : Signature 4) : Bool :=
  !s.1 ⟨15, by decide⟩ || !s.1 ⟨1, by decide⟩ || s.2 ⟨15, by decide⟩ ⟨1, by decide⟩

theorem isAboveGamma1_iff (g : Self ho) (x : Set.Iio o) :
    isAboveGamma1 (sig g 4 x) = true ↔ gamma (universeAlgebra ho) g 1 ≤ x := by
  unfold isAboveGamma1 DotRecoverFullOrbitAtlas.sig
  simp only [Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq]
  have h16 : output g 4 ⟨15, by decide⟩ x = (universeAlgebra ho).act (num (universeAlgebra ho) g 16) x := rfl
  have h2 : output g 4 ⟨1, by decide⟩ x = (universeAlgebra ho).act (num (universeAlgebra ho) g 2) x := rfl
  have hc4 : (universeAlgebra ho).crit (num (universeAlgebra ho) g 16) = gamma (universeAlgebra ho) g 4 := rfl
  have hc1 : (universeAlgebra ho).crit (num (universeAlgebra ho) g 2) = gamma (universeAlgebra ho) g 1 := rfl
  have hlt14 : gamma (universeAlgebra ho) g 1 < gamma (universeAlgebra ho) g 4 :=
    strict (universeAlgebra ho) g (by decide)
  constructor
  · intro h
    by_contra! hx1
    have hx4 : x < gamma (universeAlgebra ho) g 4 := hx1.trans hlt14
    have ho16 : output g 4 ⟨15, by decide⟩ x = x := by
      rw [h16]; exact (universeAlgebra ho).crit_fix _ x (by rwa [hc4])
    have ho2 : output g 4 ⟨1, by decide⟩ x = x := by
      rw [h2]; exact (universeAlgebra ho).crit_fix _ x (by rwa [hc1])
    rcases h with (hnot16 | hnot2) | hlt
    · exact hnot16 (by rw [ho16]; exact hx4)
    · exact hnot2 (by rw [ho2]; exact hx4)
    · rw [ho16, ho2] at hlt; exact hlt.1.false
  · intro hx1
    by_cases hx4 : x < gamma (universeAlgebra ho) g 4
    · have ho16 : output g 4 ⟨15, by decide⟩ x = x := by
        rw [h16]; exact (universeAlgebra ho).crit_fix _ x (by rwa [hc4])
      by_cases h2lt : output g 4 ⟨1, by decide⟩ x < gamma (universeAlgebra ho) g 4
      · right
        refine ⟨?_, by rw [ho16]; exact hx4, h2lt⟩
        rw [ho16, h2]
        have hle := ((universeAlgebra ho).act_strictMono (num (universeAlgebra ho) g 2)).le_apply (x := x)
        refine lt_of_le_of_ne hle ?_
        intro heq
        have hfix := (DotRecoverFullOrbitAtlas.fixed_iff (num (universeAlgebra ho) g 2) x).mp heq.symm
        rw [hc1] at hfix
        exact hx1.not_gt hfix
      · left; right; exact h2lt
    · left; left
      intro hlt
      have hle := ((universeAlgebra ho).act_strictMono (num (universeAlgebra ho) g 16)).le_apply (x := x)
      exact hx4 (hle.trans_lt hlt)

/-- Under `ShiftMatches4 n` and dead non-multiples on `[γ(n-3), o)`, every signature on `[γ(n-3), o)`
    is `liftSig4 n (sig (num z (2^(n-4))) 4 x)`. -/
theorem sig_eq_liftSig4_of_shiftMatches4 (z : Self ho) {n : ℕ} (hn : 4 ≤ n)
    (hS : ShiftMatches4 n)
    (hmult : ∀ a, 0 < a → a ≤ 2 ^ n → value (2 ^ n) a (2 ^ (n - 3)) < 2 ^ n →
      ∃ k, 1 ≤ k ∧ k ≤ 16 ∧ a = k * 2 ^ (n - 4))
    {x : Set.Iio o} (hx : gamma (universeAlgebra ho) z (n - 3) ≤ x) :
    sig z n x = liftSig4 n (sig (num (universeAlgebra ho) z (2 ^ (n - 4))) 4 x) := by
  set g := num (universeAlgebra ho) z (2 ^ (n - 4))
  have hu_pos : 0 < 2 ^ (n - 4) := Nat.two_pow_pos _
  have hu_le : 2 ^ (n - 4) ≤ 2 ^ (n + 1) := pow_le_pow_right₀ (by decide) (by omega)
  have h16u : 16 * 2 ^ (n - 4) = 2 ^ n := by
    conv_rhs => rw [show n = (n - 4) + 4 by omega, pow_add]
    ring
  have hag : ∀ k, 1 ≤ k → k ≤ 16 →
      Agree (universeAlgebra ho) (gamma (universeAlgebra ho) z n)
        (num (universeAlgebra ho) g k) (num (universeAlgebra ho) z (k * 2 ^ (n - 4))) := by
    intro k hk1 hk16
    have h := num_sub_agree z hu_pos hu_le k (by omega)
    rwa [hS k hk1 hk16] at h
  have hg4 : gamma (universeAlgebra ho) g 4 = gamma (universeAlgebra ho) z n := by
    have h16 := hag 16 (by decide) (by decide)
    rw [h16u] at h16
    exact h16.crit (.inr le_rfl)
  -- For any letter `a : Letters n`, if `2^(n-4) ∣ a.val + 1`, then `output z n a x` matches `output g 4 k x` below `γ n`.
  have hmatch_live : ∀ (a : Letters n)
      (ha : (a.val + 1) % 2 ^ (n - 4) = 0 ∧ (a.val + 1) / 2 ^ (n - 4) - 1 < 16),
      (output z n a x < gamma (universeAlgebra ho) z n ↔
        output g 4 ⟨(a.val + 1) / 2 ^ (n - 4) - 1, ha.2⟩ x < gamma (universeAlgebra ho) g 4) ∧
      (output z n a x < gamma (universeAlgebra ho) z n →
        output z n a x = output g 4 ⟨(a.val + 1) / 2 ^ (n - 4) - 1, ha.2⟩ x) := by
    intro a ha
    set k := (a.val + 1) / 2 ^ (n - 4)
    have hk_eq : k * 2 ^ (n - 4) = a.val + 1 := by
      have hdiv := Nat.div_add_mod (a.val + 1) (2 ^ (n - 4))
      rw [ha.1, Nat.add_zero, Nat.mul_comm] at hdiv
      exact hdiv
    have hk1 : 1 ≤ k :=
      Nat.pos_of_ne_zero (fun h0 => by rw [h0, Nat.zero_mul] at hk_eq; omega)
    have hk16 : k ≤ 16 :=
      Nat.le_of_mul_le_mul_right (by rw [hk_eq, h16u]; exact a.isLt) hu_pos
    have hksub : k - 1 + 1 = k := by omega
    have hagk := hag k hk1 hk16
    have hout_z : output z n a x = (universeAlgebra ho).act (num (universeAlgebra ho) z (k * 2 ^ (n - 4))) x := by
      unfold output; rw [hk_eq]
    have hout_g : output g 4 ⟨k - 1, ha.2⟩ x = (universeAlgebra ho).act (num (universeAlgebra ho) g k) x := by
      unfold output; simp [hksub]
    constructor
    · constructor
      · intro hlt
        rw [hout_z] at hlt
        have heq := hagk.act x (.inr hlt.le)
        rw [hg4, hout_g, heq]; exact hlt
      · intro hlt
        rw [hg4, hout_g] at hlt
        have heq := hagk.act x (.inl hlt.le)
        rw [hout_z, ← heq]; exact hlt
    · intro hlt
      rw [hout_z] at hlt ⊢
      rw [hout_g]
      exact (hagk.act x (.inr hlt.le)).symm
  -- If `¬ (2^(n-4) ∣ a.val + 1)`, then `a` is dead on `[γ(n-3), o)`.
  have hdead_nonmult : ∀ (a : Letters n),
      ¬ ((a.val + 1) % 2 ^ (n - 4) = 0 ∧ (a.val + 1) / 2 ^ (n - 4) - 1 < 16) →
      ¬ (output z n a x < gamma (universeAlgebra ho) z n) := by
    intro a hnot hlt
    have ha_pos : 0 < a.val + 1 := Nat.succ_pos _
    have ha_le : a.val + 1 ≤ 2 ^ n := a.isLt
    have hval_lt : value (2 ^ n) (a.val + 1) (2 ^ (n - 3)) < 2 ^ n := by
      by_contra! hge
      have hval_eq : value (2 ^ n) (a.val + 1) (2 ^ (n - 3)) = 2 ^ n :=
        le_antisymm (value_range ha_pos ha_le (Nat.two_pow_pos _) (pow_le_pow_right₀ (by decide) (by omega))).2.1 hge
      have hpush := act_num_gamma_ge_of_value_eq_top z ha_pos ha_le (by omega) hval_eq
      have hmono := ((universeAlgebra ho).act_strictMono (num (universeAlgebra ho) z (a.val + 1))).monotone hx
      exact (hpush.trans hmono).not_gt hlt
    obtain ⟨k, hk1, hk16, hk_eq⟩ := hmult (a.val + 1) ha_pos ha_le hval_lt
    apply hnot
    refine ⟨?_, ?_⟩
    · rw [hk_eq, Nat.mul_mod_left]
    · rw [hk_eq, Nat.mul_div_cancel _ hu_pos]; omega
  apply Prod.ext
  · funext a
    unfold DotRecoverFullOrbitAtlas.sig liftSig4
    dsimp only
    split_ifs with ha
    · exact decide_eq_decide.mpr (hmatch_live a ha).1
    · exact decide_eq_false (hdead_nonmult a ha)
  · funext a b
    unfold DotRecoverFullOrbitAtlas.sig liftSig4
    dsimp only
    split_ifs with ha hb
    · obtain ⟨hiff_a, heq_a⟩ := hmatch_live a ha
      obtain ⟨hiff_b, heq_b⟩ := hmatch_live b hb
      refine decide_eq_decide.mpr ?_
      constructor
      · rintro ⟨hlt_ab, hlt_a, hlt_b⟩
        rw [heq_a hlt_a, heq_b hlt_b] at hlt_ab
        exact ⟨hlt_ab, hiff_a.mp hlt_a, hiff_b.mp hlt_b⟩
      · rintro ⟨hlt_ab, hlt_a, hlt_b⟩
        have hlt_a' := hiff_a.mpr hlt_a
        have hlt_b' := hiff_b.mpr hlt_b
        refine ⟨?_, hlt_a', hlt_b'⟩
        rw [heq_a hlt_a', heq_b hlt_b']
        exact hlt_ab
    · exact decide_eq_false (fun h => hdead_nonmult b hb h.2.2)
    · exact decide_eq_false (fun h => hdead_nonmult a ha h.2.1)

/-- Under `ShiftMatches4 n` and dead non-multiples, `ThirdBandAtlas z n` is the image of
    `{ s ∈ Atlas (num z (2^(n-4))) 4 | isAboveGamma1 s = true }` under `liftSig4 n`. -/
theorem thirdBandAtlas_eq_image (z : Self ho) {n : ℕ} (hn : 4 ≤ n)
    (hS : ShiftMatches4 n)
    (hmult : ∀ a, 0 < a → a ≤ 2 ^ n → value (2 ^ n) a (2 ^ (n - 3)) < 2 ^ n →
      ∃ k, 1 ≤ k ∧ k ≤ 16 ∧ a = k * 2 ^ (n - 4)) :
    ThirdBandAtlas z n =
      liftSig4 n '' { s ∈ Atlas (num (universeAlgebra ho) z (2 ^ (n - 4))) 4 | isAboveGamma1 s = true } := by
  set g := num (universeAlgebra ho) z (2 ^ (n - 4))
  have hu_pos : 0 < 2 ^ (n - 4) := Nat.two_pow_pos _
  have hu_le : 2 ^ (n - 4) ≤ 2 ^ (n + 1) := pow_le_pow_right₀ (by decide) (by omega)
  have h2u : 2 * 2 ^ (n - 4) = 2 ^ (n - 3) := by
    rw [show n - 3 = (n - 4) + 1 by omega, pow_succ, Nat.mul_comm]
  have hg1 : gamma (universeAlgebra ho) g 1 = gamma (universeAlgebra ho) z (n - 3) := by
    have h2 := num_sub_agree z hu_pos hu_le 2 (by decide)
    rw [hS 2 (by decide) (by decide), h2u] at h2
    exact h2.crit (.inr (strict (universeAlgebra ho) z (by omega)).le)
  ext s
  constructor
  · rintro ⟨x, hx, rfl⟩
    refine ⟨sig g 4 x, ⟨⟨x, rfl⟩, (isAboveGamma1_iff g x).mpr (hg1 ▸ hx)⟩, ?_⟩
    exact (sig_eq_liftSig4_of_shiftMatches4 z hn hS hmult hx).symm
  · rintro ⟨t, ⟨⟨x, rfl⟩, ht⟩, rfl⟩
    have hx : gamma (universeAlgebra ho) z (n - 3) ≤ x := hg1 ▸ (isAboveGamma1_iff g x).mp ht
    exact ⟨x, hx, sig_eq_liftSig4_of_shiftMatches4 z hn hS hmult hx⟩

/-- **All-`n` `ShiftMatches4` Third-Band Atlas Invariance**:
    For every `n ≥ 4` satisfying `ShiftMatches4 n` and dead non-multiples at `2^(n-3)`,
    `ThirdBandAtlas z n = ThirdBandAtlas z' n` for all limit ranks `o, o'` and all strong movers `z, z'`. -/
theorem thirdBandAtlas_eq_of_shiftMatches4 (z : Self ho) (z' : Self ho') {n : ℕ} (hn : 4 ≤ n)
    (hS : ShiftMatches4 n)
    (hmult : ∀ a, 0 < a → a ≤ 2 ^ n → value (2 ^ n) a (2 ^ (n - 3)) < 2 ^ n →
      ∃ k, 1 ≤ k ∧ k ≤ 16 ∧ a = k * 2 ^ (n - 4)) :
    ThirdBandAtlas z n = ThirdBandAtlas z' n := by
  rw [thirdBandAtlas_eq_image z hn hS hmult, thirdBandAtlas_eq_image z' hn hS hmult]
  have h4 := GeminiRecoverAtlasBridge.atlas_eq_through_five
    (num (universeAlgebra ho) z (2 ^ (n - 4)))
    (num (universeAlgebra ho') z' (2 ^ (n - 4)))
    (by decide : 4 ≤ 5)
  rw [h4]

theorem separating_lt_gamma_sub_three_of_shiftMatches4 (z : Self ho) (z' : Self ho')
    {n : ℕ} (hn : 4 ≤ n) (hS : ShiftMatches4 n)
    (hmult : ∀ a, 0 < a → a ≤ 2 ^ n → value (2 ^ n) a (2 ^ (n - 3)) < 2 ^ n →
      ∃ k, 1 ≤ k ∧ k ≤ 16 ∧ a = k * 2 ^ (n - 4))
    {x : Set.Iio o} (hx : sig z n x ∉ Atlas z' n) :
    x < gamma (universeAlgebra ho) z (n - 3) := by
  by_contra! hge
  have hmem : sig z n x ∈ ThirdBandAtlas z n := ⟨x, hge, rfl⟩
  rw [thirdBandAtlas_eq_of_shiftMatches4 z z' hn hS hmult] at hmem
  obtain ⟨y, _, hy⟩ := hmem
  exact hx ⟨y, hy⟩

/-- **All-Even-`n` Third-Band Atlas Invariance**:
    For every even `n ≥ 4` satisfying `ShiftMatches4 n` and `NoLowLiveEven n`,
    `ThirdBandAtlas z n = ThirdBandAtlas z' n` unconditionally across all limit ranks and strong movers. -/
theorem thirdBandAtlas_eq_even_of_shiftMatches4_and_no_low (z : Self ho) (z' : Self ho')
    {n : ℕ} (hn : 4 ≤ n) (heven : Even n) (hS : ShiftMatches4 n) (hlow : NoLowLiveEven n) :
    ThirdBandAtlas z n = ThirdBandAtlas z' n := by
  refine thirdBandAtlas_eq_of_shiftMatches4 z z' hn hS ?_
  intro a ha haN hlive
  by_cases hge : 2 ^ (n - 4) ≤ a
  · obtain ⟨k, hk1, hk16, heq, _⟩ := live_at_sub_three_even_subset hn heven hge haN hlive
    exact ⟨k, hk1, hk16, heq⟩
  · exfalso
    have hdead := hlow a ha (by omega)
    omega

theorem separating_lt_gamma_sub_three_even (z : Self ho) (z' : Self ho')
    {n : ℕ} (hn : 4 ≤ n) (heven : Even n) (hS : ShiftMatches4 n) (hlow : NoLowLiveEven n)
    {x : Set.Iio o} (hx : sig z n x ∉ Atlas z' n) :
    x < gamma (universeAlgebra ho) z (n - 3) := by
  by_contra! hge
  have hmem : sig z n x ∈ ThirdBandAtlas z n := ⟨x, hge, rfl⟩
  rw [thirdBandAtlas_eq_even_of_shiftMatches4_and_no_low z z' hn heven hS hlow] at hmem
  obtain ⟨y, _, hy⟩ := hmem
  exact hx ⟨y, hy⟩

end ThirdBandShiftMatches4

/-! ## Section 3. Pure Kernel Verification of `A_8` (`N = 256`) and `A_9` (`a ≥ 16`, `N = 512`) -/

section KernelVerifyEight

private inductive BTree (α : Type)
  | leaf (v : α)
  | node (l r : BTree α)

private def BTree.get {α : Type} : BTree α → ℕ → α
  | .leaf v, _ => v
  | .node l r, idx => if idx % 2 = 0 then l.get (idx / 2) else r.get (idx / 2)

private def a8Tree : BTree (ℕ × BTree ℕ) :=
  (.node (.node (.node (.node (.node (.node (.node (.node (.leaf (0, .leaf 0)) (.leaf (128, (.node (.node (.node (.node (.node (.node (.node (.leaf 129) (.leaf 193)) (.node (.leaf 161) (.leaf 225))) (.node (.node (.leaf 145) (.leaf 209)) (.node (.leaf 177) (.leaf 241)))) (.node (.node (.node (.leaf 137) (.leaf 201)) (.node (.leaf 169) (.leaf 233))) (.node (.node (.leaf 153) (.leaf 217)) (.node (.leaf 185) (.leaf 249))))) (.node (.node (.node (.node (.leaf 133) (.leaf 197)) (.node (.leaf 165) (.leaf 229))) (.node (.node (.leaf 149) (.leaf 213)) (.node (.leaf 181) (.leaf 245)))) (.node (.node (.node (.leaf 141) (.leaf 205)) (.node (.leaf 173) (.leaf 237))) (.node (.node (.leaf 157) (.leaf 221)) (.node (.leaf 189) (.leaf 253)))))) (.node (.node (.node (.node (.node (.leaf 131) (.leaf 195)) (.node (.leaf 163) (.leaf 227))) (.node (.node (.leaf 147) (.leaf 211)) (.node (.leaf 179) (.leaf 243)))) (.node (.node (.node (.leaf 139) (.leaf 203)) (.node (.leaf 171) (.leaf 235))) (.node (.node (.leaf 155) (.leaf 219)) (.node (.leaf 187) (.leaf 251))))) (.node (.node (.node (.node (.leaf 135) (.leaf 199)) (.node (.leaf 167) (.leaf 231))) (.node (.node (.leaf 151) (.leaf 215)) (.node (.leaf 183) (.leaf 247)))) (.node (.node (.node (.leaf 143) (.leaf 207)) (.node (.leaf 175) (.leaf 239))) (.node (.node (.leaf 159) (.leaf 223)) (.node (.leaf 191) (.leaf 255))))))) (.node (.node (.node (.node (.node (.node (.leaf 130) (.leaf 194)) (.node (.leaf 162) (.leaf 226))) (.node (.node (.leaf 146) (.leaf 210)) (.node (.leaf 178) (.leaf 242)))) (.node (.node (.node (.leaf 138) (.leaf 202)) (.node (.leaf 170) (.leaf 234))) (.node (.node (.leaf 154) (.leaf 218)) (.node (.leaf 186) (.leaf 250))))) (.node (.node (.node (.node (.leaf 134) (.leaf 198)) (.node (.leaf 166) (.leaf 230))) (.node (.node (.leaf 150) (.leaf 214)) (.node (.leaf 182) (.leaf 246)))) (.node (.node (.node (.leaf 142) (.leaf 206)) (.node (.leaf 174) (.leaf 238))) (.node (.node (.leaf 158) (.leaf 222)) (.node (.leaf 190) (.leaf 254)))))) (.node (.node (.node (.node (.node (.leaf 132) (.leaf 196)) (.node (.leaf 164) (.leaf 228))) (.node (.node (.leaf 148) (.leaf 212)) (.node (.leaf 180) (.leaf 244)))) (.node (.node (.node (.leaf 140) (.leaf 204)) (.node (.leaf 172) (.leaf 236))) (.node (.node (.leaf 156) (.leaf 220)) (.node (.leaf 188) (.leaf 252))))) (.node (.node (.node (.node (.leaf 136) (.leaf 200)) (.node (.leaf 168) (.leaf 232))) (.node (.node (.leaf 152) (.leaf 216)) (.node (.leaf 184) (.leaf 248)))) (.node (.node (.node (.leaf 144) (.leaf 208)) (.node (.leaf 176) (.leaf 240))) (.node (.node (.leaf 160) (.leaf 224)) (.node (.leaf 192) (.leaf 256))))))))))) (.node (.leaf (128, (.node (.node (.node (.node (.node (.node (.node (.leaf 65) (.leaf 193)) (.node (.leaf 97) (.leaf 225))) (.node (.node (.leaf 81) (.leaf 209)) (.node (.leaf 113) (.leaf 241)))) (.node (.node (.node (.leaf 73) (.leaf 201)) (.node (.leaf 105) (.leaf 233))) (.node (.node (.leaf 89) (.leaf 217)) (.node (.leaf 121) (.leaf 249))))) (.node (.node (.node (.node (.leaf 69) (.leaf 197)) (.node (.leaf 101) (.leaf 229))) (.node (.node (.leaf 85) (.leaf 213)) (.node (.leaf 117) (.leaf 245)))) (.node (.node (.node (.leaf 77) (.leaf 205)) (.node (.leaf 109) (.leaf 237))) (.node (.node (.leaf 93) (.leaf 221)) (.node (.leaf 125) (.leaf 253)))))) (.node (.node (.node (.node (.node (.leaf 67) (.leaf 195)) (.node (.leaf 99) (.leaf 227))) (.node (.node (.leaf 83) (.leaf 211)) (.node (.leaf 115) (.leaf 243)))) (.node (.node (.node (.leaf 75) (.leaf 203)) (.node (.leaf 107) (.leaf 235))) (.node (.node (.leaf 91) (.leaf 219)) (.node (.leaf 123) (.leaf 251))))) (.node (.node (.node (.node (.leaf 71) (.leaf 199)) (.node (.leaf 103) (.leaf 231))) (.node (.node (.leaf 87) (.leaf 215)) (.node (.leaf 119) (.leaf 247)))) (.node (.node (.node (.leaf 79) (.leaf 207)) (.node (.leaf 111) (.leaf 239))) (.node (.node (.leaf 95) (.leaf 223)) (.node (.leaf 127) (.leaf 255))))))) (.node (.node (.node (.node (.node (.node (.leaf 66) (.leaf 194)) (.node (.leaf 98) (.leaf 226))) (.node (.node (.leaf 82) (.leaf 210)) (.node (.leaf 114) (.leaf 242)))) (.node (.node (.node (.leaf 74) (.leaf 202)) (.node (.leaf 106) (.leaf 234))) (.node (.node (.leaf 90) (.leaf 218)) (.node (.leaf 122) (.leaf 250))))) (.node (.node (.node (.node (.leaf 70) (.leaf 198)) (.node (.leaf 102) (.leaf 230))) (.node (.node (.leaf 86) (.leaf 214)) (.node (.leaf 118) (.leaf 246)))) (.node (.node (.node (.leaf 78) (.leaf 206)) (.node (.leaf 110) (.leaf 238))) (.node (.node (.leaf 94) (.leaf 222)) (.node (.leaf 126) (.leaf 254)))))) (.node (.node (.node (.node (.node (.leaf 68) (.leaf 196)) (.node (.leaf 100) (.leaf 228))) (.node (.node (.leaf 84) (.leaf 212)) (.node (.leaf 116) (.leaf 244)))) (.node (.node (.node (.leaf 76) (.leaf 204)) (.node (.leaf 108) (.leaf 236))) (.node (.node (.leaf 92) (.leaf 220)) (.node (.leaf 124) (.leaf 252))))) (.node (.node (.node (.node (.leaf 72) (.leaf 200)) (.node (.leaf 104) (.leaf 232))) (.node (.node (.leaf 88) (.leaf 216)) (.node (.leaf 120) (.leaf 248)))) (.node (.node (.node (.leaf 80) (.leaf 208)) (.node (.leaf 112) (.leaf 240))) (.node (.node (.leaf 96) (.leaf 224)) (.node (.leaf 128) (.leaf 256)))))))))) (.leaf (64, (.node (.node (.node (.node (.node (.node (.leaf 193) (.leaf 225)) (.node (.leaf 209) (.leaf 241))) (.node (.node (.leaf 201) (.leaf 233)) (.node (.leaf 217) (.leaf 249)))) (.node (.node (.node (.leaf 197) (.leaf 229)) (.node (.leaf 213) (.leaf 245))) (.node (.node (.leaf 205) (.leaf 237)) (.node (.leaf 221) (.leaf 253))))) (.node (.node (.node (.node (.leaf 195) (.leaf 227)) (.node (.leaf 211) (.leaf 243))) (.node (.node (.leaf 203) (.leaf 235)) (.node (.leaf 219) (.leaf 251)))) (.node (.node (.node (.leaf 199) (.leaf 231)) (.node (.leaf 215) (.leaf 247))) (.node (.node (.leaf 207) (.leaf 239)) (.node (.leaf 223) (.leaf 255)))))) (.node (.node (.node (.node (.node (.leaf 194) (.leaf 226)) (.node (.leaf 210) (.leaf 242))) (.node (.node (.leaf 202) (.leaf 234)) (.node (.leaf 218) (.leaf 250)))) (.node (.node (.node (.leaf 198) (.leaf 230)) (.node (.leaf 214) (.leaf 246))) (.node (.node (.leaf 206) (.leaf 238)) (.node (.leaf 222) (.leaf 254))))) (.node (.node (.node (.node (.leaf 196) (.leaf 228)) (.node (.leaf 212) (.leaf 244))) (.node (.node (.leaf 204) (.leaf 236)) (.node (.leaf 220) (.leaf 252)))) (.node (.node (.node (.leaf 200) (.leaf 232)) (.node (.leaf 216) (.leaf 248))) (.node (.node (.leaf 208) (.leaf 240)) (.node (.leaf 224) (.leaf 256))))))))))) (.node (.node (.leaf (64, (.node (.node (.node (.node (.node (.node (.leaf 33) (.leaf 225)) (.node (.leaf 177) (.leaf 241))) (.node (.node (.leaf 41) (.leaf 233)) (.node (.leaf 185) (.leaf 249)))) (.node (.node (.node (.leaf 37) (.leaf 229)) (.node (.leaf 181) (.leaf 245))) (.node (.node (.leaf 45) (.leaf 237)) (.node (.leaf 189) (.leaf 253))))) (.node (.node (.node (.node (.leaf 35) (.leaf 227)) (.node (.leaf 179) (.leaf 243))) (.node (.node (.leaf 43) (.leaf 235)) (.node (.leaf 187) (.leaf 251)))) (.node (.node (.node (.leaf 39) (.leaf 231)) (.node (.leaf 183) (.leaf 247))) (.node (.node (.leaf 47) (.leaf 239)) (.node (.leaf 191) (.leaf 255)))))) (.node (.node (.node (.node (.node (.leaf 34) (.leaf 226)) (.node (.leaf 178) (.leaf 242))) (.node (.node (.leaf 42) (.leaf 234)) (.node (.leaf 186) (.leaf 250)))) (.node (.node (.node (.leaf 38) (.leaf 230)) (.node (.leaf 182) (.leaf 246))) (.node (.node (.leaf 46) (.leaf 238)) (.node (.leaf 190) (.leaf 254))))) (.node (.node (.node (.node (.leaf 36) (.leaf 228)) (.node (.leaf 180) (.leaf 244))) (.node (.node (.leaf 44) (.leaf 236)) (.node (.leaf 188) (.leaf 252)))) (.node (.node (.node (.leaf 40) (.leaf 232)) (.node (.leaf 184) (.leaf 248))) (.node (.node (.leaf 48) (.leaf 240)) (.node (.leaf 192) (.leaf 256))))))))) (.leaf (64, (.node (.node (.node (.node (.node (.node (.leaf 161) (.leaf 225)) (.node (.leaf 177) (.leaf 241))) (.node (.node (.leaf 169) (.leaf 233)) (.node (.leaf 185) (.leaf 249)))) (.node (.node (.node (.leaf 165) (.leaf 229)) (.node (.leaf 181) (.leaf 245))) (.node (.node (.leaf 173) (.leaf 237)) (.node (.leaf 189) (.leaf 253))))) (.node (.node (.node (.node (.leaf 163) (.leaf 227)) (.node (.leaf 179) (.leaf 243))) (.node (.node (.leaf 171) (.leaf 235)) (.node (.leaf 187) (.leaf 251)))) (.node (.node (.node (.leaf 167) (.leaf 231)) (.node (.leaf 183) (.leaf 247))) (.node (.node (.leaf 175) (.leaf 239)) (.node (.leaf 191) (.leaf 255)))))) (.node (.node (.node (.node (.node (.leaf 162) (.leaf 226)) (.node (.leaf 178) (.leaf 242))) (.node (.node (.leaf 170) (.leaf 234)) (.node (.leaf 186) (.leaf 250)))) (.node (.node (.node (.leaf 166) (.leaf 230)) (.node (.leaf 182) (.leaf 246))) (.node (.node (.leaf 174) (.leaf 238)) (.node (.leaf 190) (.leaf 254))))) (.node (.node (.node (.node (.leaf 164) (.leaf 228)) (.node (.leaf 180) (.leaf 244))) (.node (.node (.leaf 172) (.leaf 236)) (.node (.leaf 188) (.leaf 252)))) (.node (.node (.node (.leaf 168) (.leaf 232)) (.node (.leaf 184) (.leaf 248))) (.node (.node (.leaf 176) (.leaf 240)) (.node (.leaf 192) (.leaf 256)))))))))) (.node (.leaf (64, (.node (.node (.node (.node (.node (.node (.leaf 97) (.leaf 225)) (.node (.leaf 113) (.leaf 241))) (.node (.node (.leaf 105) (.leaf 233)) (.node (.leaf 121) (.leaf 249)))) (.node (.node (.node (.leaf 101) (.leaf 229)) (.node (.leaf 117) (.leaf 245))) (.node (.node (.leaf 109) (.leaf 237)) (.node (.leaf 125) (.leaf 253))))) (.node (.node (.node (.node (.leaf 99) (.leaf 227)) (.node (.leaf 115) (.leaf 243))) (.node (.node (.leaf 107) (.leaf 235)) (.node (.leaf 123) (.leaf 251)))) (.node (.node (.node (.leaf 103) (.leaf 231)) (.node (.leaf 119) (.leaf 247))) (.node (.node (.leaf 111) (.leaf 239)) (.node (.leaf 127) (.leaf 255)))))) (.node (.node (.node (.node (.node (.leaf 98) (.leaf 226)) (.node (.leaf 114) (.leaf 242))) (.node (.node (.leaf 106) (.leaf 234)) (.node (.leaf 122) (.leaf 250)))) (.node (.node (.node (.leaf 102) (.leaf 230)) (.node (.leaf 118) (.leaf 246))) (.node (.node (.leaf 110) (.leaf 238)) (.node (.leaf 126) (.leaf 254))))) (.node (.node (.node (.node (.leaf 100) (.leaf 228)) (.node (.leaf 116) (.leaf 244))) (.node (.node (.leaf 108) (.leaf 236)) (.node (.leaf 124) (.leaf 252)))) (.node (.node (.node (.leaf 104) (.leaf 232)) (.node (.leaf 120) (.leaf 248))) (.node (.node (.leaf 112) (.leaf 240)) (.node (.leaf 128) (.leaf 256))))))))) (.leaf (32, (.node (.node (.node (.node (.node (.leaf 225) (.leaf 241)) (.node (.leaf 233) (.leaf 249))) (.node (.node (.leaf 229) (.leaf 245)) (.node (.leaf 237) (.leaf 253)))) (.node (.node (.node (.leaf 227) (.leaf 243)) (.node (.leaf 235) (.leaf 251))) (.node (.node (.leaf 231) (.leaf 247)) (.node (.leaf 239) (.leaf 255))))) (.node (.node (.node (.node (.leaf 226) (.leaf 242)) (.node (.leaf 234) (.leaf 250))) (.node (.node (.leaf 230) (.leaf 246)) (.node (.leaf 238) (.leaf 254)))) (.node (.node (.node (.leaf 228) (.leaf 244)) (.node (.leaf 236) (.leaf 252))) (.node (.node (.leaf 232) (.leaf 248)) (.node (.leaf 240) (.leaf 256))))))))))) (.node (.node (.node (.leaf (64, (.node (.node (.node (.node (.node (.node (.leaf 17) (.leaf 209)) (.node (.leaf 177) (.leaf 241))) (.node (.node (.leaf 25) (.leaf 217)) (.node (.leaf 185) (.leaf 249)))) (.node (.node (.node (.leaf 21) (.leaf 213)) (.node (.leaf 181) (.leaf 245))) (.node (.node (.leaf 29) (.leaf 221)) (.node (.leaf 189) (.leaf 253))))) (.node (.node (.node (.node (.leaf 19) (.leaf 211)) (.node (.leaf 179) (.leaf 243))) (.node (.node (.leaf 27) (.leaf 219)) (.node (.leaf 187) (.leaf 251)))) (.node (.node (.node (.leaf 23) (.leaf 215)) (.node (.leaf 183) (.leaf 247))) (.node (.node (.leaf 31) (.leaf 223)) (.node (.leaf 191) (.leaf 255)))))) (.node (.node (.node (.node (.node (.leaf 18) (.leaf 210)) (.node (.leaf 178) (.leaf 242))) (.node (.node (.leaf 26) (.leaf 218)) (.node (.leaf 186) (.leaf 250)))) (.node (.node (.node (.leaf 22) (.leaf 214)) (.node (.leaf 182) (.leaf 246))) (.node (.node (.leaf 30) (.leaf 222)) (.node (.leaf 190) (.leaf 254))))) (.node (.node (.node (.node (.leaf 20) (.leaf 212)) (.node (.leaf 180) (.leaf 244))) (.node (.node (.leaf 28) (.leaf 220)) (.node (.leaf 188) (.leaf 252)))) (.node (.node (.node (.leaf 24) (.leaf 216)) (.node (.leaf 184) (.leaf 248))) (.node (.node (.leaf 32) (.leaf 224)) (.node (.leaf 192) (.leaf 256))))))))) (.leaf (64, (.node (.node (.node (.node (.node (.node (.leaf 145) (.leaf 209)) (.node (.leaf 177) (.leaf 241))) (.node (.node (.leaf 153) (.leaf 217)) (.node (.leaf 185) (.leaf 249)))) (.node (.node (.node (.leaf 149) (.leaf 213)) (.node (.leaf 181) (.leaf 245))) (.node (.node (.leaf 157) (.leaf 221)) (.node (.leaf 189) (.leaf 253))))) (.node (.node (.node (.node (.leaf 147) (.leaf 211)) (.node (.leaf 179) (.leaf 243))) (.node (.node (.leaf 155) (.leaf 219)) (.node (.leaf 187) (.leaf 251)))) (.node (.node (.node (.leaf 151) (.leaf 215)) (.node (.leaf 183) (.leaf 247))) (.node (.node (.leaf 159) (.leaf 223)) (.node (.leaf 191) (.leaf 255)))))) (.node (.node (.node (.node (.node (.leaf 146) (.leaf 210)) (.node (.leaf 178) (.leaf 242))) (.node (.node (.leaf 154) (.leaf 218)) (.node (.leaf 186) (.leaf 250)))) (.node (.node (.node (.leaf 150) (.leaf 214)) (.node (.leaf 182) (.leaf 246))) (.node (.node (.leaf 158) (.leaf 222)) (.node (.leaf 190) (.leaf 254))))) (.node (.node (.node (.node (.leaf 148) (.leaf 212)) (.node (.leaf 180) (.leaf 244))) (.node (.node (.leaf 156) (.leaf 220)) (.node (.leaf 188) (.leaf 252)))) (.node (.node (.node (.leaf 152) (.leaf 216)) (.node (.leaf 184) (.leaf 248))) (.node (.node (.leaf 160) (.leaf 224)) (.node (.leaf 192) (.leaf 256)))))))))) (.node (.leaf (64, (.node (.node (.node (.node (.node (.node (.leaf 81) (.leaf 209)) (.node (.leaf 113) (.leaf 241))) (.node (.node (.leaf 89) (.leaf 217)) (.node (.leaf 121) (.leaf 249)))) (.node (.node (.node (.leaf 85) (.leaf 213)) (.node (.leaf 117) (.leaf 245))) (.node (.node (.leaf 93) (.leaf 221)) (.node (.leaf 125) (.leaf 253))))) (.node (.node (.node (.node (.leaf 83) (.leaf 211)) (.node (.leaf 115) (.leaf 243))) (.node (.node (.leaf 91) (.leaf 219)) (.node (.leaf 123) (.leaf 251)))) (.node (.node (.node (.leaf 87) (.leaf 215)) (.node (.leaf 119) (.leaf 247))) (.node (.node (.leaf 95) (.leaf 223)) (.node (.leaf 127) (.leaf 255)))))) (.node (.node (.node (.node (.node (.leaf 82) (.leaf 210)) (.node (.leaf 114) (.leaf 242))) (.node (.node (.leaf 90) (.leaf 218)) (.node (.leaf 122) (.leaf 250)))) (.node (.node (.node (.leaf 86) (.leaf 214)) (.node (.leaf 118) (.leaf 246))) (.node (.node (.leaf 94) (.leaf 222)) (.node (.leaf 126) (.leaf 254))))) (.node (.node (.node (.node (.leaf 84) (.leaf 212)) (.node (.leaf 116) (.leaf 244))) (.node (.node (.leaf 92) (.leaf 220)) (.node (.leaf 124) (.leaf 252)))) (.node (.node (.node (.leaf 88) (.leaf 216)) (.node (.leaf 120) (.leaf 248))) (.node (.node (.leaf 96) (.leaf 224)) (.node (.leaf 128) (.leaf 256))))))))) (.leaf (32, (.node (.node (.node (.node (.node (.leaf 209) (.leaf 241)) (.node (.leaf 217) (.leaf 249))) (.node (.node (.leaf 213) (.leaf 245)) (.node (.leaf 221) (.leaf 253)))) (.node (.node (.node (.leaf 211) (.leaf 243)) (.node (.leaf 219) (.leaf 251))) (.node (.node (.leaf 215) (.leaf 247)) (.node (.leaf 223) (.leaf 255))))) (.node (.node (.node (.node (.leaf 210) (.leaf 242)) (.node (.leaf 218) (.leaf 250))) (.node (.node (.leaf 214) (.leaf 246)) (.node (.leaf 222) (.leaf 254)))) (.node (.node (.node (.leaf 212) (.leaf 244)) (.node (.leaf 220) (.leaf 252))) (.node (.node (.leaf 216) (.leaf 248)) (.node (.leaf 224) (.leaf 256)))))))))) (.node (.node (.leaf (64, (.node (.node (.node (.node (.node (.node (.leaf 49) (.leaf 177)) (.node (.leaf 113) (.leaf 241))) (.node (.node (.leaf 57) (.leaf 185)) (.node (.leaf 121) (.leaf 249)))) (.node (.node (.node (.leaf 53) (.leaf 181)) (.node (.leaf 117) (.leaf 245))) (.node (.node (.leaf 61) (.leaf 189)) (.node (.leaf 125) (.leaf 253))))) (.node (.node (.node (.node (.leaf 51) (.leaf 179)) (.node (.leaf 115) (.leaf 243))) (.node (.node (.leaf 59) (.leaf 187)) (.node (.leaf 123) (.leaf 251)))) (.node (.node (.node (.leaf 55) (.leaf 183)) (.node (.leaf 119) (.leaf 247))) (.node (.node (.leaf 63) (.leaf 191)) (.node (.leaf 127) (.leaf 255)))))) (.node (.node (.node (.node (.node (.leaf 50) (.leaf 178)) (.node (.leaf 114) (.leaf 242))) (.node (.node (.leaf 58) (.leaf 186)) (.node (.leaf 122) (.leaf 250)))) (.node (.node (.node (.leaf 54) (.leaf 182)) (.node (.leaf 118) (.leaf 246))) (.node (.node (.leaf 62) (.leaf 190)) (.node (.leaf 126) (.leaf 254))))) (.node (.node (.node (.node (.leaf 52) (.leaf 180)) (.node (.leaf 116) (.leaf 244))) (.node (.node (.leaf 60) (.leaf 188)) (.node (.leaf 124) (.leaf 252)))) (.node (.node (.node (.leaf 56) (.leaf 184)) (.node (.leaf 120) (.leaf 248))) (.node (.node (.leaf 64) (.leaf 192)) (.node (.leaf 128) (.leaf 256))))))))) (.leaf (32, (.node (.node (.node (.node (.node (.leaf 177) (.leaf 241)) (.node (.leaf 185) (.leaf 249))) (.node (.node (.leaf 181) (.leaf 245)) (.node (.leaf 189) (.leaf 253)))) (.node (.node (.node (.leaf 179) (.leaf 243)) (.node (.leaf 187) (.leaf 251))) (.node (.node (.leaf 183) (.leaf 247)) (.node (.leaf 191) (.leaf 255))))) (.node (.node (.node (.node (.leaf 178) (.leaf 242)) (.node (.leaf 186) (.leaf 250))) (.node (.node (.leaf 182) (.leaf 246)) (.node (.leaf 190) (.leaf 254)))) (.node (.node (.node (.leaf 180) (.leaf 244)) (.node (.leaf 188) (.leaf 252))) (.node (.node (.leaf 184) (.leaf 248)) (.node (.leaf 192) (.leaf 256))))))))) (.node (.leaf (32, (.node (.node (.node (.node (.node (.leaf 113) (.leaf 241)) (.node (.leaf 121) (.leaf 249))) (.node (.node (.leaf 117) (.leaf 245)) (.node (.leaf 125) (.leaf 253)))) (.node (.node (.node (.leaf 115) (.leaf 243)) (.node (.leaf 123) (.leaf 251))) (.node (.node (.leaf 119) (.leaf 247)) (.node (.leaf 127) (.leaf 255))))) (.node (.node (.node (.node (.leaf 114) (.leaf 242)) (.node (.leaf 122) (.leaf 250))) (.node (.node (.leaf 118) (.leaf 246)) (.node (.leaf 126) (.leaf 254)))) (.node (.node (.node (.leaf 116) (.leaf 244)) (.node (.leaf 124) (.leaf 252))) (.node (.node (.leaf 120) (.leaf 248)) (.node (.leaf 128) (.leaf 256)))))))) (.leaf (16, (.node (.node (.node (.node (.leaf 241) (.leaf 249)) (.node (.leaf 245) (.leaf 253))) (.node (.node (.leaf 243) (.leaf 251)) (.node (.leaf 247) (.leaf 255)))) (.node (.node (.node (.leaf 242) (.leaf 250)) (.node (.leaf 246) (.leaf 254))) (.node (.node (.leaf 244) (.leaf 252)) (.node (.leaf 248) (.leaf 256))))))))))) (.node (.node (.node (.node (.leaf (16, (.node (.node (.node (.node (.leaf 9) (.leaf 249)) (.node (.leaf 237) (.leaf 253))) (.node (.node (.leaf 11) (.leaf 251)) (.node (.leaf 239) (.leaf 255)))) (.node (.node (.node (.leaf 10) (.leaf 250)) (.node (.leaf 238) (.leaf 254))) (.node (.node (.leaf 12) (.leaf 252)) (.node (.leaf 240) (.leaf 256))))))) (.leaf (16, (.node (.node (.node (.node (.leaf 137) (.leaf 249)) (.node (.leaf 237) (.leaf 253))) (.node (.node (.leaf 139) (.leaf 251)) (.node (.leaf 239) (.leaf 255)))) (.node (.node (.node (.leaf 138) (.leaf 250)) (.node (.leaf 238) (.leaf 254))) (.node (.node (.leaf 140) (.leaf 252)) (.node (.leaf 240) (.leaf 256)))))))) (.node (.leaf (16, (.node (.node (.node (.node (.leaf 73) (.leaf 249)) (.node (.leaf 237) (.leaf 253))) (.node (.node (.leaf 75) (.leaf 251)) (.node (.leaf 239) (.leaf 255)))) (.node (.node (.node (.leaf 74) (.leaf 250)) (.node (.leaf 238) (.leaf 254))) (.node (.node (.leaf 76) (.leaf 252)) (.node (.leaf 240) (.leaf 256))))))) (.leaf (16, (.node (.node (.node (.node (.leaf 201) (.leaf 249)) (.node (.leaf 237) (.leaf 253))) (.node (.node (.leaf 203) (.leaf 251)) (.node (.leaf 239) (.leaf 255)))) (.node (.node (.node (.leaf 202) (.leaf 250)) (.node (.leaf 238) (.leaf 254))) (.node (.node (.leaf 204) (.leaf 252)) (.node (.leaf 240) (.leaf 256))))))))) (.node (.node (.leaf (16, (.node (.node (.node (.node (.leaf 41) (.leaf 249)) (.node (.leaf 237) (.leaf 253))) (.node (.node (.leaf 43) (.leaf 251)) (.node (.leaf 239) (.leaf 255)))) (.node (.node (.node (.leaf 42) (.leaf 250)) (.node (.leaf 238) (.leaf 254))) (.node (.node (.leaf 44) (.leaf 252)) (.node (.leaf 240) (.leaf 256))))))) (.leaf (16, (.node (.node (.node (.node (.leaf 169) (.leaf 249)) (.node (.leaf 237) (.leaf 253))) (.node (.node (.leaf 171) (.leaf 251)) (.node (.leaf 239) (.leaf 255)))) (.node (.node (.node (.leaf 170) (.leaf 250)) (.node (.leaf 238) (.leaf 254))) (.node (.node (.leaf 172) (.leaf 252)) (.node (.leaf 240) (.leaf 256)))))))) (.node (.leaf (16, (.node (.node (.node (.node (.leaf 105) (.leaf 249)) (.node (.leaf 237) (.leaf 253))) (.node (.node (.leaf 107) (.leaf 251)) (.node (.leaf 239) (.leaf 255)))) (.node (.node (.node (.leaf 106) (.leaf 250)) (.node (.leaf 238) (.leaf 254))) (.node (.node (.leaf 108) (.leaf 252)) (.node (.leaf 240) (.leaf 256))))))) (.leaf (16, (.node (.node (.node (.node (.leaf 233) (.leaf 249)) (.node (.leaf 237) (.leaf 253))) (.node (.node (.leaf 235) (.leaf 251)) (.node (.leaf 239) (.leaf 255)))) (.node (.node (.node (.leaf 234) (.leaf 250)) (.node (.leaf 238) (.leaf 254))) (.node (.node (.leaf 236) (.leaf 252)) (.node (.leaf 240) (.leaf 256)))))))))) (.node (.node (.node (.leaf (16, (.node (.node (.node (.node (.leaf 25) (.leaf 249)) (.node (.leaf 221) (.leaf 253))) (.node (.node (.leaf 27) (.leaf 251)) (.node (.leaf 223) (.leaf 255)))) (.node (.node (.node (.leaf 26) (.leaf 250)) (.node (.leaf 222) (.leaf 254))) (.node (.node (.leaf 28) (.leaf 252)) (.node (.leaf 224) (.leaf 256))))))) (.leaf (16, (.node (.node (.node (.node (.leaf 153) (.leaf 249)) (.node (.leaf 221) (.leaf 253))) (.node (.node (.leaf 155) (.leaf 251)) (.node (.leaf 223) (.leaf 255)))) (.node (.node (.node (.leaf 154) (.leaf 250)) (.node (.leaf 222) (.leaf 254))) (.node (.node (.leaf 156) (.leaf 252)) (.node (.leaf 224) (.leaf 256)))))))) (.node (.leaf (16, (.node (.node (.node (.node (.leaf 89) (.leaf 249)) (.node (.leaf 221) (.leaf 253))) (.node (.node (.leaf 91) (.leaf 251)) (.node (.leaf 223) (.leaf 255)))) (.node (.node (.node (.leaf 90) (.leaf 250)) (.node (.leaf 222) (.leaf 254))) (.node (.node (.leaf 92) (.leaf 252)) (.node (.leaf 224) (.leaf 256))))))) (.leaf (16, (.node (.node (.node (.node (.leaf 217) (.leaf 249)) (.node (.leaf 221) (.leaf 253))) (.node (.node (.leaf 219) (.leaf 251)) (.node (.leaf 223) (.leaf 255)))) (.node (.node (.node (.leaf 218) (.leaf 250)) (.node (.leaf 222) (.leaf 254))) (.node (.node (.leaf 220) (.leaf 252)) (.node (.leaf 224) (.leaf 256))))))))) (.node (.node (.leaf (16, (.node (.node (.node (.node (.leaf 57) (.leaf 249)) (.node (.leaf 189) (.leaf 253))) (.node (.node (.leaf 59) (.leaf 251)) (.node (.leaf 191) (.leaf 255)))) (.node (.node (.node (.leaf 58) (.leaf 250)) (.node (.leaf 190) (.leaf 254))) (.node (.node (.leaf 60) (.leaf 252)) (.node (.leaf 192) (.leaf 256))))))) (.leaf (16, (.node (.node (.node (.node (.leaf 185) (.leaf 249)) (.node (.leaf 189) (.leaf 253))) (.node (.node (.leaf 187) (.leaf 251)) (.node (.leaf 191) (.leaf 255)))) (.node (.node (.node (.leaf 186) (.leaf 250)) (.node (.leaf 190) (.leaf 254))) (.node (.node (.leaf 188) (.leaf 252)) (.node (.leaf 192) (.leaf 256)))))))) (.node (.leaf (16, (.node (.node (.node (.node (.leaf 121) (.leaf 249)) (.node (.leaf 125) (.leaf 253))) (.node (.node (.leaf 123) (.leaf 251)) (.node (.leaf 127) (.leaf 255)))) (.node (.node (.node (.leaf 122) (.leaf 250)) (.node (.leaf 126) (.leaf 254))) (.node (.node (.leaf 124) (.leaf 252)) (.node (.leaf 128) (.leaf 256))))))) (.leaf (8, (.node (.node (.node (.leaf 249) (.leaf 253)) (.node (.leaf 251) (.leaf 255))) (.node (.node (.leaf 250) (.leaf 254)) (.node (.leaf 252) (.leaf 256))))))))))) (.node (.node (.node (.node (.node (.leaf (16, (.node (.node (.node (.node (.leaf 5) (.leaf 245)) (.node (.leaf 237) (.leaf 253))) (.node (.node (.leaf 7) (.leaf 247)) (.node (.leaf 239) (.leaf 255)))) (.node (.node (.node (.leaf 6) (.leaf 246)) (.node (.leaf 238) (.leaf 254))) (.node (.node (.leaf 8) (.leaf 248)) (.node (.leaf 240) (.leaf 256))))))) (.leaf (16, (.node (.node (.node (.node (.leaf 133) (.leaf 245)) (.node (.leaf 237) (.leaf 253))) (.node (.node (.leaf 135) (.leaf 247)) (.node (.leaf 239) (.leaf 255)))) (.node (.node (.node (.leaf 134) (.leaf 246)) (.node (.leaf 238) (.leaf 254))) (.node (.node (.leaf 136) (.leaf 248)) (.node (.leaf 240) (.leaf 256)))))))) (.node (.leaf (16, (.node (.node (.node (.node (.leaf 69) (.leaf 245)) (.node (.leaf 237) (.leaf 253))) (.node (.node (.leaf 71) (.leaf 247)) (.node (.leaf 239) (.leaf 255)))) (.node (.node (.node (.leaf 70) (.leaf 246)) (.node (.leaf 238) (.leaf 254))) (.node (.node (.leaf 72) (.leaf 248)) (.node (.leaf 240) (.leaf 256))))))) (.leaf (16, (.node (.node (.node (.node (.leaf 197) (.leaf 245)) (.node (.leaf 237) (.leaf 253))) (.node (.node (.leaf 199) (.leaf 247)) (.node (.leaf 239) (.leaf 255)))) (.node (.node (.node (.leaf 198) (.leaf 246)) (.node (.leaf 238) (.leaf 254))) (.node (.node (.leaf 200) (.leaf 248)) (.node (.leaf 240) (.leaf 256))))))))) (.node (.node (.leaf (16, (.node (.node (.node (.node (.leaf 37) (.leaf 245)) (.node (.leaf 237) (.leaf 253))) (.node (.node (.leaf 39) (.leaf 247)) (.node (.leaf 239) (.leaf 255)))) (.node (.node (.node (.leaf 38) (.leaf 246)) (.node (.leaf 238) (.leaf 254))) (.node (.node (.leaf 40) (.leaf 248)) (.node (.leaf 240) (.leaf 256))))))) (.leaf (16, (.node (.node (.node (.node (.leaf 165) (.leaf 245)) (.node (.leaf 237) (.leaf 253))) (.node (.node (.leaf 167) (.leaf 247)) (.node (.leaf 239) (.leaf 255)))) (.node (.node (.node (.leaf 166) (.leaf 246)) (.node (.leaf 238) (.leaf 254))) (.node (.node (.leaf 168) (.leaf 248)) (.node (.leaf 240) (.leaf 256)))))))) (.node (.leaf (16, (.node (.node (.node (.node (.leaf 101) (.leaf 245)) (.node (.leaf 237) (.leaf 253))) (.node (.node (.leaf 103) (.leaf 247)) (.node (.leaf 239) (.leaf 255)))) (.node (.node (.node (.leaf 102) (.leaf 246)) (.node (.leaf 238) (.leaf 254))) (.node (.node (.leaf 104) (.leaf 248)) (.node (.leaf 240) (.leaf 256))))))) (.leaf (16, (.node (.node (.node (.node (.leaf 229) (.leaf 245)) (.node (.leaf 237) (.leaf 253))) (.node (.node (.leaf 231) (.leaf 247)) (.node (.leaf 239) (.leaf 255)))) (.node (.node (.node (.leaf 230) (.leaf 246)) (.node (.leaf 238) (.leaf 254))) (.node (.node (.leaf 232) (.leaf 248)) (.node (.leaf 240) (.leaf 256)))))))))) (.node (.node (.node (.leaf (16, (.node (.node (.node (.node (.leaf 21) (.leaf 245)) (.node (.leaf 221) (.leaf 253))) (.node (.node (.leaf 23) (.leaf 247)) (.node (.leaf 223) (.leaf 255)))) (.node (.node (.node (.leaf 22) (.leaf 246)) (.node (.leaf 222) (.leaf 254))) (.node (.node (.leaf 24) (.leaf 248)) (.node (.leaf 224) (.leaf 256))))))) (.leaf (16, (.node (.node (.node (.node (.leaf 149) (.leaf 245)) (.node (.leaf 221) (.leaf 253))) (.node (.node (.leaf 151) (.leaf 247)) (.node (.leaf 223) (.leaf 255)))) (.node (.node (.node (.leaf 150) (.leaf 246)) (.node (.leaf 222) (.leaf 254))) (.node (.node (.leaf 152) (.leaf 248)) (.node (.leaf 224) (.leaf 256)))))))) (.node (.leaf (16, (.node (.node (.node (.node (.leaf 85) (.leaf 245)) (.node (.leaf 221) (.leaf 253))) (.node (.node (.leaf 87) (.leaf 247)) (.node (.leaf 223) (.leaf 255)))) (.node (.node (.node (.leaf 86) (.leaf 246)) (.node (.leaf 222) (.leaf 254))) (.node (.node (.leaf 88) (.leaf 248)) (.node (.leaf 224) (.leaf 256))))))) (.leaf (16, (.node (.node (.node (.node (.leaf 213) (.leaf 245)) (.node (.leaf 221) (.leaf 253))) (.node (.node (.leaf 215) (.leaf 247)) (.node (.leaf 223) (.leaf 255)))) (.node (.node (.node (.leaf 214) (.leaf 246)) (.node (.leaf 222) (.leaf 254))) (.node (.node (.leaf 216) (.leaf 248)) (.node (.leaf 224) (.leaf 256))))))))) (.node (.node (.leaf (16, (.node (.node (.node (.node (.leaf 53) (.leaf 245)) (.node (.leaf 189) (.leaf 253))) (.node (.node (.leaf 55) (.leaf 247)) (.node (.leaf 191) (.leaf 255)))) (.node (.node (.node (.leaf 54) (.leaf 246)) (.node (.leaf 190) (.leaf 254))) (.node (.node (.leaf 56) (.leaf 248)) (.node (.leaf 192) (.leaf 256))))))) (.leaf (16, (.node (.node (.node (.node (.leaf 181) (.leaf 245)) (.node (.leaf 189) (.leaf 253))) (.node (.node (.leaf 183) (.leaf 247)) (.node (.leaf 191) (.leaf 255)))) (.node (.node (.node (.leaf 182) (.leaf 246)) (.node (.leaf 190) (.leaf 254))) (.node (.node (.leaf 184) (.leaf 248)) (.node (.leaf 192) (.leaf 256)))))))) (.node (.leaf (16, (.node (.node (.node (.node (.leaf 117) (.leaf 245)) (.node (.leaf 125) (.leaf 253))) (.node (.node (.leaf 119) (.leaf 247)) (.node (.leaf 127) (.leaf 255)))) (.node (.node (.node (.leaf 118) (.leaf 246)) (.node (.leaf 126) (.leaf 254))) (.node (.node (.leaf 120) (.leaf 248)) (.node (.leaf 128) (.leaf 256))))))) (.leaf (8, (.node (.node (.node (.leaf 245) (.leaf 253)) (.node (.leaf 247) (.leaf 255))) (.node (.node (.leaf 246) (.leaf 254)) (.node (.leaf 248) (.leaf 256)))))))))) (.node (.node (.node (.node (.leaf (16, (.node (.node (.node (.node (.leaf 13) (.leaf 237)) (.node (.leaf 221) (.leaf 253))) (.node (.node (.leaf 15) (.leaf 239)) (.node (.leaf 223) (.leaf 255)))) (.node (.node (.node (.leaf 14) (.leaf 238)) (.node (.leaf 222) (.leaf 254))) (.node (.node (.leaf 208) (.leaf 240)) (.node (.leaf 224) (.leaf 256))))))) (.leaf (16, (.node (.node (.node (.node (.leaf 141) (.leaf 237)) (.node (.leaf 221) (.leaf 253))) (.node (.node (.leaf 143) (.leaf 239)) (.node (.leaf 223) (.leaf 255)))) (.node (.node (.node (.leaf 142) (.leaf 238)) (.node (.leaf 222) (.leaf 254))) (.node (.node (.leaf 208) (.leaf 240)) (.node (.leaf 224) (.leaf 256)))))))) (.node (.leaf (16, (.node (.node (.node (.node (.leaf 77) (.leaf 237)) (.node (.leaf 221) (.leaf 253))) (.node (.node (.leaf 79) (.leaf 239)) (.node (.leaf 223) (.leaf 255)))) (.node (.node (.node (.leaf 78) (.leaf 238)) (.node (.leaf 222) (.leaf 254))) (.node (.node (.leaf 208) (.leaf 240)) (.node (.leaf 224) (.leaf 256))))))) (.leaf (16, (.node (.node (.node (.node (.leaf 205) (.leaf 237)) (.node (.leaf 221) (.leaf 253))) (.node (.node (.leaf 207) (.leaf 239)) (.node (.leaf 223) (.leaf 255)))) (.node (.node (.node (.leaf 206) (.leaf 238)) (.node (.leaf 222) (.leaf 254))) (.node (.node (.leaf 208) (.leaf 240)) (.node (.leaf 224) (.leaf 256))))))))) (.node (.node (.leaf (16, (.node (.node (.node (.node (.leaf 45) (.leaf 237)) (.node (.leaf 189) (.leaf 253))) (.node (.node (.leaf 47) (.leaf 239)) (.node (.leaf 191) (.leaf 255)))) (.node (.node (.node (.leaf 46) (.leaf 238)) (.node (.leaf 190) (.leaf 254))) (.node (.node (.leaf 48) (.leaf 240)) (.node (.leaf 192) (.leaf 256))))))) (.leaf (16, (.node (.node (.node (.node (.leaf 173) (.leaf 237)) (.node (.leaf 189) (.leaf 253))) (.node (.node (.leaf 175) (.leaf 239)) (.node (.leaf 191) (.leaf 255)))) (.node (.node (.node (.leaf 174) (.leaf 238)) (.node (.leaf 190) (.leaf 254))) (.node (.node (.leaf 176) (.leaf 240)) (.node (.leaf 192) (.leaf 256)))))))) (.node (.leaf (16, (.node (.node (.node (.node (.leaf 109) (.leaf 237)) (.node (.leaf 125) (.leaf 253))) (.node (.node (.leaf 111) (.leaf 239)) (.node (.leaf 127) (.leaf 255)))) (.node (.node (.node (.leaf 110) (.leaf 238)) (.node (.leaf 126) (.leaf 254))) (.node (.node (.leaf 112) (.leaf 240)) (.node (.leaf 128) (.leaf 256))))))) (.leaf (8, (.node (.node (.node (.leaf 237) (.leaf 253)) (.node (.leaf 239) (.leaf 255))) (.node (.node (.leaf 238) (.leaf 254)) (.node (.leaf 240) (.leaf 256))))))))) (.node (.node (.node (.leaf (16, (.node (.node (.node (.node (.leaf 29) (.leaf 221)) (.node (.leaf 189) (.leaf 253))) (.node (.node (.leaf 31) (.leaf 223)) (.node (.leaf 191) (.leaf 255)))) (.node (.node (.node (.leaf 30) (.leaf 222)) (.node (.leaf 190) (.leaf 254))) (.node (.node (.leaf 32) (.leaf 224)) (.node (.leaf 192) (.leaf 256))))))) (.leaf (16, (.node (.node (.node (.node (.leaf 157) (.leaf 221)) (.node (.leaf 189) (.leaf 253))) (.node (.node (.leaf 159) (.leaf 223)) (.node (.leaf 191) (.leaf 255)))) (.node (.node (.node (.leaf 158) (.leaf 222)) (.node (.leaf 190) (.leaf 254))) (.node (.node (.leaf 160) (.leaf 224)) (.node (.leaf 192) (.leaf 256)))))))) (.node (.leaf (16, (.node (.node (.node (.node (.leaf 93) (.leaf 221)) (.node (.leaf 125) (.leaf 253))) (.node (.node (.leaf 95) (.leaf 223)) (.node (.leaf 127) (.leaf 255)))) (.node (.node (.node (.leaf 94) (.leaf 222)) (.node (.leaf 126) (.leaf 254))) (.node (.node (.leaf 96) (.leaf 224)) (.node (.leaf 128) (.leaf 256))))))) (.leaf (8, (.node (.node (.node (.leaf 221) (.leaf 253)) (.node (.leaf 223) (.leaf 255))) (.node (.node (.leaf 222) (.leaf 254)) (.node (.leaf 224) (.leaf 256)))))))) (.node (.node (.leaf (16, (.node (.node (.node (.node (.leaf 61) (.leaf 189)) (.node (.leaf 125) (.leaf 253))) (.node (.node (.leaf 63) (.leaf 191)) (.node (.leaf 127) (.leaf 255)))) (.node (.node (.node (.leaf 62) (.leaf 190)) (.node (.leaf 126) (.leaf 254))) (.node (.node (.leaf 64) (.leaf 192)) (.node (.leaf 128) (.leaf 256))))))) (.leaf (8, (.node (.node (.node (.leaf 189) (.leaf 253)) (.node (.leaf 191) (.leaf 255))) (.node (.node (.leaf 190) (.leaf 254)) (.node (.leaf 192) (.leaf 256))))))) (.node (.leaf (8, (.node (.node (.node (.leaf 125) (.leaf 253)) (.node (.leaf 127) (.leaf 255))) (.node (.node (.leaf 126) (.leaf 254)) (.node (.leaf 128) (.leaf 256)))))) (.leaf (4, (.node (.node (.leaf 253) (.leaf 255)) (.node (.leaf 254) (.leaf 256))))))))))) (.node (.node (.node (.node (.node (.node (.leaf (16, (.node (.node (.node (.node (.leaf 3) (.leaf 195)) (.node (.leaf 51) (.leaf 243))) (.node (.node (.leaf 15) (.leaf 207)) (.node (.leaf 63) (.leaf 255)))) (.node (.node (.node (.leaf 12) (.leaf 204)) (.node (.leaf 60) (.leaf 252))) (.node (.node (.leaf 48) (.leaf 240)) (.node (.leaf 192) (.leaf 256))))))) (.leaf (16, (.node (.node (.node (.node (.leaf 131) (.leaf 195)) (.node (.leaf 179) (.leaf 243))) (.node (.node (.leaf 143) (.leaf 207)) (.node (.leaf 191) (.leaf 255)))) (.node (.node (.node (.leaf 140) (.leaf 204)) (.node (.leaf 188) (.leaf 252))) (.node (.node (.leaf 176) (.leaf 240)) (.node (.leaf 192) (.leaf 256)))))))) (.node (.leaf (16, (.node (.node (.node (.node (.leaf 67) (.leaf 195)) (.node (.leaf 115) (.leaf 243))) (.node (.node (.leaf 79) (.leaf 207)) (.node (.leaf 127) (.leaf 255)))) (.node (.node (.node (.leaf 76) (.leaf 204)) (.node (.leaf 124) (.leaf 252))) (.node (.node (.leaf 112) (.leaf 240)) (.node (.leaf 128) (.leaf 256))))))) (.leaf (8, (.node (.node (.node (.leaf 195) (.leaf 243)) (.node (.leaf 207) (.leaf 255))) (.node (.node (.leaf 204) (.leaf 252)) (.node (.leaf 240) (.leaf 256)))))))) (.node (.node (.leaf (8, (.node (.node (.node (.leaf 35) (.leaf 243)) (.node (.leaf 47) (.leaf 255))) (.node (.node (.leaf 44) (.leaf 252)) (.node (.leaf 240) (.leaf 256)))))) (.leaf (8, (.node (.node (.node (.leaf 163) (.leaf 243)) (.node (.leaf 175) (.leaf 255))) (.node (.node (.leaf 172) (.leaf 252)) (.node (.leaf 240) (.leaf 256))))))) (.node (.leaf (8, (.node (.node (.node (.leaf 99) (.leaf 243)) (.node (.leaf 111) (.leaf 255))) (.node (.node (.leaf 108) (.leaf 252)) (.node (.leaf 240) (.leaf 256)))))) (.leaf (8, (.node (.node (.node (.leaf 227) (.leaf 243)) (.node (.leaf 239) (.leaf 255))) (.node (.node (.leaf 236) (.leaf 252)) (.node (.leaf 240) (.leaf 256))))))))) (.node (.node (.node (.leaf (8, (.node (.node (.node (.leaf 19) (.leaf 243)) (.node (.leaf 31) (.leaf 255))) (.node (.node (.leaf 28) (.leaf 252)) (.node (.leaf 224) (.leaf 256)))))) (.leaf (8, (.node (.node (.node (.leaf 147) (.leaf 243)) (.node (.leaf 159) (.leaf 255))) (.node (.node (.leaf 156) (.leaf 252)) (.node (.leaf 224) (.leaf 256))))))) (.node (.leaf (8, (.node (.node (.node (.leaf 83) (.leaf 243)) (.node (.leaf 95) (.leaf 255))) (.node (.node (.leaf 92) (.leaf 252)) (.node (.leaf 224) (.leaf 256)))))) (.leaf (8, (.node (.node (.node (.leaf 211) (.leaf 243)) (.node (.leaf 223) (.leaf 255))) (.node (.node (.leaf 220) (.leaf 252)) (.node (.leaf 224) (.leaf 256)))))))) (.node (.node (.leaf (8, (.node (.node (.node (.leaf 51) (.leaf 243)) (.node (.leaf 63) (.leaf 255))) (.node (.node (.leaf 60) (.leaf 252)) (.node (.leaf 192) (.leaf 256)))))) (.leaf (8, (.node (.node (.node (.leaf 179) (.leaf 243)) (.node (.leaf 191) (.leaf 255))) (.node (.node (.leaf 188) (.leaf 252)) (.node (.leaf 192) (.leaf 256))))))) (.node (.leaf (8, (.node (.node (.node (.leaf 115) (.leaf 243)) (.node (.leaf 127) (.leaf 255))) (.node (.node (.leaf 124) (.leaf 252)) (.node (.leaf 128) (.leaf 256)))))) (.leaf (4, (.node (.node (.leaf 243) (.leaf 255)) (.node (.leaf 252) (.leaf 256))))))))) (.node (.node (.node (.node (.leaf (4, (.node (.node (.leaf 11) (.leaf 255)) (.node (.leaf 252) (.leaf 256))))) (.leaf (4, (.node (.node (.leaf 139) (.leaf 255)) (.node (.leaf 252) (.leaf 256)))))) (.node (.leaf (4, (.node (.node (.leaf 75) (.leaf 255)) (.node (.leaf 252) (.leaf 256))))) (.leaf (4, (.node (.node (.leaf 203) (.leaf 255)) (.node (.leaf 252) (.leaf 256))))))) (.node (.node (.leaf (4, (.node (.node (.leaf 43) (.leaf 255)) (.node (.leaf 252) (.leaf 256))))) (.leaf (4, (.node (.node (.leaf 171) (.leaf 255)) (.node (.leaf 252) (.leaf 256)))))) (.node (.leaf (4, (.node (.node (.leaf 107) (.leaf 255)) (.node (.leaf 252) (.leaf 256))))) (.leaf (4, (.node (.node (.leaf 235) (.leaf 255)) (.node (.leaf 252) (.leaf 256)))))))) (.node (.node (.node (.leaf (4, (.node (.node (.leaf 27) (.leaf 255)) (.node (.leaf 252) (.leaf 256))))) (.leaf (4, (.node (.node (.leaf 155) (.leaf 255)) (.node (.leaf 252) (.leaf 256)))))) (.node (.leaf (4, (.node (.node (.leaf 91) (.leaf 255)) (.node (.leaf 252) (.leaf 256))))) (.leaf (4, (.node (.node (.leaf 219) (.leaf 255)) (.node (.leaf 252) (.leaf 256))))))) (.node (.node (.leaf (4, (.node (.node (.leaf 59) (.leaf 255)) (.node (.leaf 252) (.leaf 256))))) (.leaf (4, (.node (.node (.leaf 187) (.leaf 255)) (.node (.leaf 252) (.leaf 256)))))) (.node (.leaf (4, (.node (.node (.leaf 123) (.leaf 255)) (.node (.leaf 252) (.leaf 256))))) (.leaf (4, (.node (.node (.leaf 251) (.leaf 255)) (.node (.leaf 252) (.leaf 256)))))))))) (.node (.node (.node (.node (.node (.leaf (4, (.node (.node (.leaf 7) (.leaf 255)) (.node (.leaf 248) (.leaf 256))))) (.leaf (4, (.node (.node (.leaf 135) (.leaf 255)) (.node (.leaf 248) (.leaf 256)))))) (.node (.leaf (4, (.node (.node (.leaf 71) (.leaf 255)) (.node (.leaf 248) (.leaf 256))))) (.leaf (4, (.node (.node (.leaf 199) (.leaf 255)) (.node (.leaf 248) (.leaf 256))))))) (.node (.node (.leaf (4, (.node (.node (.leaf 39) (.leaf 255)) (.node (.leaf 248) (.leaf 256))))) (.leaf (4, (.node (.node (.leaf 167) (.leaf 255)) (.node (.leaf 248) (.leaf 256)))))) (.node (.leaf (4, (.node (.node (.leaf 103) (.leaf 255)) (.node (.leaf 248) (.leaf 256))))) (.leaf (4, (.node (.node (.leaf 231) (.leaf 255)) (.node (.leaf 248) (.leaf 256)))))))) (.node (.node (.node (.leaf (4, (.node (.node (.leaf 23) (.leaf 255)) (.node (.leaf 248) (.leaf 256))))) (.leaf (4, (.node (.node (.leaf 151) (.leaf 255)) (.node (.leaf 248) (.leaf 256)))))) (.node (.leaf (4, (.node (.node (.leaf 87) (.leaf 255)) (.node (.leaf 248) (.leaf 256))))) (.leaf (4, (.node (.node (.leaf 215) (.leaf 255)) (.node (.leaf 248) (.leaf 256))))))) (.node (.node (.leaf (4, (.node (.node (.leaf 55) (.leaf 255)) (.node (.leaf 248) (.leaf 256))))) (.leaf (4, (.node (.node (.leaf 183) (.leaf 255)) (.node (.leaf 248) (.leaf 256)))))) (.node (.leaf (4, (.node (.node (.leaf 119) (.leaf 255)) (.node (.leaf 248) (.leaf 256))))) (.leaf (4, (.node (.node (.leaf 247) (.leaf 255)) (.node (.leaf 248) (.leaf 256))))))))) (.node (.node (.node (.node (.leaf (4, (.node (.node (.leaf 15) (.leaf 255)) (.node (.leaf 240) (.leaf 256))))) (.leaf (4, (.node (.node (.leaf 143) (.leaf 255)) (.node (.leaf 240) (.leaf 256)))))) (.node (.leaf (4, (.node (.node (.leaf 79) (.leaf 255)) (.node (.leaf 240) (.leaf 256))))) (.leaf (4, (.node (.node (.leaf 207) (.leaf 255)) (.node (.leaf 240) (.leaf 256))))))) (.node (.node (.leaf (4, (.node (.node (.leaf 47) (.leaf 255)) (.node (.leaf 240) (.leaf 256))))) (.leaf (4, (.node (.node (.leaf 175) (.leaf 255)) (.node (.leaf 240) (.leaf 256)))))) (.node (.leaf (4, (.node (.node (.leaf 111) (.leaf 255)) (.node (.leaf 240) (.leaf 256))))) (.leaf (4, (.node (.node (.leaf 239) (.leaf 255)) (.node (.leaf 240) (.leaf 256)))))))) (.node (.node (.node (.leaf (4, (.node (.node (.leaf 31) (.leaf 255)) (.node (.leaf 224) (.leaf 256))))) (.leaf (4, (.node (.node (.leaf 159) (.leaf 255)) (.node (.leaf 224) (.leaf 256)))))) (.node (.leaf (4, (.node (.node (.leaf 95) (.leaf 255)) (.node (.leaf 224) (.leaf 256))))) (.leaf (4, (.node (.node (.leaf 223) (.leaf 255)) (.node (.leaf 224) (.leaf 256))))))) (.node (.node (.leaf (4, (.node (.node (.leaf 63) (.leaf 255)) (.node (.leaf 192) (.leaf 256))))) (.leaf (4, (.node (.node (.leaf 191) (.leaf 255)) (.node (.leaf 192) (.leaf 256)))))) (.node (.leaf (4, (.node (.node (.leaf 127) (.leaf 255)) (.node (.leaf 128) (.leaf 256))))) (.leaf (2, (.node (.leaf 255) (.leaf 256))))))))))) (.node (.node (.node (.node (.node (.node (.node (.leaf (8, (.node (.node (.node (.leaf 2) (.leaf 242)) (.node (.leaf 14) (.leaf 254))) (.node (.node (.leaf 12) (.leaf 252)) (.node (.leaf 240) (.leaf 256)))))) (.leaf (8, (.node (.node (.node (.leaf 130) (.leaf 242)) (.node (.leaf 142) (.leaf 254))) (.node (.node (.leaf 140) (.leaf 252)) (.node (.leaf 240) (.leaf 256))))))) (.node (.leaf (8, (.node (.node (.node (.leaf 66) (.leaf 242)) (.node (.leaf 78) (.leaf 254))) (.node (.node (.leaf 76) (.leaf 252)) (.node (.leaf 240) (.leaf 256)))))) (.leaf (8, (.node (.node (.node (.leaf 194) (.leaf 242)) (.node (.leaf 206) (.leaf 254))) (.node (.node (.leaf 204) (.leaf 252)) (.node (.leaf 240) (.leaf 256)))))))) (.node (.node (.leaf (8, (.node (.node (.node (.leaf 34) (.leaf 242)) (.node (.leaf 46) (.leaf 254))) (.node (.node (.leaf 44) (.leaf 252)) (.node (.leaf 240) (.leaf 256)))))) (.leaf (8, (.node (.node (.node (.leaf 162) (.leaf 242)) (.node (.leaf 174) (.leaf 254))) (.node (.node (.leaf 172) (.leaf 252)) (.node (.leaf 240) (.leaf 256))))))) (.node (.leaf (8, (.node (.node (.node (.leaf 98) (.leaf 242)) (.node (.leaf 110) (.leaf 254))) (.node (.node (.leaf 108) (.leaf 252)) (.node (.leaf 240) (.leaf 256)))))) (.leaf (8, (.node (.node (.node (.leaf 226) (.leaf 242)) (.node (.leaf 238) (.leaf 254))) (.node (.node (.leaf 236) (.leaf 252)) (.node (.leaf 240) (.leaf 256))))))))) (.node (.node (.node (.leaf (8, (.node (.node (.node (.leaf 18) (.leaf 242)) (.node (.leaf 30) (.leaf 254))) (.node (.node (.leaf 28) (.leaf 252)) (.node (.leaf 224) (.leaf 256)))))) (.leaf (8, (.node (.node (.node (.leaf 146) (.leaf 242)) (.node (.leaf 158) (.leaf 254))) (.node (.node (.leaf 156) (.leaf 252)) (.node (.leaf 224) (.leaf 256))))))) (.node (.leaf (8, (.node (.node (.node (.leaf 82) (.leaf 242)) (.node (.leaf 94) (.leaf 254))) (.node (.node (.leaf 92) (.leaf 252)) (.node (.leaf 224) (.leaf 256)))))) (.leaf (8, (.node (.node (.node (.leaf 210) (.leaf 242)) (.node (.leaf 222) (.leaf 254))) (.node (.node (.leaf 220) (.leaf 252)) (.node (.leaf 224) (.leaf 256)))))))) (.node (.node (.leaf (8, (.node (.node (.node (.leaf 50) (.leaf 242)) (.node (.leaf 62) (.leaf 254))) (.node (.node (.leaf 60) (.leaf 252)) (.node (.leaf 192) (.leaf 256)))))) (.leaf (8, (.node (.node (.node (.leaf 178) (.leaf 242)) (.node (.leaf 190) (.leaf 254))) (.node (.node (.leaf 188) (.leaf 252)) (.node (.leaf 192) (.leaf 256))))))) (.node (.leaf (8, (.node (.node (.node (.leaf 114) (.leaf 242)) (.node (.leaf 126) (.leaf 254))) (.node (.node (.leaf 124) (.leaf 252)) (.node (.leaf 128) (.leaf 256)))))) (.leaf (4, (.node (.node (.leaf 242) (.leaf 254)) (.node (.leaf 252) (.leaf 256))))))))) (.node (.node (.node (.node (.leaf (4, (.node (.node (.leaf 10) (.leaf 254)) (.node (.leaf 252) (.leaf 256))))) (.leaf (4, (.node (.node (.leaf 138) (.leaf 254)) (.node (.leaf 252) (.leaf 256)))))) (.node (.leaf (4, (.node (.node (.leaf 74) (.leaf 254)) (.node (.leaf 252) (.leaf 256))))) (.leaf (4, (.node (.node (.leaf 202) (.leaf 254)) (.node (.leaf 252) (.leaf 256))))))) (.node (.node (.leaf (4, (.node (.node (.leaf 42) (.leaf 254)) (.node (.leaf 252) (.leaf 256))))) (.leaf (4, (.node (.node (.leaf 170) (.leaf 254)) (.node (.leaf 252) (.leaf 256)))))) (.node (.leaf (4, (.node (.node (.leaf 106) (.leaf 254)) (.node (.leaf 252) (.leaf 256))))) (.leaf (4, (.node (.node (.leaf 234) (.leaf 254)) (.node (.leaf 252) (.leaf 256)))))))) (.node (.node (.node (.leaf (4, (.node (.node (.leaf 26) (.leaf 254)) (.node (.leaf 252) (.leaf 256))))) (.leaf (4, (.node (.node (.leaf 154) (.leaf 254)) (.node (.leaf 252) (.leaf 256)))))) (.node (.leaf (4, (.node (.node (.leaf 90) (.leaf 254)) (.node (.leaf 252) (.leaf 256))))) (.leaf (4, (.node (.node (.leaf 218) (.leaf 254)) (.node (.leaf 252) (.leaf 256))))))) (.node (.node (.leaf (4, (.node (.node (.leaf 58) (.leaf 254)) (.node (.leaf 252) (.leaf 256))))) (.leaf (4, (.node (.node (.leaf 186) (.leaf 254)) (.node (.leaf 252) (.leaf 256)))))) (.node (.leaf (4, (.node (.node (.leaf 122) (.leaf 254)) (.node (.leaf 252) (.leaf 256))))) (.leaf (4, (.node (.node (.leaf 250) (.leaf 254)) (.node (.leaf 252) (.leaf 256)))))))))) (.node (.node (.node (.node (.node (.leaf (4, (.node (.node (.leaf 6) (.leaf 254)) (.node (.leaf 248) (.leaf 256))))) (.leaf (4, (.node (.node (.leaf 134) (.leaf 254)) (.node (.leaf 248) (.leaf 256)))))) (.node (.leaf (4, (.node (.node (.leaf 70) (.leaf 254)) (.node (.leaf 248) (.leaf 256))))) (.leaf (4, (.node (.node (.leaf 198) (.leaf 254)) (.node (.leaf 248) (.leaf 256))))))) (.node (.node (.leaf (4, (.node (.node (.leaf 38) (.leaf 254)) (.node (.leaf 248) (.leaf 256))))) (.leaf (4, (.node (.node (.leaf 166) (.leaf 254)) (.node (.leaf 248) (.leaf 256)))))) (.node (.leaf (4, (.node (.node (.leaf 102) (.leaf 254)) (.node (.leaf 248) (.leaf 256))))) (.leaf (4, (.node (.node (.leaf 230) (.leaf 254)) (.node (.leaf 248) (.leaf 256)))))))) (.node (.node (.node (.leaf (4, (.node (.node (.leaf 22) (.leaf 254)) (.node (.leaf 248) (.leaf 256))))) (.leaf (4, (.node (.node (.leaf 150) (.leaf 254)) (.node (.leaf 248) (.leaf 256)))))) (.node (.leaf (4, (.node (.node (.leaf 86) (.leaf 254)) (.node (.leaf 248) (.leaf 256))))) (.leaf (4, (.node (.node (.leaf 214) (.leaf 254)) (.node (.leaf 248) (.leaf 256))))))) (.node (.node (.leaf (4, (.node (.node (.leaf 54) (.leaf 254)) (.node (.leaf 248) (.leaf 256))))) (.leaf (4, (.node (.node (.leaf 182) (.leaf 254)) (.node (.leaf 248) (.leaf 256)))))) (.node (.leaf (4, (.node (.node (.leaf 118) (.leaf 254)) (.node (.leaf 248) (.leaf 256))))) (.leaf (4, (.node (.node (.leaf 246) (.leaf 254)) (.node (.leaf 248) (.leaf 256))))))))) (.node (.node (.node (.node (.leaf (4, (.node (.node (.leaf 14) (.leaf 254)) (.node (.leaf 240) (.leaf 256))))) (.leaf (4, (.node (.node (.leaf 142) (.leaf 254)) (.node (.leaf 240) (.leaf 256)))))) (.node (.leaf (4, (.node (.node (.leaf 78) (.leaf 254)) (.node (.leaf 240) (.leaf 256))))) (.leaf (4, (.node (.node (.leaf 206) (.leaf 254)) (.node (.leaf 240) (.leaf 256))))))) (.node (.node (.leaf (4, (.node (.node (.leaf 46) (.leaf 254)) (.node (.leaf 240) (.leaf 256))))) (.leaf (4, (.node (.node (.leaf 174) (.leaf 254)) (.node (.leaf 240) (.leaf 256)))))) (.node (.leaf (4, (.node (.node (.leaf 110) (.leaf 254)) (.node (.leaf 240) (.leaf 256))))) (.leaf (4, (.node (.node (.leaf 238) (.leaf 254)) (.node (.leaf 240) (.leaf 256)))))))) (.node (.node (.node (.leaf (4, (.node (.node (.leaf 30) (.leaf 254)) (.node (.leaf 224) (.leaf 256))))) (.leaf (4, (.node (.node (.leaf 158) (.leaf 254)) (.node (.leaf 224) (.leaf 256)))))) (.node (.leaf (4, (.node (.node (.leaf 94) (.leaf 254)) (.node (.leaf 224) (.leaf 256))))) (.leaf (4, (.node (.node (.leaf 222) (.leaf 254)) (.node (.leaf 224) (.leaf 256))))))) (.node (.node (.leaf (4, (.node (.node (.leaf 62) (.leaf 254)) (.node (.leaf 192) (.leaf 256))))) (.leaf (4, (.node (.node (.leaf 190) (.leaf 254)) (.node (.leaf 192) (.leaf 256)))))) (.node (.leaf (4, (.node (.node (.leaf 126) (.leaf 254)) (.node (.leaf 128) (.leaf 256))))) (.leaf (2, (.node (.leaf 254) (.leaf 256)))))))))) (.node (.node (.node (.node (.node (.node (.leaf (16, (.node (.node (.node (.node (.leaf 4) (.leaf 228)) (.node (.leaf 212) (.leaf 244))) (.node (.node (.leaf 12) (.leaf 236)) (.node (.leaf 220) (.leaf 252)))) (.node (.node (.node (.leaf 8) (.leaf 232)) (.node (.leaf 216) (.leaf 248))) (.node (.node (.leaf 208) (.leaf 240)) (.node (.leaf 224) (.leaf 256))))))) (.leaf (16, (.node (.node (.node (.node (.leaf 132) (.leaf 228)) (.node (.leaf 212) (.leaf 244))) (.node (.node (.leaf 140) (.leaf 236)) (.node (.leaf 220) (.leaf 252)))) (.node (.node (.node (.leaf 136) (.leaf 232)) (.node (.leaf 216) (.leaf 248))) (.node (.node (.leaf 208) (.leaf 240)) (.node (.leaf 224) (.leaf 256)))))))) (.node (.leaf (16, (.node (.node (.node (.node (.leaf 68) (.leaf 228)) (.node (.leaf 212) (.leaf 244))) (.node (.node (.leaf 76) (.leaf 236)) (.node (.leaf 220) (.leaf 252)))) (.node (.node (.node (.leaf 72) (.leaf 232)) (.node (.leaf 216) (.leaf 248))) (.node (.node (.leaf 208) (.leaf 240)) (.node (.leaf 224) (.leaf 256))))))) (.leaf (16, (.node (.node (.node (.node (.leaf 196) (.leaf 228)) (.node (.leaf 212) (.leaf 244))) (.node (.node (.leaf 204) (.leaf 236)) (.node (.leaf 220) (.leaf 252)))) (.node (.node (.node (.leaf 200) (.leaf 232)) (.node (.leaf 216) (.leaf 248))) (.node (.node (.leaf 208) (.leaf 240)) (.node (.leaf 224) (.leaf 256))))))))) (.node (.node (.leaf (16, (.node (.node (.node (.node (.leaf 36) (.leaf 228)) (.node (.leaf 180) (.leaf 244))) (.node (.node (.leaf 44) (.leaf 236)) (.node (.leaf 188) (.leaf 252)))) (.node (.node (.node (.leaf 40) (.leaf 232)) (.node (.leaf 184) (.leaf 248))) (.node (.node (.leaf 48) (.leaf 240)) (.node (.leaf 192) (.leaf 256))))))) (.leaf (16, (.node (.node (.node (.node (.leaf 164) (.leaf 228)) (.node (.leaf 180) (.leaf 244))) (.node (.node (.leaf 172) (.leaf 236)) (.node (.leaf 188) (.leaf 252)))) (.node (.node (.node (.leaf 168) (.leaf 232)) (.node (.leaf 184) (.leaf 248))) (.node (.node (.leaf 176) (.leaf 240)) (.node (.leaf 192) (.leaf 256)))))))) (.node (.leaf (16, (.node (.node (.node (.node (.leaf 100) (.leaf 228)) (.node (.leaf 116) (.leaf 244))) (.node (.node (.leaf 108) (.leaf 236)) (.node (.leaf 124) (.leaf 252)))) (.node (.node (.node (.leaf 104) (.leaf 232)) (.node (.leaf 120) (.leaf 248))) (.node (.node (.leaf 112) (.leaf 240)) (.node (.leaf 128) (.leaf 256))))))) (.leaf (8, (.node (.node (.node (.leaf 228) (.leaf 244)) (.node (.leaf 236) (.leaf 252))) (.node (.node (.leaf 232) (.leaf 248)) (.node (.leaf 240) (.leaf 256))))))))) (.node (.node (.node (.leaf (16, (.node (.node (.node (.node (.leaf 20) (.leaf 212)) (.node (.leaf 180) (.leaf 244))) (.node (.node (.leaf 28) (.leaf 220)) (.node (.leaf 188) (.leaf 252)))) (.node (.node (.node (.leaf 24) (.leaf 216)) (.node (.leaf 184) (.leaf 248))) (.node (.node (.leaf 32) (.leaf 224)) (.node (.leaf 192) (.leaf 256))))))) (.leaf (16, (.node (.node (.node (.node (.leaf 148) (.leaf 212)) (.node (.leaf 180) (.leaf 244))) (.node (.node (.leaf 156) (.leaf 220)) (.node (.leaf 188) (.leaf 252)))) (.node (.node (.node (.leaf 152) (.leaf 216)) (.node (.leaf 184) (.leaf 248))) (.node (.node (.leaf 160) (.leaf 224)) (.node (.leaf 192) (.leaf 256)))))))) (.node (.leaf (16, (.node (.node (.node (.node (.leaf 84) (.leaf 212)) (.node (.leaf 116) (.leaf 244))) (.node (.node (.leaf 92) (.leaf 220)) (.node (.leaf 124) (.leaf 252)))) (.node (.node (.node (.leaf 88) (.leaf 216)) (.node (.leaf 120) (.leaf 248))) (.node (.node (.leaf 96) (.leaf 224)) (.node (.leaf 128) (.leaf 256))))))) (.leaf (8, (.node (.node (.node (.leaf 212) (.leaf 244)) (.node (.leaf 220) (.leaf 252))) (.node (.node (.leaf 216) (.leaf 248)) (.node (.leaf 224) (.leaf 256)))))))) (.node (.node (.leaf (16, (.node (.node (.node (.node (.leaf 52) (.leaf 180)) (.node (.leaf 116) (.leaf 244))) (.node (.node (.leaf 60) (.leaf 188)) (.node (.leaf 124) (.leaf 252)))) (.node (.node (.node (.leaf 56) (.leaf 184)) (.node (.leaf 120) (.leaf 248))) (.node (.node (.leaf 64) (.leaf 192)) (.node (.leaf 128) (.leaf 256))))))) (.leaf (8, (.node (.node (.node (.leaf 180) (.leaf 244)) (.node (.leaf 188) (.leaf 252))) (.node (.node (.leaf 184) (.leaf 248)) (.node (.leaf 192) (.leaf 256))))))) (.node (.leaf (8, (.node (.node (.node (.leaf 116) (.leaf 244)) (.node (.leaf 124) (.leaf 252))) (.node (.node (.leaf 120) (.leaf 248)) (.node (.leaf 128) (.leaf 256)))))) (.leaf (4, (.node (.node (.leaf 244) (.leaf 252)) (.node (.leaf 248) (.leaf 256))))))))) (.node (.node (.node (.node (.leaf (4, (.node (.node (.leaf 12) (.leaf 252)) (.node (.leaf 240) (.leaf 256))))) (.leaf (4, (.node (.node (.leaf 140) (.leaf 252)) (.node (.leaf 240) (.leaf 256)))))) (.node (.leaf (4, (.node (.node (.leaf 76) (.leaf 252)) (.node (.leaf 240) (.leaf 256))))) (.leaf (4, (.node (.node (.leaf 204) (.leaf 252)) (.node (.leaf 240) (.leaf 256))))))) (.node (.node (.leaf (4, (.node (.node (.leaf 44) (.leaf 252)) (.node (.leaf 240) (.leaf 256))))) (.leaf (4, (.node (.node (.leaf 172) (.leaf 252)) (.node (.leaf 240) (.leaf 256)))))) (.node (.leaf (4, (.node (.node (.leaf 108) (.leaf 252)) (.node (.leaf 240) (.leaf 256))))) (.leaf (4, (.node (.node (.leaf 236) (.leaf 252)) (.node (.leaf 240) (.leaf 256)))))))) (.node (.node (.node (.leaf (4, (.node (.node (.leaf 28) (.leaf 252)) (.node (.leaf 224) (.leaf 256))))) (.leaf (4, (.node (.node (.leaf 156) (.leaf 252)) (.node (.leaf 224) (.leaf 256)))))) (.node (.leaf (4, (.node (.node (.leaf 92) (.leaf 252)) (.node (.leaf 224) (.leaf 256))))) (.leaf (4, (.node (.node (.leaf 220) (.leaf 252)) (.node (.leaf 224) (.leaf 256))))))) (.node (.node (.leaf (4, (.node (.node (.leaf 60) (.leaf 252)) (.node (.leaf 192) (.leaf 256))))) (.leaf (4, (.node (.node (.leaf 188) (.leaf 252)) (.node (.leaf 192) (.leaf 256)))))) (.node (.leaf (4, (.node (.node (.leaf 124) (.leaf 252)) (.node (.leaf 128) (.leaf 256))))) (.leaf (2, (.node (.leaf 252) (.leaf 256))))))))) (.node (.node (.node (.node (.node (.leaf (4, (.node (.node (.leaf 8) (.leaf 248)) (.node (.leaf 240) (.leaf 256))))) (.leaf (4, (.node (.node (.leaf 136) (.leaf 248)) (.node (.leaf 240) (.leaf 256)))))) (.node (.leaf (4, (.node (.node (.leaf 72) (.leaf 248)) (.node (.leaf 240) (.leaf 256))))) (.leaf (4, (.node (.node (.leaf 200) (.leaf 248)) (.node (.leaf 240) (.leaf 256))))))) (.node (.node (.leaf (4, (.node (.node (.leaf 40) (.leaf 248)) (.node (.leaf 240) (.leaf 256))))) (.leaf (4, (.node (.node (.leaf 168) (.leaf 248)) (.node (.leaf 240) (.leaf 256)))))) (.node (.leaf (4, (.node (.node (.leaf 104) (.leaf 248)) (.node (.leaf 240) (.leaf 256))))) (.leaf (4, (.node (.node (.leaf 232) (.leaf 248)) (.node (.leaf 240) (.leaf 256)))))))) (.node (.node (.node (.leaf (4, (.node (.node (.leaf 24) (.leaf 248)) (.node (.leaf 224) (.leaf 256))))) (.leaf (4, (.node (.node (.leaf 152) (.leaf 248)) (.node (.leaf 224) (.leaf 256)))))) (.node (.leaf (4, (.node (.node (.leaf 88) (.leaf 248)) (.node (.leaf 224) (.leaf 256))))) (.leaf (4, (.node (.node (.leaf 216) (.leaf 248)) (.node (.leaf 224) (.leaf 256))))))) (.node (.node (.leaf (4, (.node (.node (.leaf 56) (.leaf 248)) (.node (.leaf 192) (.leaf 256))))) (.leaf (4, (.node (.node (.leaf 184) (.leaf 248)) (.node (.leaf 192) (.leaf 256)))))) (.node (.leaf (4, (.node (.node (.leaf 120) (.leaf 248)) (.node (.leaf 128) (.leaf 256))))) (.leaf (2, (.node (.leaf 248) (.leaf 256)))))))) (.node (.node (.node (.node (.leaf (16, (.node (.node (.node (.node (.leaf 16) (.leaf 144)) (.node (.leaf 80) (.leaf 208))) (.node (.node (.leaf 48) (.leaf 176)) (.node (.leaf 112) (.leaf 240)))) (.node (.node (.node (.leaf 32) (.leaf 160)) (.node (.leaf 96) (.leaf 224))) (.node (.node (.leaf 64) (.leaf 192)) (.node (.leaf 128) (.leaf 256))))))) (.leaf (8, (.node (.node (.node (.leaf 144) (.leaf 208)) (.node (.leaf 176) (.leaf 240))) (.node (.node (.leaf 160) (.leaf 224)) (.node (.leaf 192) (.leaf 256))))))) (.node (.leaf (8, (.node (.node (.node (.leaf 80) (.leaf 208)) (.node (.leaf 112) (.leaf 240))) (.node (.node (.leaf 96) (.leaf 224)) (.node (.leaf 128) (.leaf 256)))))) (.leaf (4, (.node (.node (.leaf 208) (.leaf 240)) (.node (.leaf 224) (.leaf 256))))))) (.node (.node (.leaf (4, (.node (.node (.leaf 48) (.leaf 240)) (.node (.leaf 192) (.leaf 256))))) (.leaf (4, (.node (.node (.leaf 176) (.leaf 240)) (.node (.leaf 192) (.leaf 256)))))) (.node (.leaf (4, (.node (.node (.leaf 112) (.leaf 240)) (.node (.leaf 128) (.leaf 256))))) (.leaf (2, (.node (.leaf 240) (.leaf 256))))))) (.node (.node (.node (.leaf (4, (.node (.node (.leaf 32) (.leaf 224)) (.node (.leaf 192) (.leaf 256))))) (.leaf (4, (.node (.node (.leaf 160) (.leaf 224)) (.node (.leaf 192) (.leaf 256)))))) (.node (.leaf (4, (.node (.node (.leaf 96) (.leaf 224)) (.node (.leaf 128) (.leaf 256))))) (.leaf (2, (.node (.leaf 224) (.leaf 256)))))) (.node (.node (.leaf (4, (.node (.node (.leaf 64) (.leaf 192)) (.node (.leaf 128) (.leaf 256))))) (.leaf (2, (.node (.leaf 192) (.leaf 256))))) (.node (.leaf (2, (.node (.leaf 128) (.leaf 256)))) (.leaf (1, (.leaf 256)))))))))))

private def a8Len (a : ℕ) : ℕ := (a8Tree.get a).1

private def a8 (a b : ℕ) : ℕ :=
  if a = 256 then b
  else
    let e := a8Tree.get a
    if e.1 = 0 then 0 else e.2.get ((b - 1) % e.1)

private def checkA8Row (a : ℕ) : ℕ → Bool
  | 0 => true
  | b + 1 =>
    let x := a8 a (b + 1)
    (a8 a (b + 2) == a8 x (a + 1)) && decide (a < x) && decide (x ≤ 256) && checkA8Row a b

private def checkA8One (a : ℕ) : Bool :=
  let L := a8Len a
  decide (0 < L) && (a8 a 1 == a + 1) && checkA8Row a L

private def checkA8Range (lo : ℕ) : ℕ → Bool
  | 0 => true
  | k + 1 => checkA8One (lo + k) && checkA8Range lo k

private theorem checkA8_1 : checkA8Range 1 32 = true := by decide
private theorem checkA8_2 : checkA8Range 33 32 = true := by decide
private theorem checkA8_3 : checkA8Range 65 32 = true := by decide
private theorem checkA8_4 : checkA8Range 97 32 = true := by decide
private theorem checkA8_5 : checkA8Range 129 32 = true := by decide
private theorem checkA8_6 : checkA8Range 161 32 = true := by decide
private theorem checkA8_7 : checkA8Range 193 32 = true := by decide
private theorem checkA8_8 : checkA8Range 225 31 = true := by decide

private theorem checkA8Range_spec {lo len a : ℕ} (h : checkA8Range lo len = true)
    (hlo : lo ≤ a) (hhi : a < lo + len) : checkA8One a = true := by
  induction len with
  | zero => omega
  | succ k ih =>
    simp only [checkA8Range, Bool.and_eq_true] at h
    rcases Nat.lt_succ_iff_lt_or_eq.mp (show a < lo + k + 1 by omega) with hlt | rfl
    · exact ih h.2 hlt
    · exact h.1

private theorem checkA8All_spec {a : ℕ} (ha0 : 0 < a) (han : a ≤ 255) :
    0 < a8Len a ∧ a8 a 1 = a + 1 ∧ checkA8Row a (a8Len a) = true := by
  have h1 : checkA8One a = true := by
    by_cases h1 : a < 33
    · exact checkA8Range_spec checkA8_1 (by omega) h1
    · by_cases h2 : a < 65
      · exact checkA8Range_spec checkA8_2 (by omega) h2
      · by_cases h3 : a < 97
        · exact checkA8Range_spec checkA8_3 (by omega) h3
        · by_cases h4 : a < 129
          · exact checkA8Range_spec checkA8_4 (by omega) h4
          · by_cases h5 : a < 161
            · exact checkA8Range_spec checkA8_5 (by omega) h5
            · by_cases h6 : a < 193
              · exact checkA8Range_spec checkA8_6 (by omega) h6
              · by_cases h7 : a < 225
                · exact checkA8Range_spec checkA8_7 (by omega) h7
                · exact checkA8Range_spec checkA8_8 (by omega) (by omega)
  simp only [checkA8One, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h1
  exact ⟨h1.1.1, h1.1.2, h1.2⟩

private theorem checkA8Row_spec {a n b : ℕ} (h : checkA8Row a n = true) (hb : b < n) :
    a8 a (b + 2) = a8 (a8 a (b + 1)) (a + 1) ∧ a < a8 a (b + 1) ∧ a8 a (b + 1) ≤ 256 := by
  induction n with
  | zero => omega
  | succ n ih =>
    simp only [checkA8Row, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
    rcases Nat.lt_succ_iff_lt_or_eq.mp hb with hlt | rfl
    · exact ih h.2 hlt
    · exact ⟨h.1.1.1, h.1.1.2, h.1.2⟩

private theorem a8_mod_period {a b : ℕ} (ha : a ≠ 256) (hL : 0 < a8Len a) :
    a8 a (b + 1) = a8 a (b % a8Len a + 1) := by
  have hne : (a8Tree.get a).1 ≠ 0 := hL.ne'
  simp only [a8, a8Len, ha, ↓reduceIte, hne, Nat.add_sub_cancel, Nat.mod_mod]

private theorem a8_mod_period_succ {a b : ℕ} (ha : a ≠ 256) (hL : 0 < a8Len a) :
    a8 a (b + 2) = a8 a (b % a8Len a + 2) := by
  have hne : (a8Tree.get a).1 ≠ 0 := hL.ne'
  have h1 : (b + 1) % (a8Tree.get a).1 = (b % (a8Tree.get a).1 + 1) % (a8Tree.get a).1 := by
    simp [Nat.add_mod]
  simp only [a8, a8Len, ha, ↓reduceIte, hne]
  change (a8Tree.get a).2.get ((b + 1) % (a8Tree.get a).1) =
    (a8Tree.get a).2.get ((b % (a8Tree.get a).1 + 1) % (a8Tree.get a).1)
  rw [h1]

theorem a8_eq_value :
    ∀ a b, 0 < a → a ≤ 256 → 0 < b → b ≤ 256 → a8 a b = value 256 a b := by
  have hmain : ∀ k, k < 256 → ∀ b, 0 < b → b ≤ 256 → a8 (256 - k) b = value 256 (256 - k) b := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      intro hk b hb hb256
      cases k with
      | zero =>
        simp only [Nat.sub_zero, a8, ↓reduceIte]
        exact ((value_source 256).top hb hb256).symm
      | succ k =>
        set a := 256 - (k + 1)
        have ha_pos : 0 < a := by omega
        have ha_lt : a < 256 := by omega
        obtain ⟨hL, hfirst, hrow⟩ := checkA8All_spec ha_pos (by omega)
        induction b with
        | zero => omega
        | succ b ihb =>
          cases b with
          | zero =>
            rw [hfirst]
            exact ((value_source 256).first ha_pos ha_lt).symm
          | succ b =>
            have hmod : b % a8Len a < a8Len a := Nat.mod_lt b hL
            obtain ⟨hrec, hgt, hle⟩ := checkA8Row_spec hrow hmod
            rw [← a8_mod_period ha_lt.ne hL, ← a8_mod_period_succ ha_lt.ne hL] at hrec
            rw [← a8_mod_period ha_lt.ne hL] at hgt hle
            have hprev : a8 a (b + 1) = value 256 a (b + 1) := ihb (by omega) (by omega)
            rw [hrec]
            set x := a8 a (b + 1)
            have hk' : 256 - x < k + 1 := by omega
            have hk'256 : 256 - x < 256 := by omega
            have hsub : 256 - (256 - x) = x := by omega
            have hhi := ih (256 - x) hk' hk'256 (a + 1) (by omega) (by omega)
            rw [hsub] at hhi
            rw [hhi, hprev]
            exact ((value_source 256).next ha_pos ha_lt (by omega) (by omega)).symm
  intro a b ha ha256 hb hb256
  have h := hmain (256 - a) (by omega) b hb hb256
  have hsub : 256 - (256 - a) = a := by omega
  rwa [hsub] at h

/-- Pure kernel verification of `NoLowLiveEven 8`: all `a ∈ (0, 16)` are dead at `32` in `A_8`. -/
theorem no_low_live_eight : NoLowLiveEven 8 := by
  have hcheck : ∀ a : Fin 15, a8 (a.val + 1) 32 = 256 := by decide
  intro a ha ha16
  have ha16' : a < 16 := by simpa using ha16
  have h := hcheck ⟨a - 1, by omega⟩
  have heq : a - 1 + 1 = a := by omega
  rw [heq] at h
  have hv := a8_eq_value a 32 ha (by omega) (by decide) (by decide)
  simpa [show (2 : ℕ) ^ 8 = 256 by decide, show (2 : ℕ) ^ (8 - 3) = 32 by decide] using hv.symm.trans h

private def a9Tree : BTree (ℕ × BTree ℕ) :=
  (.node (.node (.node (.node (.node (.node (.node (.node (.leaf (0, .leaf 0)) (.leaf (256, (.node (.node (.node (.node (.node (.node (.node (.node (.leaf 129) (.leaf 385)) (.node (.leaf 193) (.leaf 449))) (.node (.node (.leaf 161) (.leaf 417)) (.node (.leaf 225) (.leaf 481)))) (.node (.node (.node (.leaf 145) (.leaf 401)) (.node (.leaf 209) (.leaf 465))) (.node (.node (.leaf 177) (.leaf 433)) (.node (.leaf 241) (.leaf 497))))) (.node (.node (.node (.node (.leaf 137) (.leaf 393)) (.node (.leaf 201) (.leaf 457))) (.node (.node (.leaf 169) (.leaf 425)) (.node (.leaf 233) (.leaf 489)))) (.node (.node (.node (.leaf 153) (.leaf 409)) (.node (.leaf 217) (.leaf 473))) (.node (.node (.leaf 185) (.leaf 441)) (.node (.leaf 249) (.leaf 505)))))) (.node (.node (.node (.node (.node (.leaf 133) (.leaf 389)) (.node (.leaf 197) (.leaf 453))) (.node (.node (.leaf 165) (.leaf 421)) (.node (.leaf 229) (.leaf 485)))) (.node (.node (.node (.leaf 149) (.leaf 405)) (.node (.leaf 213) (.leaf 469))) (.node (.node (.leaf 181) (.leaf 437)) (.node (.leaf 245) (.leaf 501))))) (.node (.node (.node (.node (.leaf 141) (.leaf 397)) (.node (.leaf 205) (.leaf 461))) (.node (.node (.leaf 173) (.leaf 429)) (.node (.leaf 237) (.leaf 493)))) (.node (.node (.node (.leaf 157) (.leaf 413)) (.node (.leaf 221) (.leaf 477))) (.node (.node (.leaf 189) (.leaf 445)) (.node (.leaf 253) (.leaf 509))))))) (.node (.node (.node (.node (.node (.node (.leaf 131) (.leaf 387)) (.node (.leaf 195) (.leaf 451))) (.node (.node (.leaf 163) (.leaf 419)) (.node (.leaf 227) (.leaf 483)))) (.node (.node (.node (.leaf 147) (.leaf 403)) (.node (.leaf 211) (.leaf 467))) (.node (.node (.leaf 179) (.leaf 435)) (.node (.leaf 243) (.leaf 499))))) (.node (.node (.node (.node (.leaf 139) (.leaf 395)) (.node (.leaf 203) (.leaf 459))) (.node (.node (.leaf 171) (.leaf 427)) (.node (.leaf 235) (.leaf 491)))) (.node (.node (.node (.leaf 155) (.leaf 411)) (.node (.leaf 219) (.leaf 475))) (.node (.node (.leaf 187) (.leaf 443)) (.node (.leaf 251) (.leaf 507)))))) (.node (.node (.node (.node (.node (.leaf 135) (.leaf 391)) (.node (.leaf 199) (.leaf 455))) (.node (.node (.leaf 167) (.leaf 423)) (.node (.leaf 231) (.leaf 487)))) (.node (.node (.node (.leaf 151) (.leaf 407)) (.node (.leaf 215) (.leaf 471))) (.node (.node (.leaf 183) (.leaf 439)) (.node (.leaf 247) (.leaf 503))))) (.node (.node (.node (.node (.leaf 143) (.leaf 399)) (.node (.leaf 207) (.leaf 463))) (.node (.node (.leaf 175) (.leaf 431)) (.node (.leaf 239) (.leaf 495)))) (.node (.node (.node (.leaf 159) (.leaf 415)) (.node (.leaf 223) (.leaf 479))) (.node (.node (.leaf 191) (.leaf 447)) (.node (.leaf 255) (.leaf 511)))))))) (.node (.node (.node (.node (.node (.node (.node (.leaf 130) (.leaf 386)) (.node (.leaf 194) (.leaf 450))) (.node (.node (.leaf 162) (.leaf 418)) (.node (.leaf 226) (.leaf 482)))) (.node (.node (.node (.leaf 146) (.leaf 402)) (.node (.leaf 210) (.leaf 466))) (.node (.node (.leaf 178) (.leaf 434)) (.node (.leaf 242) (.leaf 498))))) (.node (.node (.node (.node (.leaf 138) (.leaf 394)) (.node (.leaf 202) (.leaf 458))) (.node (.node (.leaf 170) (.leaf 426)) (.node (.leaf 234) (.leaf 490)))) (.node (.node (.node (.leaf 154) (.leaf 410)) (.node (.leaf 218) (.leaf 474))) (.node (.node (.leaf 186) (.leaf 442)) (.node (.leaf 250) (.leaf 506)))))) (.node (.node (.node (.node (.node (.leaf 134) (.leaf 390)) (.node (.leaf 198) (.leaf 454))) (.node (.node (.leaf 166) (.leaf 422)) (.node (.leaf 230) (.leaf 486)))) (.node (.node (.node (.leaf 150) (.leaf 406)) (.node (.leaf 214) (.leaf 470))) (.node (.node (.leaf 182) (.leaf 438)) (.node (.leaf 246) (.leaf 502))))) (.node (.node (.node (.node (.leaf 142) (.leaf 398)) (.node (.leaf 206) (.leaf 462))) (.node (.node (.leaf 174) (.leaf 430)) (.node (.leaf 238) (.leaf 494)))) (.node (.node (.node (.leaf 158) (.leaf 414)) (.node (.leaf 222) (.leaf 478))) (.node (.node (.leaf 190) (.leaf 446)) (.node (.leaf 254) (.leaf 510))))))) (.node (.node (.node (.node (.node (.node (.leaf 132) (.leaf 388)) (.node (.leaf 196) (.leaf 452))) (.node (.node (.leaf 164) (.leaf 420)) (.node (.leaf 228) (.leaf 484)))) (.node (.node (.node (.leaf 148) (.leaf 404)) (.node (.leaf 212) (.leaf 468))) (.node (.node (.leaf 180) (.leaf 436)) (.node (.leaf 244) (.leaf 500))))) (.node (.node (.node (.node (.leaf 140) (.leaf 396)) (.node (.leaf 204) (.leaf 460))) (.node (.node (.leaf 172) (.leaf 428)) (.node (.leaf 236) (.leaf 492)))) (.node (.node (.node (.leaf 156) (.leaf 412)) (.node (.leaf 220) (.leaf 476))) (.node (.node (.leaf 188) (.leaf 444)) (.node (.leaf 252) (.leaf 508)))))) (.node (.node (.node (.node (.node (.leaf 136) (.leaf 392)) (.node (.leaf 200) (.leaf 456))) (.node (.node (.leaf 168) (.leaf 424)) (.node (.leaf 232) (.leaf 488)))) (.node (.node (.node (.leaf 152) (.leaf 408)) (.node (.leaf 216) (.leaf 472))) (.node (.node (.leaf 184) (.leaf 440)) (.node (.leaf 248) (.leaf 504))))) (.node (.node (.node (.node (.leaf 144) (.leaf 400)) (.node (.leaf 208) (.leaf 464))) (.node (.node (.leaf 176) (.leaf 432)) (.node (.leaf 240) (.leaf 496)))) (.node (.node (.node (.leaf 160) (.leaf 416)) (.node (.leaf 224) (.leaf 480))) (.node (.node (.leaf 192) (.leaf 448)) (.node (.leaf 256) (.leaf 512)))))))))))) (.node (.leaf (256, (.node (.node (.node (.node (.node (.node (.node (.node (.leaf 65) (.leaf 321)) (.node (.leaf 193) (.leaf 449))) (.node (.node (.leaf 97) (.leaf 353)) (.node (.leaf 225) (.leaf 481)))) (.node (.node (.node (.leaf 81) (.leaf 337)) (.node (.leaf 209) (.leaf 465))) (.node (.node (.leaf 113) (.leaf 369)) (.node (.leaf 241) (.leaf 497))))) (.node (.node (.node (.node (.leaf 73) (.leaf 329)) (.node (.leaf 201) (.leaf 457))) (.node (.node (.leaf 105) (.leaf 361)) (.node (.leaf 233) (.leaf 489)))) (.node (.node (.node (.leaf 89) (.leaf 345)) (.node (.leaf 217) (.leaf 473))) (.node (.node (.leaf 121) (.leaf 377)) (.node (.leaf 249) (.leaf 505)))))) (.node (.node (.node (.node (.node (.leaf 69) (.leaf 325)) (.node (.leaf 197) (.leaf 453))) (.node (.node (.leaf 101) (.leaf 357)) (.node (.leaf 229) (.leaf 485)))) (.node (.node (.node (.leaf 85) (.leaf 341)) (.node (.leaf 213) (.leaf 469))) (.node (.node (.leaf 117) (.leaf 373)) (.node (.leaf 245) (.leaf 501))))) (.node (.node (.node (.node (.leaf 77) (.leaf 333)) (.node (.leaf 205) (.leaf 461))) (.node (.node (.leaf 109) (.leaf 365)) (.node (.leaf 237) (.leaf 493)))) (.node (.node (.node (.leaf 93) (.leaf 349)) (.node (.leaf 221) (.leaf 477))) (.node (.node (.leaf 125) (.leaf 381)) (.node (.leaf 253) (.leaf 509))))))) (.node (.node (.node (.node (.node (.node (.leaf 67) (.leaf 323)) (.node (.leaf 195) (.leaf 451))) (.node (.node (.leaf 99) (.leaf 355)) (.node (.leaf 227) (.leaf 483)))) (.node (.node (.node (.leaf 83) (.leaf 339)) (.node (.leaf 211) (.leaf 467))) (.node (.node (.leaf 115) (.leaf 371)) (.node (.leaf 243) (.leaf 499))))) (.node (.node (.node (.node (.leaf 75) (.leaf 331)) (.node (.leaf 203) (.leaf 459))) (.node (.node (.leaf 107) (.leaf 363)) (.node (.leaf 235) (.leaf 491)))) (.node (.node (.node (.leaf 91) (.leaf 347)) (.node (.leaf 219) (.leaf 475))) (.node (.node (.leaf 123) (.leaf 379)) (.node (.leaf 251) (.leaf 507)))))) (.node (.node (.node (.node (.node (.leaf 71) (.leaf 327)) (.node (.leaf 199) (.leaf 455))) (.node (.node (.leaf 103) (.leaf 359)) (.node (.leaf 231) (.leaf 487)))) (.node (.node (.node (.leaf 87) (.leaf 343)) (.node (.leaf 215) (.leaf 471))) (.node (.node (.leaf 119) (.leaf 375)) (.node (.leaf 247) (.leaf 503))))) (.node (.node (.node (.node (.leaf 79) (.leaf 335)) (.node (.leaf 207) (.leaf 463))) (.node (.node (.leaf 111) (.leaf 367)) (.node (.leaf 239) (.leaf 495)))) (.node (.node (.node (.leaf 95) (.leaf 351)) (.node (.leaf 223) (.leaf 479))) (.node (.node (.leaf 127) (.leaf 383)) (.node (.leaf 255) (.leaf 511)))))))) (.node (.node (.node (.node (.node (.node (.node (.leaf 66) (.leaf 322)) (.node (.leaf 194) (.leaf 450))) (.node (.node (.leaf 98) (.leaf 354)) (.node (.leaf 226) (.leaf 482)))) (.node (.node (.node (.leaf 82) (.leaf 338)) (.node (.leaf 210) (.leaf 466))) (.node (.node (.leaf 114) (.leaf 370)) (.node (.leaf 242) (.leaf 498))))) (.node (.node (.node (.node (.leaf 74) (.leaf 330)) (.node (.leaf 202) (.leaf 458))) (.node (.node (.leaf 106) (.leaf 362)) (.node (.leaf 234) (.leaf 490)))) (.node (.node (.node (.leaf 90) (.leaf 346)) (.node (.leaf 218) (.leaf 474))) (.node (.node (.leaf 122) (.leaf 378)) (.node (.leaf 250) (.leaf 506)))))) (.node (.node (.node (.node (.node (.leaf 70) (.leaf 326)) (.node (.leaf 198) (.leaf 454))) (.node (.node (.leaf 102) (.leaf 358)) (.node (.leaf 230) (.leaf 486)))) (.node (.node (.node (.leaf 86) (.leaf 342)) (.node (.leaf 214) (.leaf 470))) (.node (.node (.leaf 118) (.leaf 374)) (.node (.leaf 246) (.leaf 502))))) (.node (.node (.node (.node (.leaf 78) (.leaf 334)) (.node (.leaf 206) (.leaf 462))) (.node (.node (.leaf 110) (.leaf 366)) (.node (.leaf 238) (.leaf 494)))) (.node (.node (.node (.leaf 94) (.leaf 350)) (.node (.leaf 222) (.leaf 478))) (.node (.node (.leaf 126) (.leaf 382)) (.node (.leaf 254) (.leaf 510))))))) (.node (.node (.node (.node (.node (.node (.leaf 68) (.leaf 324)) (.node (.leaf 196) (.leaf 452))) (.node (.node (.leaf 100) (.leaf 356)) (.node (.leaf 228) (.leaf 484)))) (.node (.node (.node (.leaf 84) (.leaf 340)) (.node (.leaf 212) (.leaf 468))) (.node (.node (.leaf 116) (.leaf 372)) (.node (.leaf 244) (.leaf 500))))) (.node (.node (.node (.node (.leaf 76) (.leaf 332)) (.node (.leaf 204) (.leaf 460))) (.node (.node (.leaf 108) (.leaf 364)) (.node (.leaf 236) (.leaf 492)))) (.node (.node (.node (.leaf 92) (.leaf 348)) (.node (.leaf 220) (.leaf 476))) (.node (.node (.leaf 124) (.leaf 380)) (.node (.leaf 252) (.leaf 508)))))) (.node (.node (.node (.node (.node (.leaf 72) (.leaf 328)) (.node (.leaf 200) (.leaf 456))) (.node (.node (.leaf 104) (.leaf 360)) (.node (.leaf 232) (.leaf 488)))) (.node (.node (.node (.leaf 88) (.leaf 344)) (.node (.leaf 216) (.leaf 472))) (.node (.node (.leaf 120) (.leaf 376)) (.node (.leaf 248) (.leaf 504))))) (.node (.node (.node (.node (.leaf 80) (.leaf 336)) (.node (.leaf 208) (.leaf 464))) (.node (.node (.leaf 112) (.leaf 368)) (.node (.leaf 240) (.leaf 496)))) (.node (.node (.node (.leaf 96) (.leaf 352)) (.node (.leaf 224) (.leaf 480))) (.node (.node (.leaf 128) (.leaf 384)) (.node (.leaf 256) (.leaf 512))))))))))) (.leaf (128, (.node (.node (.node (.node (.node (.node (.node (.leaf 193) (.leaf 449)) (.node (.leaf 225) (.leaf 481))) (.node (.node (.leaf 209) (.leaf 465)) (.node (.leaf 241) (.leaf 497)))) (.node (.node (.node (.leaf 201) (.leaf 457)) (.node (.leaf 233) (.leaf 489))) (.node (.node (.leaf 217) (.leaf 473)) (.node (.leaf 249) (.leaf 505))))) (.node (.node (.node (.node (.leaf 197) (.leaf 453)) (.node (.leaf 229) (.leaf 485))) (.node (.node (.leaf 213) (.leaf 469)) (.node (.leaf 245) (.leaf 501)))) (.node (.node (.node (.leaf 205) (.leaf 461)) (.node (.leaf 237) (.leaf 493))) (.node (.node (.leaf 221) (.leaf 477)) (.node (.leaf 253) (.leaf 509)))))) (.node (.node (.node (.node (.node (.leaf 195) (.leaf 451)) (.node (.leaf 227) (.leaf 483))) (.node (.node (.leaf 211) (.leaf 467)) (.node (.leaf 243) (.leaf 499)))) (.node (.node (.node (.leaf 203) (.leaf 459)) (.node (.leaf 235) (.leaf 491))) (.node (.node (.leaf 219) (.leaf 475)) (.node (.leaf 251) (.leaf 507))))) (.node (.node (.node (.node (.leaf 199) (.leaf 455)) (.node (.leaf 231) (.leaf 487))) (.node (.node (.leaf 215) (.leaf 471)) (.node (.leaf 247) (.leaf 503)))) (.node (.node (.node (.leaf 207) (.leaf 463)) (.node (.leaf 239) (.leaf 495))) (.node (.node (.leaf 223) (.leaf 479)) (.node (.leaf 255) (.leaf 511))))))) (.node (.node (.node (.node (.node (.node (.leaf 194) (.leaf 450)) (.node (.leaf 226) (.leaf 482))) (.node (.node (.leaf 210) (.leaf 466)) (.node (.leaf 242) (.leaf 498)))) (.node (.node (.node (.leaf 202) (.leaf 458)) (.node (.leaf 234) (.leaf 490))) (.node (.node (.leaf 218) (.leaf 474)) (.node (.leaf 250) (.leaf 506))))) (.node (.node (.node (.node (.leaf 198) (.leaf 454)) (.node (.leaf 230) (.leaf 486))) (.node (.node (.leaf 214) (.leaf 470)) (.node (.leaf 246) (.leaf 502)))) (.node (.node (.node (.leaf 206) (.leaf 462)) (.node (.leaf 238) (.leaf 494))) (.node (.node (.leaf 222) (.leaf 478)) (.node (.leaf 254) (.leaf 510)))))) (.node (.node (.node (.node (.node (.leaf 196) (.leaf 452)) (.node (.leaf 228) (.leaf 484))) (.node (.node (.leaf 212) (.leaf 468)) (.node (.leaf 244) (.leaf 500)))) (.node (.node (.node (.leaf 204) (.leaf 460)) (.node (.leaf 236) (.leaf 492))) (.node (.node (.leaf 220) (.leaf 476)) (.node (.leaf 252) (.leaf 508))))) (.node (.node (.node (.node (.leaf 200) (.leaf 456)) (.node (.leaf 232) (.leaf 488))) (.node (.node (.leaf 216) (.leaf 472)) (.node (.leaf 248) (.leaf 504)))) (.node (.node (.node (.leaf 208) (.leaf 464)) (.node (.leaf 240) (.leaf 496))) (.node (.node (.leaf 224) (.leaf 480)) (.node (.leaf 256) (.leaf 512)))))))))))) (.node (.node (.leaf (128, (.node (.node (.node (.node (.node (.node (.node (.leaf 33) (.leaf 289)) (.node (.leaf 225) (.leaf 481))) (.node (.node (.leaf 177) (.leaf 433)) (.node (.leaf 241) (.leaf 497)))) (.node (.node (.node (.leaf 41) (.leaf 297)) (.node (.leaf 233) (.leaf 489))) (.node (.node (.leaf 185) (.leaf 441)) (.node (.leaf 249) (.leaf 505))))) (.node (.node (.node (.node (.leaf 37) (.leaf 293)) (.node (.leaf 229) (.leaf 485))) (.node (.node (.leaf 181) (.leaf 437)) (.node (.leaf 245) (.leaf 501)))) (.node (.node (.node (.leaf 45) (.leaf 301)) (.node (.leaf 237) (.leaf 493))) (.node (.node (.leaf 189) (.leaf 445)) (.node (.leaf 253) (.leaf 509)))))) (.node (.node (.node (.node (.node (.leaf 35) (.leaf 291)) (.node (.leaf 227) (.leaf 483))) (.node (.node (.leaf 179) (.leaf 435)) (.node (.leaf 243) (.leaf 499)))) (.node (.node (.node (.leaf 43) (.leaf 299)) (.node (.leaf 235) (.leaf 491))) (.node (.node (.leaf 187) (.leaf 443)) (.node (.leaf 251) (.leaf 507))))) (.node (.node (.node (.node (.leaf 39) (.leaf 295)) (.node (.leaf 231) (.leaf 487))) (.node (.node (.leaf 183) (.leaf 439)) (.node (.leaf 247) (.leaf 503)))) (.node (.node (.node (.leaf 47) (.leaf 303)) (.node (.leaf 239) (.leaf 495))) (.node (.node (.leaf 191) (.leaf 447)) (.node (.leaf 255) (.leaf 511))))))) (.node (.node (.node (.node (.node (.node (.leaf 34) (.leaf 290)) (.node (.leaf 226) (.leaf 482))) (.node (.node (.leaf 178) (.leaf 434)) (.node (.leaf 242) (.leaf 498)))) (.node (.node (.node (.leaf 42) (.leaf 298)) (.node (.leaf 234) (.leaf 490))) (.node (.node (.leaf 186) (.leaf 442)) (.node (.leaf 250) (.leaf 506))))) (.node (.node (.node (.node (.leaf 38) (.leaf 294)) (.node (.leaf 230) (.leaf 486))) (.node (.node (.leaf 182) (.leaf 438)) (.node (.leaf 246) (.leaf 502)))) (.node (.node (.node (.leaf 46) (.leaf 302)) (.node (.leaf 238) (.leaf 494))) (.node (.node (.leaf 190) (.leaf 446)) (.node (.leaf 254) (.leaf 510)))))) (.node (.node (.node (.node (.node (.leaf 36) (.leaf 292)) (.node (.leaf 228) (.leaf 484))) (.node (.node (.leaf 180) (.leaf 436)) (.node (.leaf 244) (.leaf 500)))) (.node (.node (.node (.leaf 44) (.leaf 300)) (.node (.leaf 236) (.leaf 492))) (.node (.node (.leaf 188) (.leaf 444)) (.node (.leaf 252) (.leaf 508))))) (.node (.node (.node (.node (.leaf 40) (.leaf 296)) (.node (.leaf 232) (.leaf 488))) (.node (.node (.leaf 184) (.leaf 440)) (.node (.leaf 248) (.leaf 504)))) (.node (.node (.node (.leaf 48) (.leaf 304)) (.node (.leaf 240) (.leaf 496))) (.node (.node (.leaf 192) (.leaf 448)) (.node (.leaf 256) (.leaf 512)))))))))) (.leaf (64, (.node (.node (.node (.node (.node (.node (.leaf 161) (.leaf 481)) (.node (.leaf 433) (.leaf 497))) (.node (.node (.leaf 169) (.leaf 489)) (.node (.leaf 441) (.leaf 505)))) (.node (.node (.node (.leaf 165) (.leaf 485)) (.node (.leaf 437) (.leaf 501))) (.node (.node (.leaf 173) (.leaf 493)) (.node (.leaf 445) (.leaf 509))))) (.node (.node (.node (.node (.leaf 163) (.leaf 483)) (.node (.leaf 435) (.leaf 499))) (.node (.node (.leaf 171) (.leaf 491)) (.node (.leaf 443) (.leaf 507)))) (.node (.node (.node (.leaf 167) (.leaf 487)) (.node (.leaf 439) (.leaf 503))) (.node (.node (.leaf 175) (.leaf 495)) (.node (.leaf 447) (.leaf 511)))))) (.node (.node (.node (.node (.node (.leaf 162) (.leaf 482)) (.node (.leaf 434) (.leaf 498))) (.node (.node (.leaf 170) (.leaf 490)) (.node (.leaf 442) (.leaf 506)))) (.node (.node (.node (.leaf 166) (.leaf 486)) (.node (.leaf 438) (.leaf 502))) (.node (.node (.leaf 174) (.leaf 494)) (.node (.leaf 446) (.leaf 510))))) (.node (.node (.node (.node (.leaf 164) (.leaf 484)) (.node (.leaf 436) (.leaf 500))) (.node (.node (.leaf 172) (.leaf 492)) (.node (.leaf 444) (.leaf 508)))) (.node (.node (.node (.leaf 168) (.leaf 488)) (.node (.leaf 440) (.leaf 504))) (.node (.node (.leaf 176) (.leaf 496)) (.node (.leaf 448) (.leaf 512)))))))))) (.node (.leaf (64, (.node (.node (.node (.node (.node (.node (.leaf 97) (.leaf 481)) (.node (.leaf 369) (.leaf 497))) (.node (.node (.leaf 105) (.leaf 489)) (.node (.leaf 377) (.leaf 505)))) (.node (.node (.node (.leaf 101) (.leaf 485)) (.node (.leaf 373) (.leaf 501))) (.node (.node (.leaf 109) (.leaf 493)) (.node (.leaf 381) (.leaf 509))))) (.node (.node (.node (.node (.leaf 99) (.leaf 483)) (.node (.leaf 371) (.leaf 499))) (.node (.node (.leaf 107) (.leaf 491)) (.node (.leaf 379) (.leaf 507)))) (.node (.node (.node (.leaf 103) (.leaf 487)) (.node (.leaf 375) (.leaf 503))) (.node (.node (.leaf 111) (.leaf 495)) (.node (.leaf 383) (.leaf 511)))))) (.node (.node (.node (.node (.node (.leaf 98) (.leaf 482)) (.node (.leaf 370) (.leaf 498))) (.node (.node (.leaf 106) (.leaf 490)) (.node (.leaf 378) (.leaf 506)))) (.node (.node (.node (.leaf 102) (.leaf 486)) (.node (.leaf 374) (.leaf 502))) (.node (.node (.leaf 110) (.leaf 494)) (.node (.leaf 382) (.leaf 510))))) (.node (.node (.node (.node (.leaf 100) (.leaf 484)) (.node (.leaf 372) (.leaf 500))) (.node (.node (.leaf 108) (.leaf 492)) (.node (.leaf 380) (.leaf 508)))) (.node (.node (.node (.leaf 104) (.leaf 488)) (.node (.leaf 376) (.leaf 504))) (.node (.node (.leaf 112) (.leaf 496)) (.node (.leaf 384) (.leaf 512))))))))) (.leaf (64, (.node (.node (.node (.node (.node (.node (.leaf 225) (.leaf 481)) (.node (.leaf 241) (.leaf 497))) (.node (.node (.leaf 233) (.leaf 489)) (.node (.leaf 249) (.leaf 505)))) (.node (.node (.node (.leaf 229) (.leaf 485)) (.node (.leaf 245) (.leaf 501))) (.node (.node (.leaf 237) (.leaf 493)) (.node (.leaf 253) (.leaf 509))))) (.node (.node (.node (.node (.leaf 227) (.leaf 483)) (.node (.leaf 243) (.leaf 499))) (.node (.node (.leaf 235) (.leaf 491)) (.node (.leaf 251) (.leaf 507)))) (.node (.node (.node (.leaf 231) (.leaf 487)) (.node (.leaf 247) (.leaf 503))) (.node (.node (.leaf 239) (.leaf 495)) (.node (.leaf 255) (.leaf 511)))))) (.node (.node (.node (.node (.node (.leaf 226) (.leaf 482)) (.node (.leaf 242) (.leaf 498))) (.node (.node (.leaf 234) (.leaf 490)) (.node (.leaf 250) (.leaf 506)))) (.node (.node (.node (.leaf 230) (.leaf 486)) (.node (.leaf 246) (.leaf 502))) (.node (.node (.leaf 238) (.leaf 494)) (.node (.leaf 254) (.leaf 510))))) (.node (.node (.node (.node (.leaf 228) (.leaf 484)) (.node (.leaf 244) (.leaf 500))) (.node (.node (.leaf 236) (.leaf 492)) (.node (.leaf 252) (.leaf 508)))) (.node (.node (.node (.leaf 232) (.leaf 488)) (.node (.leaf 248) (.leaf 504))) (.node (.node (.leaf 240) (.leaf 496)) (.node (.leaf 256) (.leaf 512)))))))))))) (.node (.node (.node (.leaf (128, (.node (.node (.node (.node (.node (.node (.node (.leaf 17) (.leaf 273)) (.node (.leaf 209) (.leaf 465))) (.node (.node (.leaf 177) (.leaf 433)) (.node (.leaf 241) (.leaf 497)))) (.node (.node (.node (.leaf 25) (.leaf 281)) (.node (.leaf 217) (.leaf 473))) (.node (.node (.leaf 185) (.leaf 441)) (.node (.leaf 249) (.leaf 505))))) (.node (.node (.node (.node (.leaf 21) (.leaf 277)) (.node (.leaf 213) (.leaf 469))) (.node (.node (.leaf 181) (.leaf 437)) (.node (.leaf 245) (.leaf 501)))) (.node (.node (.node (.leaf 29) (.leaf 285)) (.node (.leaf 221) (.leaf 477))) (.node (.node (.leaf 189) (.leaf 445)) (.node (.leaf 253) (.leaf 509)))))) (.node (.node (.node (.node (.node (.leaf 19) (.leaf 275)) (.node (.leaf 211) (.leaf 467))) (.node (.node (.leaf 179) (.leaf 435)) (.node (.leaf 243) (.leaf 499)))) (.node (.node (.node (.leaf 27) (.leaf 283)) (.node (.leaf 219) (.leaf 475))) (.node (.node (.leaf 187) (.leaf 443)) (.node (.leaf 251) (.leaf 507))))) (.node (.node (.node (.node (.leaf 23) (.leaf 279)) (.node (.leaf 215) (.leaf 471))) (.node (.node (.leaf 183) (.leaf 439)) (.node (.leaf 247) (.leaf 503)))) (.node (.node (.node (.leaf 31) (.leaf 287)) (.node (.leaf 223) (.leaf 479))) (.node (.node (.leaf 191) (.leaf 447)) (.node (.leaf 255) (.leaf 511))))))) (.node (.node (.node (.node (.node (.node (.leaf 18) (.leaf 274)) (.node (.leaf 210) (.leaf 466))) (.node (.node (.leaf 178) (.leaf 434)) (.node (.leaf 242) (.leaf 498)))) (.node (.node (.node (.leaf 26) (.leaf 282)) (.node (.leaf 218) (.leaf 474))) (.node (.node (.leaf 186) (.leaf 442)) (.node (.leaf 250) (.leaf 506))))) (.node (.node (.node (.node (.leaf 22) (.leaf 278)) (.node (.leaf 214) (.leaf 470))) (.node (.node (.leaf 182) (.leaf 438)) (.node (.leaf 246) (.leaf 502)))) (.node (.node (.node (.leaf 30) (.leaf 286)) (.node (.leaf 222) (.leaf 478))) (.node (.node (.leaf 190) (.leaf 446)) (.node (.leaf 254) (.leaf 510)))))) (.node (.node (.node (.node (.node (.leaf 20) (.leaf 276)) (.node (.leaf 212) (.leaf 468))) (.node (.node (.leaf 180) (.leaf 436)) (.node (.leaf 244) (.leaf 500)))) (.node (.node (.node (.leaf 28) (.leaf 284)) (.node (.leaf 220) (.leaf 476))) (.node (.node (.leaf 188) (.leaf 444)) (.node (.leaf 252) (.leaf 508))))) (.node (.node (.node (.node (.leaf 24) (.leaf 280)) (.node (.leaf 216) (.leaf 472))) (.node (.node (.leaf 184) (.leaf 440)) (.node (.leaf 248) (.leaf 504)))) (.node (.node (.node (.leaf 32) (.leaf 288)) (.node (.leaf 224) (.leaf 480))) (.node (.node (.leaf 192) (.leaf 448)) (.node (.leaf 256) (.leaf 512)))))))))) (.leaf (64, (.node (.node (.node (.node (.node (.node (.leaf 145) (.leaf 465)) (.node (.leaf 433) (.leaf 497))) (.node (.node (.leaf 153) (.leaf 473)) (.node (.leaf 441) (.leaf 505)))) (.node (.node (.node (.leaf 149) (.leaf 469)) (.node (.leaf 437) (.leaf 501))) (.node (.node (.leaf 157) (.leaf 477)) (.node (.leaf 445) (.leaf 509))))) (.node (.node (.node (.node (.leaf 147) (.leaf 467)) (.node (.leaf 435) (.leaf 499))) (.node (.node (.leaf 155) (.leaf 475)) (.node (.leaf 443) (.leaf 507)))) (.node (.node (.node (.leaf 151) (.leaf 471)) (.node (.leaf 439) (.leaf 503))) (.node (.node (.leaf 159) (.leaf 479)) (.node (.leaf 447) (.leaf 511)))))) (.node (.node (.node (.node (.node (.leaf 146) (.leaf 466)) (.node (.leaf 434) (.leaf 498))) (.node (.node (.leaf 154) (.leaf 474)) (.node (.leaf 442) (.leaf 506)))) (.node (.node (.node (.leaf 150) (.leaf 470)) (.node (.leaf 438) (.leaf 502))) (.node (.node (.leaf 158) (.leaf 478)) (.node (.leaf 446) (.leaf 510))))) (.node (.node (.node (.node (.leaf 148) (.leaf 468)) (.node (.leaf 436) (.leaf 500))) (.node (.node (.leaf 156) (.leaf 476)) (.node (.leaf 444) (.leaf 508)))) (.node (.node (.node (.leaf 152) (.leaf 472)) (.node (.leaf 440) (.leaf 504))) (.node (.node (.leaf 160) (.leaf 480)) (.node (.leaf 448) (.leaf 512)))))))))) (.node (.leaf (64, (.node (.node (.node (.node (.node (.node (.leaf 81) (.leaf 465)) (.node (.leaf 369) (.leaf 497))) (.node (.node (.leaf 89) (.leaf 473)) (.node (.leaf 377) (.leaf 505)))) (.node (.node (.node (.leaf 85) (.leaf 469)) (.node (.leaf 373) (.leaf 501))) (.node (.node (.leaf 93) (.leaf 477)) (.node (.leaf 381) (.leaf 509))))) (.node (.node (.node (.node (.leaf 83) (.leaf 467)) (.node (.leaf 371) (.leaf 499))) (.node (.node (.leaf 91) (.leaf 475)) (.node (.leaf 379) (.leaf 507)))) (.node (.node (.node (.leaf 87) (.leaf 471)) (.node (.leaf 375) (.leaf 503))) (.node (.node (.leaf 95) (.leaf 479)) (.node (.leaf 383) (.leaf 511)))))) (.node (.node (.node (.node (.node (.leaf 82) (.leaf 466)) (.node (.leaf 370) (.leaf 498))) (.node (.node (.leaf 90) (.leaf 474)) (.node (.leaf 378) (.leaf 506)))) (.node (.node (.node (.leaf 86) (.leaf 470)) (.node (.leaf 374) (.leaf 502))) (.node (.node (.leaf 94) (.leaf 478)) (.node (.leaf 382) (.leaf 510))))) (.node (.node (.node (.node (.leaf 84) (.leaf 468)) (.node (.leaf 372) (.leaf 500))) (.node (.node (.leaf 92) (.leaf 476)) (.node (.leaf 380) (.leaf 508)))) (.node (.node (.node (.leaf 88) (.leaf 472)) (.node (.leaf 376) (.leaf 504))) (.node (.node (.leaf 96) (.leaf 480)) (.node (.leaf 384) (.leaf 512))))))))) (.leaf (64, (.node (.node (.node (.node (.node (.node (.leaf 209) (.leaf 465)) (.node (.leaf 241) (.leaf 497))) (.node (.node (.leaf 217) (.leaf 473)) (.node (.leaf 249) (.leaf 505)))) (.node (.node (.node (.leaf 213) (.leaf 469)) (.node (.leaf 245) (.leaf 501))) (.node (.node (.leaf 221) (.leaf 477)) (.node (.leaf 253) (.leaf 509))))) (.node (.node (.node (.node (.leaf 211) (.leaf 467)) (.node (.leaf 243) (.leaf 499))) (.node (.node (.leaf 219) (.leaf 475)) (.node (.leaf 251) (.leaf 507)))) (.node (.node (.node (.leaf 215) (.leaf 471)) (.node (.leaf 247) (.leaf 503))) (.node (.node (.leaf 223) (.leaf 479)) (.node (.leaf 255) (.leaf 511)))))) (.node (.node (.node (.node (.node (.leaf 210) (.leaf 466)) (.node (.leaf 242) (.leaf 498))) (.node (.node (.leaf 218) (.leaf 474)) (.node (.leaf 250) (.leaf 506)))) (.node (.node (.node (.leaf 214) (.leaf 470)) (.node (.leaf 246) (.leaf 502))) (.node (.node (.leaf 222) (.leaf 478)) (.node (.leaf 254) (.leaf 510))))) (.node (.node (.node (.node (.leaf 212) (.leaf 468)) (.node (.leaf 244) (.leaf 500))) (.node (.node (.leaf 220) (.leaf 476)) (.node (.leaf 252) (.leaf 508)))) (.node (.node (.node (.leaf 216) (.leaf 472)) (.node (.leaf 248) (.leaf 504))) (.node (.node (.leaf 224) (.leaf 480)) (.node (.leaf 256) (.leaf 512))))))))))) (.node (.node (.leaf (128, (.node (.node (.node (.node (.node (.node (.node (.leaf 49) (.leaf 305)) (.node (.leaf 177) (.leaf 433))) (.node (.node (.leaf 113) (.leaf 369)) (.node (.leaf 241) (.leaf 497)))) (.node (.node (.node (.leaf 57) (.leaf 313)) (.node (.leaf 185) (.leaf 441))) (.node (.node (.leaf 121) (.leaf 377)) (.node (.leaf 249) (.leaf 505))))) (.node (.node (.node (.node (.leaf 53) (.leaf 309)) (.node (.leaf 181) (.leaf 437))) (.node (.node (.leaf 117) (.leaf 373)) (.node (.leaf 245) (.leaf 501)))) (.node (.node (.node (.leaf 61) (.leaf 317)) (.node (.leaf 189) (.leaf 445))) (.node (.node (.leaf 125) (.leaf 381)) (.node (.leaf 253) (.leaf 509)))))) (.node (.node (.node (.node (.node (.leaf 51) (.leaf 307)) (.node (.leaf 179) (.leaf 435))) (.node (.node (.leaf 115) (.leaf 371)) (.node (.leaf 243) (.leaf 499)))) (.node (.node (.node (.leaf 59) (.leaf 315)) (.node (.leaf 187) (.leaf 443))) (.node (.node (.leaf 123) (.leaf 379)) (.node (.leaf 251) (.leaf 507))))) (.node (.node (.node (.node (.leaf 55) (.leaf 311)) (.node (.leaf 183) (.leaf 439))) (.node (.node (.leaf 119) (.leaf 375)) (.node (.leaf 247) (.leaf 503)))) (.node (.node (.node (.leaf 63) (.leaf 319)) (.node (.leaf 191) (.leaf 447))) (.node (.node (.leaf 127) (.leaf 383)) (.node (.leaf 255) (.leaf 511))))))) (.node (.node (.node (.node (.node (.node (.leaf 50) (.leaf 306)) (.node (.leaf 178) (.leaf 434))) (.node (.node (.leaf 114) (.leaf 370)) (.node (.leaf 242) (.leaf 498)))) (.node (.node (.node (.leaf 58) (.leaf 314)) (.node (.leaf 186) (.leaf 442))) (.node (.node (.leaf 122) (.leaf 378)) (.node (.leaf 250) (.leaf 506))))) (.node (.node (.node (.node (.leaf 54) (.leaf 310)) (.node (.leaf 182) (.leaf 438))) (.node (.node (.leaf 118) (.leaf 374)) (.node (.leaf 246) (.leaf 502)))) (.node (.node (.node (.leaf 62) (.leaf 318)) (.node (.leaf 190) (.leaf 446))) (.node (.node (.leaf 126) (.leaf 382)) (.node (.leaf 254) (.leaf 510)))))) (.node (.node (.node (.node (.node (.leaf 52) (.leaf 308)) (.node (.leaf 180) (.leaf 436))) (.node (.node (.leaf 116) (.leaf 372)) (.node (.leaf 244) (.leaf 500)))) (.node (.node (.node (.leaf 60) (.leaf 316)) (.node (.leaf 188) (.leaf 444))) (.node (.node (.leaf 124) (.leaf 380)) (.node (.leaf 252) (.leaf 508))))) (.node (.node (.node (.node (.leaf 56) (.leaf 312)) (.node (.leaf 184) (.leaf 440))) (.node (.node (.leaf 120) (.leaf 376)) (.node (.leaf 248) (.leaf 504)))) (.node (.node (.node (.leaf 64) (.leaf 320)) (.node (.leaf 192) (.leaf 448))) (.node (.node (.leaf 128) (.leaf 384)) (.node (.leaf 256) (.leaf 512)))))))))) (.leaf (64, (.node (.node (.node (.node (.node (.node (.leaf 177) (.leaf 433)) (.node (.leaf 241) (.leaf 497))) (.node (.node (.leaf 185) (.leaf 441)) (.node (.leaf 249) (.leaf 505)))) (.node (.node (.node (.leaf 181) (.leaf 437)) (.node (.leaf 245) (.leaf 501))) (.node (.node (.leaf 189) (.leaf 445)) (.node (.leaf 253) (.leaf 509))))) (.node (.node (.node (.node (.leaf 179) (.leaf 435)) (.node (.leaf 243) (.leaf 499))) (.node (.node (.leaf 187) (.leaf 443)) (.node (.leaf 251) (.leaf 507)))) (.node (.node (.node (.leaf 183) (.leaf 439)) (.node (.leaf 247) (.leaf 503))) (.node (.node (.leaf 191) (.leaf 447)) (.node (.leaf 255) (.leaf 511)))))) (.node (.node (.node (.node (.node (.leaf 178) (.leaf 434)) (.node (.leaf 242) (.leaf 498))) (.node (.node (.leaf 186) (.leaf 442)) (.node (.leaf 250) (.leaf 506)))) (.node (.node (.node (.leaf 182) (.leaf 438)) (.node (.leaf 246) (.leaf 502))) (.node (.node (.leaf 190) (.leaf 446)) (.node (.leaf 254) (.leaf 510))))) (.node (.node (.node (.node (.leaf 180) (.leaf 436)) (.node (.leaf 244) (.leaf 500))) (.node (.node (.leaf 188) (.leaf 444)) (.node (.leaf 252) (.leaf 508)))) (.node (.node (.node (.leaf 184) (.leaf 440)) (.node (.leaf 248) (.leaf 504))) (.node (.node (.leaf 192) (.leaf 448)) (.node (.leaf 256) (.leaf 512)))))))))) (.node (.leaf (64, (.node (.node (.node (.node (.node (.node (.leaf 113) (.leaf 369)) (.node (.leaf 241) (.leaf 497))) (.node (.node (.leaf 121) (.leaf 377)) (.node (.leaf 249) (.leaf 505)))) (.node (.node (.node (.leaf 117) (.leaf 373)) (.node (.leaf 245) (.leaf 501))) (.node (.node (.leaf 125) (.leaf 381)) (.node (.leaf 253) (.leaf 509))))) (.node (.node (.node (.node (.leaf 115) (.leaf 371)) (.node (.leaf 243) (.leaf 499))) (.node (.node (.leaf 123) (.leaf 379)) (.node (.leaf 251) (.leaf 507)))) (.node (.node (.node (.leaf 119) (.leaf 375)) (.node (.leaf 247) (.leaf 503))) (.node (.node (.leaf 127) (.leaf 383)) (.node (.leaf 255) (.leaf 511)))))) (.node (.node (.node (.node (.node (.leaf 114) (.leaf 370)) (.node (.leaf 242) (.leaf 498))) (.node (.node (.leaf 122) (.leaf 378)) (.node (.leaf 250) (.leaf 506)))) (.node (.node (.node (.leaf 118) (.leaf 374)) (.node (.leaf 246) (.leaf 502))) (.node (.node (.leaf 126) (.leaf 382)) (.node (.leaf 254) (.leaf 510))))) (.node (.node (.node (.node (.leaf 116) (.leaf 372)) (.node (.leaf 244) (.leaf 500))) (.node (.node (.leaf 124) (.leaf 380)) (.node (.leaf 252) (.leaf 508)))) (.node (.node (.node (.leaf 120) (.leaf 376)) (.node (.leaf 248) (.leaf 504))) (.node (.node (.leaf 128) (.leaf 384)) (.node (.leaf 256) (.leaf 512))))))))) (.leaf (32, (.node (.node (.node (.node (.node (.leaf 241) (.leaf 497)) (.node (.leaf 249) (.leaf 505))) (.node (.node (.leaf 245) (.leaf 501)) (.node (.leaf 253) (.leaf 509)))) (.node (.node (.node (.leaf 243) (.leaf 499)) (.node (.leaf 251) (.leaf 507))) (.node (.node (.leaf 247) (.leaf 503)) (.node (.leaf 255) (.leaf 511))))) (.node (.node (.node (.node (.leaf 242) (.leaf 498)) (.node (.leaf 250) (.leaf 506))) (.node (.node (.leaf 246) (.leaf 502)) (.node (.leaf 254) (.leaf 510)))) (.node (.node (.node (.leaf 244) (.leaf 500)) (.node (.leaf 252) (.leaf 508))) (.node (.node (.leaf 248) (.leaf 504)) (.node (.leaf 256) (.leaf 512)))))))))))) (.node (.node (.node (.node (.leaf (0, .leaf 0)) (.leaf (16, (.node (.node (.node (.node (.leaf 137) (.leaf 505)) (.node (.leaf 493) (.leaf 509))) (.node (.node (.leaf 139) (.leaf 507)) (.node (.leaf 495) (.leaf 511)))) (.node (.node (.node (.leaf 138) (.leaf 506)) (.node (.leaf 494) (.leaf 510))) (.node (.node (.leaf 140) (.leaf 508)) (.node (.leaf 496) (.leaf 512)))))))) (.node (.leaf (16, (.node (.node (.node (.node (.leaf 73) (.leaf 505)) (.node (.leaf 493) (.leaf 509))) (.node (.node (.leaf 75) (.leaf 507)) (.node (.leaf 495) (.leaf 511)))) (.node (.node (.node (.leaf 74) (.leaf 506)) (.node (.leaf 494) (.leaf 510))) (.node (.node (.leaf 76) (.leaf 508)) (.node (.leaf 496) (.leaf 512))))))) (.leaf (16, (.node (.node (.node (.node (.leaf 201) (.leaf 505)) (.node (.leaf 493) (.leaf 509))) (.node (.node (.leaf 203) (.leaf 507)) (.node (.leaf 495) (.leaf 511)))) (.node (.node (.node (.leaf 202) (.leaf 506)) (.node (.leaf 494) (.leaf 510))) (.node (.node (.leaf 204) (.leaf 508)) (.node (.leaf 496) (.leaf 512))))))))) (.node (.node (.leaf (16, (.node (.node (.node (.node (.leaf 41) (.leaf 505)) (.node (.leaf 493) (.leaf 509))) (.node (.node (.leaf 43) (.leaf 507)) (.node (.leaf 495) (.leaf 511)))) (.node (.node (.node (.leaf 42) (.leaf 506)) (.node (.leaf 494) (.leaf 510))) (.node (.node (.leaf 44) (.leaf 508)) (.node (.leaf 496) (.leaf 512))))))) (.leaf (16, (.node (.node (.node (.node (.leaf 169) (.leaf 505)) (.node (.leaf 493) (.leaf 509))) (.node (.node (.leaf 171) (.leaf 507)) (.node (.leaf 495) (.leaf 511)))) (.node (.node (.node (.leaf 170) (.leaf 506)) (.node (.leaf 494) (.leaf 510))) (.node (.node (.leaf 172) (.leaf 508)) (.node (.leaf 496) (.leaf 512)))))))) (.node (.leaf (16, (.node (.node (.node (.node (.leaf 105) (.leaf 505)) (.node (.leaf 493) (.leaf 509))) (.node (.node (.leaf 107) (.leaf 507)) (.node (.leaf 495) (.leaf 511)))) (.node (.node (.node (.leaf 106) (.leaf 506)) (.node (.leaf 494) (.leaf 510))) (.node (.node (.leaf 108) (.leaf 508)) (.node (.leaf 496) (.leaf 512))))))) (.leaf (16, (.node (.node (.node (.node (.leaf 233) (.leaf 505)) (.node (.leaf 493) (.leaf 509))) (.node (.node (.leaf 235) (.leaf 507)) (.node (.leaf 495) (.leaf 511)))) (.node (.node (.node (.leaf 234) (.leaf 506)) (.node (.leaf 494) (.leaf 510))) (.node (.node (.leaf 236) (.leaf 508)) (.node (.leaf 496) (.leaf 512)))))))))) (.node (.node (.node (.leaf (16, (.node (.node (.node (.node (.leaf 25) (.leaf 505)) (.node (.leaf 477) (.leaf 509))) (.node (.node (.leaf 27) (.leaf 507)) (.node (.leaf 479) (.leaf 511)))) (.node (.node (.node (.leaf 26) (.leaf 506)) (.node (.leaf 478) (.leaf 510))) (.node (.node (.leaf 28) (.leaf 508)) (.node (.leaf 480) (.leaf 512))))))) (.leaf (16, (.node (.node (.node (.node (.leaf 153) (.leaf 505)) (.node (.leaf 477) (.leaf 509))) (.node (.node (.leaf 155) (.leaf 507)) (.node (.leaf 479) (.leaf 511)))) (.node (.node (.node (.leaf 154) (.leaf 506)) (.node (.leaf 478) (.leaf 510))) (.node (.node (.leaf 156) (.leaf 508)) (.node (.leaf 480) (.leaf 512)))))))) (.node (.leaf (16, (.node (.node (.node (.node (.leaf 89) (.leaf 505)) (.node (.leaf 477) (.leaf 509))) (.node (.node (.leaf 91) (.leaf 507)) (.node (.leaf 479) (.leaf 511)))) (.node (.node (.node (.leaf 90) (.leaf 506)) (.node (.leaf 478) (.leaf 510))) (.node (.node (.leaf 92) (.leaf 508)) (.node (.leaf 480) (.leaf 512))))))) (.leaf (16, (.node (.node (.node (.node (.leaf 217) (.leaf 505)) (.node (.leaf 477) (.leaf 509))) (.node (.node (.leaf 219) (.leaf 507)) (.node (.leaf 479) (.leaf 511)))) (.node (.node (.node (.leaf 218) (.leaf 506)) (.node (.leaf 478) (.leaf 510))) (.node (.node (.leaf 220) (.leaf 508)) (.node (.leaf 480) (.leaf 512))))))))) (.node (.node (.leaf (16, (.node (.node (.node (.node (.leaf 57) (.leaf 505)) (.node (.leaf 445) (.leaf 509))) (.node (.node (.leaf 59) (.leaf 507)) (.node (.leaf 447) (.leaf 511)))) (.node (.node (.node (.leaf 58) (.leaf 506)) (.node (.leaf 446) (.leaf 510))) (.node (.node (.leaf 60) (.leaf 508)) (.node (.leaf 448) (.leaf 512))))))) (.leaf (16, (.node (.node (.node (.node (.leaf 185) (.leaf 505)) (.node (.leaf 445) (.leaf 509))) (.node (.node (.leaf 187) (.leaf 507)) (.node (.leaf 447) (.leaf 511)))) (.node (.node (.node (.leaf 186) (.leaf 506)) (.node (.leaf 446) (.leaf 510))) (.node (.node (.leaf 188) (.leaf 508)) (.node (.leaf 448) (.leaf 512)))))))) (.node (.leaf (16, (.node (.node (.node (.node (.leaf 121) (.leaf 505)) (.node (.leaf 381) (.leaf 509))) (.node (.node (.leaf 123) (.leaf 507)) (.node (.leaf 383) (.leaf 511)))) (.node (.node (.node (.leaf 122) (.leaf 506)) (.node (.leaf 382) (.leaf 510))) (.node (.node (.leaf 124) (.leaf 508)) (.node (.leaf 384) (.leaf 512))))))) (.leaf (16, (.node (.node (.node (.node (.leaf 249) (.leaf 505)) (.node (.leaf 253) (.leaf 509))) (.node (.node (.leaf 251) (.leaf 507)) (.node (.leaf 255) (.leaf 511)))) (.node (.node (.node (.leaf 250) (.leaf 506)) (.node (.leaf 254) (.leaf 510))) (.node (.node (.leaf 252) (.leaf 508)) (.node (.leaf 256) (.leaf 512)))))))))))) (.node (.node (.node (.node (.node (.leaf (0, .leaf 0)) (.leaf (16, (.node (.node (.node (.node (.leaf 133) (.leaf 501)) (.node (.leaf 493) (.leaf 509))) (.node (.node (.leaf 135) (.leaf 503)) (.node (.leaf 495) (.leaf 511)))) (.node (.node (.node (.leaf 134) (.leaf 502)) (.node (.leaf 494) (.leaf 510))) (.node (.node (.leaf 136) (.leaf 504)) (.node (.leaf 496) (.leaf 512)))))))) (.node (.leaf (16, (.node (.node (.node (.node (.leaf 69) (.leaf 501)) (.node (.leaf 493) (.leaf 509))) (.node (.node (.leaf 71) (.leaf 503)) (.node (.leaf 495) (.leaf 511)))) (.node (.node (.node (.leaf 70) (.leaf 502)) (.node (.leaf 494) (.leaf 510))) (.node (.node (.leaf 72) (.leaf 504)) (.node (.leaf 496) (.leaf 512))))))) (.leaf (16, (.node (.node (.node (.node (.leaf 197) (.leaf 501)) (.node (.leaf 493) (.leaf 509))) (.node (.node (.leaf 199) (.leaf 503)) (.node (.leaf 495) (.leaf 511)))) (.node (.node (.node (.leaf 198) (.leaf 502)) (.node (.leaf 494) (.leaf 510))) (.node (.node (.leaf 200) (.leaf 504)) (.node (.leaf 496) (.leaf 512))))))))) (.node (.node (.leaf (16, (.node (.node (.node (.node (.leaf 37) (.leaf 501)) (.node (.leaf 493) (.leaf 509))) (.node (.node (.leaf 39) (.leaf 503)) (.node (.leaf 495) (.leaf 511)))) (.node (.node (.node (.leaf 38) (.leaf 502)) (.node (.leaf 494) (.leaf 510))) (.node (.node (.leaf 40) (.leaf 504)) (.node (.leaf 496) (.leaf 512))))))) (.leaf (16, (.node (.node (.node (.node (.leaf 165) (.leaf 501)) (.node (.leaf 493) (.leaf 509))) (.node (.node (.leaf 167) (.leaf 503)) (.node (.leaf 495) (.leaf 511)))) (.node (.node (.node (.leaf 166) (.leaf 502)) (.node (.leaf 494) (.leaf 510))) (.node (.node (.leaf 168) (.leaf 504)) (.node (.leaf 496) (.leaf 512)))))))) (.node (.leaf (16, (.node (.node (.node (.node (.leaf 101) (.leaf 501)) (.node (.leaf 493) (.leaf 509))) (.node (.node (.leaf 103) (.leaf 503)) (.node (.leaf 495) (.leaf 511)))) (.node (.node (.node (.leaf 102) (.leaf 502)) (.node (.leaf 494) (.leaf 510))) (.node (.node (.leaf 104) (.leaf 504)) (.node (.leaf 496) (.leaf 512))))))) (.leaf (16, (.node (.node (.node (.node (.leaf 229) (.leaf 501)) (.node (.leaf 493) (.leaf 509))) (.node (.node (.leaf 231) (.leaf 503)) (.node (.leaf 495) (.leaf 511)))) (.node (.node (.node (.leaf 230) (.leaf 502)) (.node (.leaf 494) (.leaf 510))) (.node (.node (.leaf 232) (.leaf 504)) (.node (.leaf 496) (.leaf 512)))))))))) (.node (.node (.node (.leaf (16, (.node (.node (.node (.node (.leaf 21) (.leaf 501)) (.node (.leaf 477) (.leaf 509))) (.node (.node (.leaf 23) (.leaf 503)) (.node (.leaf 479) (.leaf 511)))) (.node (.node (.node (.leaf 22) (.leaf 502)) (.node (.leaf 478) (.leaf 510))) (.node (.node (.leaf 24) (.leaf 504)) (.node (.leaf 480) (.leaf 512))))))) (.leaf (16, (.node (.node (.node (.node (.leaf 149) (.leaf 501)) (.node (.leaf 477) (.leaf 509))) (.node (.node (.leaf 151) (.leaf 503)) (.node (.leaf 479) (.leaf 511)))) (.node (.node (.node (.leaf 150) (.leaf 502)) (.node (.leaf 478) (.leaf 510))) (.node (.node (.leaf 152) (.leaf 504)) (.node (.leaf 480) (.leaf 512)))))))) (.node (.leaf (16, (.node (.node (.node (.node (.leaf 85) (.leaf 501)) (.node (.leaf 477) (.leaf 509))) (.node (.node (.leaf 87) (.leaf 503)) (.node (.leaf 479) (.leaf 511)))) (.node (.node (.node (.leaf 86) (.leaf 502)) (.node (.leaf 478) (.leaf 510))) (.node (.node (.leaf 88) (.leaf 504)) (.node (.leaf 480) (.leaf 512))))))) (.leaf (16, (.node (.node (.node (.node (.leaf 213) (.leaf 501)) (.node (.leaf 477) (.leaf 509))) (.node (.node (.leaf 215) (.leaf 503)) (.node (.leaf 479) (.leaf 511)))) (.node (.node (.node (.leaf 214) (.leaf 502)) (.node (.leaf 478) (.leaf 510))) (.node (.node (.leaf 216) (.leaf 504)) (.node (.leaf 480) (.leaf 512))))))))) (.node (.node (.leaf (16, (.node (.node (.node (.node (.leaf 53) (.leaf 501)) (.node (.leaf 445) (.leaf 509))) (.node (.node (.leaf 55) (.leaf 503)) (.node (.leaf 447) (.leaf 511)))) (.node (.node (.node (.leaf 54) (.leaf 502)) (.node (.leaf 446) (.leaf 510))) (.node (.node (.leaf 56) (.leaf 504)) (.node (.leaf 448) (.leaf 512))))))) (.leaf (16, (.node (.node (.node (.node (.leaf 181) (.leaf 501)) (.node (.leaf 445) (.leaf 509))) (.node (.node (.leaf 183) (.leaf 503)) (.node (.leaf 447) (.leaf 511)))) (.node (.node (.node (.leaf 182) (.leaf 502)) (.node (.leaf 446) (.leaf 510))) (.node (.node (.leaf 184) (.leaf 504)) (.node (.leaf 448) (.leaf 512)))))))) (.node (.leaf (16, (.node (.node (.node (.node (.leaf 117) (.leaf 501)) (.node (.leaf 381) (.leaf 509))) (.node (.node (.leaf 119) (.leaf 503)) (.node (.leaf 383) (.leaf 511)))) (.node (.node (.node (.leaf 118) (.leaf 502)) (.node (.leaf 382) (.leaf 510))) (.node (.node (.leaf 120) (.leaf 504)) (.node (.leaf 384) (.leaf 512))))))) (.leaf (16, (.node (.node (.node (.node (.leaf 245) (.leaf 501)) (.node (.leaf 253) (.leaf 509))) (.node (.node (.leaf 247) (.leaf 503)) (.node (.leaf 255) (.leaf 511)))) (.node (.node (.node (.leaf 246) (.leaf 502)) (.node (.leaf 254) (.leaf 510))) (.node (.node (.leaf 248) (.leaf 504)) (.node (.leaf 256) (.leaf 512))))))))))) (.node (.node (.node (.node (.leaf (0, .leaf 0)) (.leaf (16, (.node (.node (.node (.node (.leaf 141) (.leaf 493)) (.node (.leaf 477) (.leaf 509))) (.node (.node (.leaf 143) (.leaf 495)) (.node (.leaf 479) (.leaf 511)))) (.node (.node (.node (.leaf 142) (.leaf 494)) (.node (.leaf 478) (.leaf 510))) (.node (.node (.leaf 464) (.leaf 496)) (.node (.leaf 480) (.leaf 512)))))))) (.node (.leaf (16, (.node (.node (.node (.node (.leaf 77) (.leaf 493)) (.node (.leaf 477) (.leaf 509))) (.node (.node (.leaf 79) (.leaf 495)) (.node (.leaf 479) (.leaf 511)))) (.node (.node (.node (.leaf 78) (.leaf 494)) (.node (.leaf 478) (.leaf 510))) (.node (.node (.leaf 464) (.leaf 496)) (.node (.leaf 480) (.leaf 512))))))) (.leaf (16, (.node (.node (.node (.node (.leaf 205) (.leaf 493)) (.node (.leaf 477) (.leaf 509))) (.node (.node (.leaf 207) (.leaf 495)) (.node (.leaf 479) (.leaf 511)))) (.node (.node (.node (.leaf 206) (.leaf 494)) (.node (.leaf 478) (.leaf 510))) (.node (.node (.leaf 464) (.leaf 496)) (.node (.leaf 480) (.leaf 512))))))))) (.node (.node (.leaf (16, (.node (.node (.node (.node (.leaf 45) (.leaf 493)) (.node (.leaf 445) (.leaf 509))) (.node (.node (.leaf 47) (.leaf 495)) (.node (.leaf 447) (.leaf 511)))) (.node (.node (.node (.leaf 46) (.leaf 494)) (.node (.leaf 446) (.leaf 510))) (.node (.node (.leaf 304) (.leaf 496)) (.node (.leaf 448) (.leaf 512))))))) (.leaf (16, (.node (.node (.node (.node (.leaf 173) (.leaf 493)) (.node (.leaf 445) (.leaf 509))) (.node (.node (.leaf 175) (.leaf 495)) (.node (.leaf 447) (.leaf 511)))) (.node (.node (.node (.leaf 174) (.leaf 494)) (.node (.leaf 446) (.leaf 510))) (.node (.node (.leaf 176) (.leaf 496)) (.node (.leaf 448) (.leaf 512)))))))) (.node (.leaf (16, (.node (.node (.node (.node (.leaf 109) (.leaf 493)) (.node (.leaf 381) (.leaf 509))) (.node (.node (.leaf 111) (.leaf 495)) (.node (.leaf 383) (.leaf 511)))) (.node (.node (.node (.leaf 110) (.leaf 494)) (.node (.leaf 382) (.leaf 510))) (.node (.node (.leaf 112) (.leaf 496)) (.node (.leaf 384) (.leaf 512))))))) (.leaf (16, (.node (.node (.node (.node (.leaf 237) (.leaf 493)) (.node (.leaf 253) (.leaf 509))) (.node (.node (.leaf 239) (.leaf 495)) (.node (.leaf 255) (.leaf 511)))) (.node (.node (.node (.leaf 238) (.leaf 494)) (.node (.leaf 254) (.leaf 510))) (.node (.node (.leaf 240) (.leaf 496)) (.node (.leaf 256) (.leaf 512)))))))))) (.node (.node (.node (.leaf (16, (.node (.node (.node (.node (.leaf 29) (.leaf 477)) (.node (.leaf 445) (.leaf 509))) (.node (.node (.leaf 31) (.leaf 479)) (.node (.leaf 447) (.leaf 511)))) (.node (.node (.node (.leaf 30) (.leaf 478)) (.node (.leaf 446) (.leaf 510))) (.node (.node (.leaf 288) (.leaf 480)) (.node (.leaf 448) (.leaf 512))))))) (.leaf (16, (.node (.node (.node (.node (.leaf 157) (.leaf 477)) (.node (.leaf 445) (.leaf 509))) (.node (.node (.leaf 159) (.leaf 479)) (.node (.leaf 447) (.leaf 511)))) (.node (.node (.node (.leaf 158) (.leaf 478)) (.node (.leaf 446) (.leaf 510))) (.node (.node (.leaf 160) (.leaf 480)) (.node (.leaf 448) (.leaf 512)))))))) (.node (.leaf (16, (.node (.node (.node (.node (.leaf 93) (.leaf 477)) (.node (.leaf 381) (.leaf 509))) (.node (.node (.leaf 95) (.leaf 479)) (.node (.leaf 383) (.leaf 511)))) (.node (.node (.node (.leaf 94) (.leaf 478)) (.node (.leaf 382) (.leaf 510))) (.node (.node (.leaf 96) (.leaf 480)) (.node (.leaf 384) (.leaf 512))))))) (.leaf (16, (.node (.node (.node (.node (.leaf 221) (.leaf 477)) (.node (.leaf 253) (.leaf 509))) (.node (.node (.leaf 223) (.leaf 479)) (.node (.leaf 255) (.leaf 511)))) (.node (.node (.node (.leaf 222) (.leaf 478)) (.node (.leaf 254) (.leaf 510))) (.node (.node (.leaf 224) (.leaf 480)) (.node (.leaf 256) (.leaf 512))))))))) (.node (.node (.leaf (16, (.node (.node (.node (.node (.leaf 61) (.leaf 445)) (.node (.leaf 381) (.leaf 509))) (.node (.node (.leaf 63) (.leaf 447)) (.node (.leaf 383) (.leaf 511)))) (.node (.node (.node (.leaf 62) (.leaf 446)) (.node (.leaf 382) (.leaf 510))) (.node (.node (.leaf 320) (.leaf 448)) (.node (.leaf 384) (.leaf 512))))))) (.leaf (16, (.node (.node (.node (.node (.leaf 189) (.leaf 445)) (.node (.leaf 253) (.leaf 509))) (.node (.node (.leaf 191) (.leaf 447)) (.node (.leaf 255) (.leaf 511)))) (.node (.node (.node (.leaf 190) (.leaf 446)) (.node (.leaf 254) (.leaf 510))) (.node (.node (.leaf 192) (.leaf 448)) (.node (.leaf 256) (.leaf 512)))))))) (.node (.leaf (16, (.node (.node (.node (.node (.leaf 125) (.leaf 381)) (.node (.leaf 253) (.leaf 509))) (.node (.node (.leaf 127) (.leaf 383)) (.node (.leaf 255) (.leaf 511)))) (.node (.node (.node (.leaf 126) (.leaf 382)) (.node (.leaf 254) (.leaf 510))) (.node (.node (.leaf 128) (.leaf 384)) (.node (.leaf 256) (.leaf 512))))))) (.leaf (8, (.node (.node (.node (.leaf 253) (.leaf 509)) (.node (.leaf 255) (.leaf 511))) (.node (.node (.leaf 254) (.leaf 510)) (.node (.leaf 256) (.leaf 512)))))))))))) (.node (.node (.node (.node (.node (.node (.leaf (0, .leaf 0)) (.leaf (16, (.node (.node (.node (.node (.leaf 131) (.leaf 451)) (.node (.leaf 179) (.leaf 499))) (.node (.node (.leaf 143) (.leaf 463)) (.node (.leaf 191) (.leaf 511)))) (.node (.node (.node (.leaf 140) (.leaf 460)) (.node (.leaf 188) (.leaf 508))) (.node (.node (.leaf 176) (.leaf 496)) (.node (.leaf 448) (.leaf 512)))))))) (.node (.leaf (16, (.node (.node (.node (.node (.leaf 67) (.leaf 451)) (.node (.leaf 115) (.leaf 499))) (.node (.node (.leaf 79) (.leaf 463)) (.node (.leaf 127) (.leaf 511)))) (.node (.node (.node (.leaf 76) (.leaf 460)) (.node (.leaf 124) (.leaf 508))) (.node (.node (.leaf 112) (.leaf 496)) (.node (.leaf 384) (.leaf 512))))))) (.leaf (16, (.node (.node (.node (.node (.leaf 195) (.leaf 451)) (.node (.leaf 243) (.leaf 499))) (.node (.node (.leaf 207) (.leaf 463)) (.node (.leaf 255) (.leaf 511)))) (.node (.node (.node (.leaf 204) (.leaf 460)) (.node (.leaf 252) (.leaf 508))) (.node (.node (.leaf 240) (.leaf 496)) (.node (.leaf 256) (.leaf 512))))))))) (.node (.node (.leaf (16, (.node (.node (.node (.node (.leaf 35) (.leaf 291)) (.node (.leaf 243) (.leaf 499))) (.node (.node (.leaf 47) (.leaf 303)) (.node (.leaf 255) (.leaf 511)))) (.node (.node (.node (.leaf 44) (.leaf 300)) (.node (.leaf 252) (.leaf 508))) (.node (.node (.leaf 240) (.leaf 496)) (.node (.leaf 256) (.leaf 512))))))) (.leaf (8, (.node (.node (.node (.leaf 163) (.leaf 499)) (.node (.leaf 175) (.leaf 511))) (.node (.node (.leaf 172) (.leaf 508)) (.node (.leaf 496) (.leaf 512))))))) (.node (.leaf (8, (.node (.node (.node (.leaf 99) (.leaf 499)) (.node (.leaf 111) (.leaf 511))) (.node (.node (.leaf 108) (.leaf 508)) (.node (.leaf 496) (.leaf 512)))))) (.leaf (8, (.node (.node (.node (.leaf 227) (.leaf 499)) (.node (.leaf 239) (.leaf 511))) (.node (.node (.leaf 236) (.leaf 508)) (.node (.leaf 496) (.leaf 512))))))))) (.node (.node (.node (.leaf (16, (.node (.node (.node (.node (.leaf 19) (.leaf 275)) (.node (.leaf 243) (.leaf 499))) (.node (.node (.leaf 31) (.leaf 287)) (.node (.leaf 255) (.leaf 511)))) (.node (.node (.node (.leaf 28) (.leaf 284)) (.node (.leaf 252) (.leaf 508))) (.node (.node (.leaf 224) (.leaf 480)) (.node (.leaf 256) (.leaf 512))))))) (.leaf (8, (.node (.node (.node (.leaf 147) (.leaf 499)) (.node (.leaf 159) (.leaf 511))) (.node (.node (.leaf 156) (.leaf 508)) (.node (.leaf 480) (.leaf 512))))))) (.node (.leaf (8, (.node (.node (.node (.leaf 83) (.leaf 499)) (.node (.leaf 95) (.leaf 511))) (.node (.node (.leaf 92) (.leaf 508)) (.node (.leaf 480) (.leaf 512)))))) (.leaf (8, (.node (.node (.node (.leaf 211) (.leaf 499)) (.node (.leaf 223) (.leaf 511))) (.node (.node (.leaf 220) (.leaf 508)) (.node (.leaf 480) (.leaf 512)))))))) (.node (.node (.leaf (16, (.node (.node (.node (.node (.leaf 51) (.leaf 307)) (.node (.leaf 243) (.leaf 499))) (.node (.node (.leaf 63) (.leaf 319)) (.node (.leaf 255) (.leaf 511)))) (.node (.node (.node (.leaf 60) (.leaf 316)) (.node (.leaf 252) (.leaf 508))) (.node (.node (.leaf 192) (.leaf 448)) (.node (.leaf 256) (.leaf 512))))))) (.leaf (8, (.node (.node (.node (.leaf 179) (.leaf 499)) (.node (.leaf 191) (.leaf 511))) (.node (.node (.leaf 188) (.leaf 508)) (.node (.leaf 448) (.leaf 512))))))) (.node (.leaf (8, (.node (.node (.node (.leaf 115) (.leaf 499)) (.node (.leaf 127) (.leaf 511))) (.node (.node (.leaf 124) (.leaf 508)) (.node (.leaf 384) (.leaf 512)))))) (.leaf (8, (.node (.node (.node (.leaf 243) (.leaf 499)) (.node (.leaf 255) (.leaf 511))) (.node (.node (.leaf 252) (.leaf 508)) (.node (.leaf 256) (.leaf 512)))))))))) (.node (.node (.node (.node (.leaf (0, .leaf 0)) (.leaf (4, (.node (.node (.leaf 139) (.leaf 511)) (.node (.leaf 508) (.leaf 512)))))) (.node (.leaf (4, (.node (.node (.leaf 75) (.leaf 511)) (.node (.leaf 508) (.leaf 512))))) (.leaf (4, (.node (.node (.leaf 203) (.leaf 511)) (.node (.leaf 508) (.leaf 512))))))) (.node (.node (.leaf (4, (.node (.node (.leaf 43) (.leaf 511)) (.node (.leaf 508) (.leaf 512))))) (.leaf (4, (.node (.node (.leaf 171) (.leaf 511)) (.node (.leaf 508) (.leaf 512)))))) (.node (.leaf (4, (.node (.node (.leaf 107) (.leaf 511)) (.node (.leaf 508) (.leaf 512))))) (.leaf (4, (.node (.node (.leaf 235) (.leaf 511)) (.node (.leaf 508) (.leaf 512)))))))) (.node (.node (.node (.leaf (4, (.node (.node (.leaf 27) (.leaf 511)) (.node (.leaf 508) (.leaf 512))))) (.leaf (4, (.node (.node (.leaf 155) (.leaf 511)) (.node (.leaf 508) (.leaf 512)))))) (.node (.leaf (4, (.node (.node (.leaf 91) (.leaf 511)) (.node (.leaf 508) (.leaf 512))))) (.leaf (4, (.node (.node (.leaf 219) (.leaf 511)) (.node (.leaf 508) (.leaf 512))))))) (.node (.node (.leaf (4, (.node (.node (.leaf 59) (.leaf 511)) (.node (.leaf 508) (.leaf 512))))) (.leaf (4, (.node (.node (.leaf 187) (.leaf 511)) (.node (.leaf 508) (.leaf 512)))))) (.node (.leaf (4, (.node (.node (.leaf 123) (.leaf 511)) (.node (.leaf 508) (.leaf 512))))) (.leaf (4, (.node (.node (.leaf 251) (.leaf 511)) (.node (.leaf 508) (.leaf 512)))))))))) (.node (.node (.node (.node (.node (.leaf (0, .leaf 0)) (.leaf (4, (.node (.node (.leaf 135) (.leaf 511)) (.node (.leaf 504) (.leaf 512)))))) (.node (.leaf (4, (.node (.node (.leaf 71) (.leaf 511)) (.node (.leaf 504) (.leaf 512))))) (.leaf (4, (.node (.node (.leaf 199) (.leaf 511)) (.node (.leaf 504) (.leaf 512))))))) (.node (.node (.leaf (4, (.node (.node (.leaf 39) (.leaf 511)) (.node (.leaf 504) (.leaf 512))))) (.leaf (4, (.node (.node (.leaf 167) (.leaf 511)) (.node (.leaf 504) (.leaf 512)))))) (.node (.leaf (4, (.node (.node (.leaf 103) (.leaf 511)) (.node (.leaf 504) (.leaf 512))))) (.leaf (4, (.node (.node (.leaf 231) (.leaf 511)) (.node (.leaf 504) (.leaf 512)))))))) (.node (.node (.node (.leaf (4, (.node (.node (.leaf 23) (.leaf 511)) (.node (.leaf 504) (.leaf 512))))) (.leaf (4, (.node (.node (.leaf 151) (.leaf 511)) (.node (.leaf 504) (.leaf 512)))))) (.node (.leaf (4, (.node (.node (.leaf 87) (.leaf 511)) (.node (.leaf 504) (.leaf 512))))) (.leaf (4, (.node (.node (.leaf 215) (.leaf 511)) (.node (.leaf 504) (.leaf 512))))))) (.node (.node (.leaf (4, (.node (.node (.leaf 55) (.leaf 511)) (.node (.leaf 504) (.leaf 512))))) (.leaf (4, (.node (.node (.leaf 183) (.leaf 511)) (.node (.leaf 504) (.leaf 512)))))) (.node (.leaf (4, (.node (.node (.leaf 119) (.leaf 511)) (.node (.leaf 504) (.leaf 512))))) (.leaf (4, (.node (.node (.leaf 247) (.leaf 511)) (.node (.leaf 504) (.leaf 512))))))))) (.node (.node (.node (.node (.leaf (0, .leaf 0)) (.leaf (4, (.node (.node (.leaf 143) (.leaf 511)) (.node (.leaf 496) (.leaf 512)))))) (.node (.leaf (4, (.node (.node (.leaf 79) (.leaf 511)) (.node (.leaf 496) (.leaf 512))))) (.leaf (4, (.node (.node (.leaf 207) (.leaf 511)) (.node (.leaf 496) (.leaf 512))))))) (.node (.node (.leaf (4, (.node (.node (.leaf 47) (.leaf 511)) (.node (.leaf 496) (.leaf 512))))) (.leaf (4, (.node (.node (.leaf 175) (.leaf 511)) (.node (.leaf 496) (.leaf 512)))))) (.node (.leaf (4, (.node (.node (.leaf 111) (.leaf 511)) (.node (.leaf 496) (.leaf 512))))) (.leaf (4, (.node (.node (.leaf 239) (.leaf 511)) (.node (.leaf 496) (.leaf 512)))))))) (.node (.node (.node (.leaf (4, (.node (.node (.leaf 31) (.leaf 511)) (.node (.leaf 480) (.leaf 512))))) (.leaf (4, (.node (.node (.leaf 159) (.leaf 511)) (.node (.leaf 480) (.leaf 512)))))) (.node (.leaf (4, (.node (.node (.leaf 95) (.leaf 511)) (.node (.leaf 480) (.leaf 512))))) (.leaf (4, (.node (.node (.leaf 223) (.leaf 511)) (.node (.leaf 480) (.leaf 512))))))) (.node (.node (.leaf (4, (.node (.node (.leaf 63) (.leaf 511)) (.node (.leaf 448) (.leaf 512))))) (.leaf (4, (.node (.node (.leaf 191) (.leaf 511)) (.node (.leaf 448) (.leaf 512)))))) (.node (.leaf (4, (.node (.node (.leaf 127) (.leaf 511)) (.node (.leaf 384) (.leaf 512))))) (.leaf (4, (.node (.node (.leaf 255) (.leaf 511)) (.node (.leaf 256) (.leaf 512)))))))))))) (.node (.node (.node (.node (.node (.node (.node (.leaf (0, .leaf 0)) (.leaf (8, (.node (.node (.node (.leaf 130) (.leaf 498)) (.node (.leaf 142) (.leaf 510))) (.node (.node (.leaf 140) (.leaf 508)) (.node (.leaf 496) (.leaf 512))))))) (.node (.leaf (8, (.node (.node (.node (.leaf 66) (.leaf 498)) (.node (.leaf 78) (.leaf 510))) (.node (.node (.leaf 76) (.leaf 508)) (.node (.leaf 496) (.leaf 512)))))) (.leaf (8, (.node (.node (.node (.leaf 194) (.leaf 498)) (.node (.leaf 206) (.leaf 510))) (.node (.node (.leaf 204) (.leaf 508)) (.node (.leaf 496) (.leaf 512)))))))) (.node (.node (.leaf (8, (.node (.node (.node (.leaf 34) (.leaf 498)) (.node (.leaf 46) (.leaf 510))) (.node (.node (.leaf 44) (.leaf 508)) (.node (.leaf 496) (.leaf 512)))))) (.leaf (8, (.node (.node (.node (.leaf 162) (.leaf 498)) (.node (.leaf 174) (.leaf 510))) (.node (.node (.leaf 172) (.leaf 508)) (.node (.leaf 496) (.leaf 512))))))) (.node (.leaf (8, (.node (.node (.node (.leaf 98) (.leaf 498)) (.node (.leaf 110) (.leaf 510))) (.node (.node (.leaf 108) (.leaf 508)) (.node (.leaf 496) (.leaf 512)))))) (.leaf (8, (.node (.node (.node (.leaf 226) (.leaf 498)) (.node (.leaf 238) (.leaf 510))) (.node (.node (.leaf 236) (.leaf 508)) (.node (.leaf 496) (.leaf 512))))))))) (.node (.node (.node (.leaf (8, (.node (.node (.node (.leaf 18) (.leaf 498)) (.node (.leaf 30) (.leaf 510))) (.node (.node (.leaf 28) (.leaf 508)) (.node (.leaf 480) (.leaf 512)))))) (.leaf (8, (.node (.node (.node (.leaf 146) (.leaf 498)) (.node (.leaf 158) (.leaf 510))) (.node (.node (.leaf 156) (.leaf 508)) (.node (.leaf 480) (.leaf 512))))))) (.node (.leaf (8, (.node (.node (.node (.leaf 82) (.leaf 498)) (.node (.leaf 94) (.leaf 510))) (.node (.node (.leaf 92) (.leaf 508)) (.node (.leaf 480) (.leaf 512)))))) (.leaf (8, (.node (.node (.node (.leaf 210) (.leaf 498)) (.node (.leaf 222) (.leaf 510))) (.node (.node (.leaf 220) (.leaf 508)) (.node (.leaf 480) (.leaf 512)))))))) (.node (.node (.leaf (8, (.node (.node (.node (.leaf 50) (.leaf 498)) (.node (.leaf 62) (.leaf 510))) (.node (.node (.leaf 60) (.leaf 508)) (.node (.leaf 448) (.leaf 512)))))) (.leaf (8, (.node (.node (.node (.leaf 178) (.leaf 498)) (.node (.leaf 190) (.leaf 510))) (.node (.node (.leaf 188) (.leaf 508)) (.node (.leaf 448) (.leaf 512))))))) (.node (.leaf (8, (.node (.node (.node (.leaf 114) (.leaf 498)) (.node (.leaf 126) (.leaf 510))) (.node (.node (.leaf 124) (.leaf 508)) (.node (.leaf 384) (.leaf 512)))))) (.leaf (8, (.node (.node (.node (.leaf 242) (.leaf 498)) (.node (.leaf 254) (.leaf 510))) (.node (.node (.leaf 252) (.leaf 508)) (.node (.leaf 256) (.leaf 512)))))))))) (.node (.node (.node (.node (.leaf (0, .leaf 0)) (.leaf (4, (.node (.node (.leaf 138) (.leaf 510)) (.node (.leaf 508) (.leaf 512)))))) (.node (.leaf (4, (.node (.node (.leaf 74) (.leaf 510)) (.node (.leaf 508) (.leaf 512))))) (.leaf (4, (.node (.node (.leaf 202) (.leaf 510)) (.node (.leaf 508) (.leaf 512))))))) (.node (.node (.leaf (4, (.node (.node (.leaf 42) (.leaf 510)) (.node (.leaf 508) (.leaf 512))))) (.leaf (4, (.node (.node (.leaf 170) (.leaf 510)) (.node (.leaf 508) (.leaf 512)))))) (.node (.leaf (4, (.node (.node (.leaf 106) (.leaf 510)) (.node (.leaf 508) (.leaf 512))))) (.leaf (4, (.node (.node (.leaf 234) (.leaf 510)) (.node (.leaf 508) (.leaf 512)))))))) (.node (.node (.node (.leaf (4, (.node (.node (.leaf 26) (.leaf 510)) (.node (.leaf 508) (.leaf 512))))) (.leaf (4, (.node (.node (.leaf 154) (.leaf 510)) (.node (.leaf 508) (.leaf 512)))))) (.node (.leaf (4, (.node (.node (.leaf 90) (.leaf 510)) (.node (.leaf 508) (.leaf 512))))) (.leaf (4, (.node (.node (.leaf 218) (.leaf 510)) (.node (.leaf 508) (.leaf 512))))))) (.node (.node (.leaf (4, (.node (.node (.leaf 58) (.leaf 510)) (.node (.leaf 508) (.leaf 512))))) (.leaf (4, (.node (.node (.leaf 186) (.leaf 510)) (.node (.leaf 508) (.leaf 512)))))) (.node (.leaf (4, (.node (.node (.leaf 122) (.leaf 510)) (.node (.leaf 508) (.leaf 512))))) (.leaf (4, (.node (.node (.leaf 250) (.leaf 510)) (.node (.leaf 508) (.leaf 512)))))))))) (.node (.node (.node (.node (.node (.leaf (0, .leaf 0)) (.leaf (4, (.node (.node (.leaf 134) (.leaf 510)) (.node (.leaf 504) (.leaf 512)))))) (.node (.leaf (4, (.node (.node (.leaf 70) (.leaf 510)) (.node (.leaf 504) (.leaf 512))))) (.leaf (4, (.node (.node (.leaf 198) (.leaf 510)) (.node (.leaf 504) (.leaf 512))))))) (.node (.node (.leaf (4, (.node (.node (.leaf 38) (.leaf 510)) (.node (.leaf 504) (.leaf 512))))) (.leaf (4, (.node (.node (.leaf 166) (.leaf 510)) (.node (.leaf 504) (.leaf 512)))))) (.node (.leaf (4, (.node (.node (.leaf 102) (.leaf 510)) (.node (.leaf 504) (.leaf 512))))) (.leaf (4, (.node (.node (.leaf 230) (.leaf 510)) (.node (.leaf 504) (.leaf 512)))))))) (.node (.node (.node (.leaf (4, (.node (.node (.leaf 22) (.leaf 510)) (.node (.leaf 504) (.leaf 512))))) (.leaf (4, (.node (.node (.leaf 150) (.leaf 510)) (.node (.leaf 504) (.leaf 512)))))) (.node (.leaf (4, (.node (.node (.leaf 86) (.leaf 510)) (.node (.leaf 504) (.leaf 512))))) (.leaf (4, (.node (.node (.leaf 214) (.leaf 510)) (.node (.leaf 504) (.leaf 512))))))) (.node (.node (.leaf (4, (.node (.node (.leaf 54) (.leaf 510)) (.node (.leaf 504) (.leaf 512))))) (.leaf (4, (.node (.node (.leaf 182) (.leaf 510)) (.node (.leaf 504) (.leaf 512)))))) (.node (.leaf (4, (.node (.node (.leaf 118) (.leaf 510)) (.node (.leaf 504) (.leaf 512))))) (.leaf (4, (.node (.node (.leaf 246) (.leaf 510)) (.node (.leaf 504) (.leaf 512))))))))) (.node (.node (.node (.node (.leaf (0, .leaf 0)) (.leaf (4, (.node (.node (.leaf 142) (.leaf 510)) (.node (.leaf 496) (.leaf 512)))))) (.node (.leaf (4, (.node (.node (.leaf 78) (.leaf 510)) (.node (.leaf 496) (.leaf 512))))) (.leaf (4, (.node (.node (.leaf 206) (.leaf 510)) (.node (.leaf 496) (.leaf 512))))))) (.node (.node (.leaf (4, (.node (.node (.leaf 46) (.leaf 510)) (.node (.leaf 496) (.leaf 512))))) (.leaf (4, (.node (.node (.leaf 174) (.leaf 510)) (.node (.leaf 496) (.leaf 512)))))) (.node (.leaf (4, (.node (.node (.leaf 110) (.leaf 510)) (.node (.leaf 496) (.leaf 512))))) (.leaf (4, (.node (.node (.leaf 238) (.leaf 510)) (.node (.leaf 496) (.leaf 512)))))))) (.node (.node (.node (.leaf (4, (.node (.node (.leaf 30) (.leaf 510)) (.node (.leaf 480) (.leaf 512))))) (.leaf (4, (.node (.node (.leaf 158) (.leaf 510)) (.node (.leaf 480) (.leaf 512)))))) (.node (.leaf (4, (.node (.node (.leaf 94) (.leaf 510)) (.node (.leaf 480) (.leaf 512))))) (.leaf (4, (.node (.node (.leaf 222) (.leaf 510)) (.node (.leaf 480) (.leaf 512))))))) (.node (.node (.leaf (4, (.node (.node (.leaf 62) (.leaf 510)) (.node (.leaf 448) (.leaf 512))))) (.leaf (4, (.node (.node (.leaf 190) (.leaf 510)) (.node (.leaf 448) (.leaf 512)))))) (.node (.leaf (4, (.node (.node (.leaf 126) (.leaf 510)) (.node (.leaf 384) (.leaf 512))))) (.leaf (4, (.node (.node (.leaf 254) (.leaf 510)) (.node (.leaf 256) (.leaf 512))))))))))) (.node (.node (.node (.node (.node (.node (.leaf (0, .leaf 0)) (.leaf (16, (.node (.node (.node (.node (.leaf 132) (.leaf 484)) (.node (.leaf 468) (.leaf 500))) (.node (.node (.leaf 140) (.leaf 492)) (.node (.leaf 476) (.leaf 508)))) (.node (.node (.node (.leaf 136) (.leaf 488)) (.node (.leaf 472) (.leaf 504))) (.node (.node (.leaf 464) (.leaf 496)) (.node (.leaf 480) (.leaf 512)))))))) (.node (.leaf (16, (.node (.node (.node (.node (.leaf 68) (.leaf 484)) (.node (.leaf 468) (.leaf 500))) (.node (.node (.leaf 76) (.leaf 492)) (.node (.leaf 476) (.leaf 508)))) (.node (.node (.node (.leaf 72) (.leaf 488)) (.node (.leaf 472) (.leaf 504))) (.node (.node (.leaf 464) (.leaf 496)) (.node (.leaf 480) (.leaf 512))))))) (.leaf (16, (.node (.node (.node (.node (.leaf 196) (.leaf 484)) (.node (.leaf 468) (.leaf 500))) (.node (.node (.leaf 204) (.leaf 492)) (.node (.leaf 476) (.leaf 508)))) (.node (.node (.node (.leaf 200) (.leaf 488)) (.node (.leaf 472) (.leaf 504))) (.node (.node (.leaf 464) (.leaf 496)) (.node (.leaf 480) (.leaf 512))))))))) (.node (.node (.leaf (16, (.node (.node (.node (.node (.leaf 36) (.leaf 484)) (.node (.leaf 436) (.leaf 500))) (.node (.node (.leaf 44) (.leaf 492)) (.node (.leaf 444) (.leaf 508)))) (.node (.node (.node (.leaf 40) (.leaf 488)) (.node (.leaf 440) (.leaf 504))) (.node (.node (.leaf 304) (.leaf 496)) (.node (.leaf 448) (.leaf 512))))))) (.leaf (16, (.node (.node (.node (.node (.leaf 164) (.leaf 484)) (.node (.leaf 436) (.leaf 500))) (.node (.node (.leaf 172) (.leaf 492)) (.node (.leaf 444) (.leaf 508)))) (.node (.node (.node (.leaf 168) (.leaf 488)) (.node (.leaf 440) (.leaf 504))) (.node (.node (.leaf 176) (.leaf 496)) (.node (.leaf 448) (.leaf 512)))))))) (.node (.leaf (16, (.node (.node (.node (.node (.leaf 100) (.leaf 484)) (.node (.leaf 372) (.leaf 500))) (.node (.node (.leaf 108) (.leaf 492)) (.node (.leaf 380) (.leaf 508)))) (.node (.node (.node (.leaf 104) (.leaf 488)) (.node (.leaf 376) (.leaf 504))) (.node (.node (.leaf 112) (.leaf 496)) (.node (.leaf 384) (.leaf 512))))))) (.leaf (16, (.node (.node (.node (.node (.leaf 228) (.leaf 484)) (.node (.leaf 244) (.leaf 500))) (.node (.node (.leaf 236) (.leaf 492)) (.node (.leaf 252) (.leaf 508)))) (.node (.node (.node (.leaf 232) (.leaf 488)) (.node (.leaf 248) (.leaf 504))) (.node (.node (.leaf 240) (.leaf 496)) (.node (.leaf 256) (.leaf 512)))))))))) (.node (.node (.node (.leaf (16, (.node (.node (.node (.node (.leaf 20) (.leaf 468)) (.node (.leaf 436) (.leaf 500))) (.node (.node (.leaf 28) (.leaf 476)) (.node (.leaf 444) (.leaf 508)))) (.node (.node (.node (.leaf 24) (.leaf 472)) (.node (.leaf 440) (.leaf 504))) (.node (.node (.leaf 288) (.leaf 480)) (.node (.leaf 448) (.leaf 512))))))) (.leaf (16, (.node (.node (.node (.node (.leaf 148) (.leaf 468)) (.node (.leaf 436) (.leaf 500))) (.node (.node (.leaf 156) (.leaf 476)) (.node (.leaf 444) (.leaf 508)))) (.node (.node (.node (.leaf 152) (.leaf 472)) (.node (.leaf 440) (.leaf 504))) (.node (.node (.leaf 160) (.leaf 480)) (.node (.leaf 448) (.leaf 512)))))))) (.node (.leaf (16, (.node (.node (.node (.node (.leaf 84) (.leaf 468)) (.node (.leaf 372) (.leaf 500))) (.node (.node (.leaf 92) (.leaf 476)) (.node (.leaf 380) (.leaf 508)))) (.node (.node (.node (.leaf 88) (.leaf 472)) (.node (.leaf 376) (.leaf 504))) (.node (.node (.leaf 96) (.leaf 480)) (.node (.leaf 384) (.leaf 512))))))) (.leaf (16, (.node (.node (.node (.node (.leaf 212) (.leaf 468)) (.node (.leaf 244) (.leaf 500))) (.node (.node (.leaf 220) (.leaf 476)) (.node (.leaf 252) (.leaf 508)))) (.node (.node (.node (.leaf 216) (.leaf 472)) (.node (.leaf 248) (.leaf 504))) (.node (.node (.leaf 224) (.leaf 480)) (.node (.leaf 256) (.leaf 512))))))))) (.node (.node (.leaf (16, (.node (.node (.node (.node (.leaf 52) (.leaf 436)) (.node (.leaf 372) (.leaf 500))) (.node (.node (.leaf 60) (.leaf 444)) (.node (.leaf 380) (.leaf 508)))) (.node (.node (.node (.leaf 56) (.leaf 440)) (.node (.leaf 376) (.leaf 504))) (.node (.node (.leaf 320) (.leaf 448)) (.node (.leaf 384) (.leaf 512))))))) (.leaf (16, (.node (.node (.node (.node (.leaf 180) (.leaf 436)) (.node (.leaf 244) (.leaf 500))) (.node (.node (.leaf 188) (.leaf 444)) (.node (.leaf 252) (.leaf 508)))) (.node (.node (.node (.leaf 184) (.leaf 440)) (.node (.leaf 248) (.leaf 504))) (.node (.node (.leaf 192) (.leaf 448)) (.node (.leaf 256) (.leaf 512)))))))) (.node (.leaf (16, (.node (.node (.node (.node (.leaf 116) (.leaf 372)) (.node (.leaf 244) (.leaf 500))) (.node (.node (.leaf 124) (.leaf 380)) (.node (.leaf 252) (.leaf 508)))) (.node (.node (.node (.leaf 120) (.leaf 376)) (.node (.leaf 248) (.leaf 504))) (.node (.node (.leaf 128) (.leaf 384)) (.node (.leaf 256) (.leaf 512))))))) (.leaf (8, (.node (.node (.node (.leaf 244) (.leaf 500)) (.node (.leaf 252) (.leaf 508))) (.node (.node (.leaf 248) (.leaf 504)) (.node (.leaf 256) (.leaf 512)))))))))) (.node (.node (.node (.node (.leaf (0, .leaf 0)) (.leaf (4, (.node (.node (.leaf 140) (.leaf 508)) (.node (.leaf 496) (.leaf 512)))))) (.node (.leaf (4, (.node (.node (.leaf 76) (.leaf 508)) (.node (.leaf 496) (.leaf 512))))) (.leaf (4, (.node (.node (.leaf 204) (.leaf 508)) (.node (.leaf 496) (.leaf 512))))))) (.node (.node (.leaf (4, (.node (.node (.leaf 44) (.leaf 508)) (.node (.leaf 496) (.leaf 512))))) (.leaf (4, (.node (.node (.leaf 172) (.leaf 508)) (.node (.leaf 496) (.leaf 512)))))) (.node (.leaf (4, (.node (.node (.leaf 108) (.leaf 508)) (.node (.leaf 496) (.leaf 512))))) (.leaf (4, (.node (.node (.leaf 236) (.leaf 508)) (.node (.leaf 496) (.leaf 512)))))))) (.node (.node (.node (.leaf (4, (.node (.node (.leaf 28) (.leaf 508)) (.node (.leaf 480) (.leaf 512))))) (.leaf (4, (.node (.node (.leaf 156) (.leaf 508)) (.node (.leaf 480) (.leaf 512)))))) (.node (.leaf (4, (.node (.node (.leaf 92) (.leaf 508)) (.node (.leaf 480) (.leaf 512))))) (.leaf (4, (.node (.node (.leaf 220) (.leaf 508)) (.node (.leaf 480) (.leaf 512))))))) (.node (.node (.leaf (4, (.node (.node (.leaf 60) (.leaf 508)) (.node (.leaf 448) (.leaf 512))))) (.leaf (4, (.node (.node (.leaf 188) (.leaf 508)) (.node (.leaf 448) (.leaf 512)))))) (.node (.leaf (4, (.node (.node (.leaf 124) (.leaf 508)) (.node (.leaf 384) (.leaf 512))))) (.leaf (4, (.node (.node (.leaf 252) (.leaf 508)) (.node (.leaf 256) (.leaf 512)))))))))) (.node (.node (.node (.node (.node (.leaf (0, .leaf 0)) (.leaf (4, (.node (.node (.leaf 136) (.leaf 504)) (.node (.leaf 496) (.leaf 512)))))) (.node (.leaf (4, (.node (.node (.leaf 72) (.leaf 504)) (.node (.leaf 496) (.leaf 512))))) (.leaf (4, (.node (.node (.leaf 200) (.leaf 504)) (.node (.leaf 496) (.leaf 512))))))) (.node (.node (.leaf (4, (.node (.node (.leaf 40) (.leaf 504)) (.node (.leaf 496) (.leaf 512))))) (.leaf (4, (.node (.node (.leaf 168) (.leaf 504)) (.node (.leaf 496) (.leaf 512)))))) (.node (.leaf (4, (.node (.node (.leaf 104) (.leaf 504)) (.node (.leaf 496) (.leaf 512))))) (.leaf (4, (.node (.node (.leaf 232) (.leaf 504)) (.node (.leaf 496) (.leaf 512)))))))) (.node (.node (.node (.leaf (4, (.node (.node (.leaf 24) (.leaf 504)) (.node (.leaf 480) (.leaf 512))))) (.leaf (4, (.node (.node (.leaf 152) (.leaf 504)) (.node (.leaf 480) (.leaf 512)))))) (.node (.leaf (4, (.node (.node (.leaf 88) (.leaf 504)) (.node (.leaf 480) (.leaf 512))))) (.leaf (4, (.node (.node (.leaf 216) (.leaf 504)) (.node (.leaf 480) (.leaf 512))))))) (.node (.node (.leaf (4, (.node (.node (.leaf 56) (.leaf 504)) (.node (.leaf 448) (.leaf 512))))) (.leaf (4, (.node (.node (.leaf 184) (.leaf 504)) (.node (.leaf 448) (.leaf 512)))))) (.node (.leaf (4, (.node (.node (.leaf 120) (.leaf 504)) (.node (.leaf 384) (.leaf 512))))) (.leaf (4, (.node (.node (.leaf 248) (.leaf 504)) (.node (.leaf 256) (.leaf 512))))))))) (.node (.node (.node (.node (.leaf (0, .leaf 0)) (.leaf (16, (.node (.node (.node (.node (.leaf 144) (.leaf 400)) (.node (.leaf 208) (.leaf 464))) (.node (.node (.leaf 176) (.leaf 432)) (.node (.leaf 240) (.leaf 496)))) (.node (.node (.node (.leaf 160) (.leaf 416)) (.node (.leaf 224) (.leaf 480))) (.node (.node (.leaf 192) (.leaf 448)) (.node (.leaf 256) (.leaf 512)))))))) (.node (.leaf (16, (.node (.node (.node (.node (.leaf 80) (.leaf 336)) (.node (.leaf 208) (.leaf 464))) (.node (.node (.leaf 112) (.leaf 368)) (.node (.leaf 240) (.leaf 496)))) (.node (.node (.node (.leaf 96) (.leaf 352)) (.node (.leaf 224) (.leaf 480))) (.node (.node (.leaf 128) (.leaf 384)) (.node (.leaf 256) (.leaf 512))))))) (.leaf (8, (.node (.node (.node (.leaf 208) (.leaf 464)) (.node (.leaf 240) (.leaf 496))) (.node (.node (.leaf 224) (.leaf 480)) (.node (.leaf 256) (.leaf 512)))))))) (.node (.node (.leaf (8, (.node (.node (.node (.leaf 48) (.leaf 304)) (.node (.leaf 240) (.leaf 496))) (.node (.node (.leaf 192) (.leaf 448)) (.node (.leaf 256) (.leaf 512)))))) (.leaf (4, (.node (.node (.leaf 176) (.leaf 496)) (.node (.leaf 448) (.leaf 512)))))) (.node (.leaf (4, (.node (.node (.leaf 112) (.leaf 496)) (.node (.leaf 384) (.leaf 512))))) (.leaf (4, (.node (.node (.leaf 240) (.leaf 496)) (.node (.leaf 256) (.leaf 512)))))))) (.node (.node (.node (.leaf (8, (.node (.node (.node (.leaf 32) (.leaf 288)) (.node (.leaf 224) (.leaf 480))) (.node (.node (.leaf 192) (.leaf 448)) (.node (.leaf 256) (.leaf 512)))))) (.leaf (4, (.node (.node (.leaf 160) (.leaf 480)) (.node (.leaf 448) (.leaf 512)))))) (.node (.leaf (4, (.node (.node (.leaf 96) (.leaf 480)) (.node (.leaf 384) (.leaf 512))))) (.leaf (4, (.node (.node (.leaf 224) (.leaf 480)) (.node (.leaf 256) (.leaf 512))))))) (.node (.node (.leaf (8, (.node (.node (.node (.leaf 64) (.leaf 320)) (.node (.leaf 192) (.leaf 448))) (.node (.node (.leaf 128) (.leaf 384)) (.node (.leaf 256) (.leaf 512)))))) (.leaf (4, (.node (.node (.leaf 192) (.leaf 448)) (.node (.leaf 256) (.leaf 512)))))) (.node (.leaf (4, (.node (.node (.leaf 128) (.leaf 384)) (.node (.leaf 256) (.leaf 512))))) (.leaf (2, (.node (.leaf 256) (.leaf 512))))))))))))

private def a9Len (a : ℕ) : ℕ := (a9Tree.get a).1

private def a9 (a b : ℕ) : ℕ :=
  if a = 512 then b
  else if a = 256 then 256 + ((b - 1) % 256 + 1)
  else if 256 < a then 256 + a8 (a - 256) ((b - 1) % 256 + 1)
  else
    let e := a9Tree.get a
    if e.1 = 0 then 0 else e.2.get ((b - 1) % e.1)

private def checkA9Row (a : ℕ) : ℕ → Bool
  | 0 => true
  | b + 1 =>
    let x := a9 a (b + 1)
    (a9 a (b + 2) == a9 x (a + 1)) && decide (a < x) && decide (x ≤ 512) && checkA9Row a b

private def checkA9One (a : ℕ) : Bool :=
  let L := a9Len a
  decide (0 < L) && (a9 a 1 == a + 1) && checkA9Row a L

private def checkA9Range (lo : ℕ) : ℕ → Bool
  | 0 => true
  | k + 1 => checkA9One (lo + k) && checkA9Range lo k

private theorem checkA9_1 : checkA9Range 16 30 = true := by decide
private theorem checkA9_2 : checkA9Range 46 30 = true := by decide
private theorem checkA9_3 : checkA9Range 76 30 = true := by decide
private theorem checkA9_4 : checkA9Range 106 30 = true := by decide
private theorem checkA9_5 : checkA9Range 136 30 = true := by decide
private theorem checkA9_6 : checkA9Range 166 30 = true := by decide
private theorem checkA9_7 : checkA9Range 196 30 = true := by decide
private theorem checkA9_8 : checkA9Range 226 30 = true := by decide

private theorem checkA9Range_spec {lo len a : ℕ} (h : checkA9Range lo len = true)
    (hlo : lo ≤ a) (hhi : a < lo + len) : checkA9One a = true := by
  induction len with
  | zero => omega
  | succ k ih =>
    simp only [checkA9Range, Bool.and_eq_true] at h
    rcases Nat.lt_succ_iff_lt_or_eq.mp (show a < lo + k + 1 by omega) with hlt | rfl
    · exact ih h.2 hlt
    · exact h.1

private theorem checkA9All_spec {a : ℕ} (ha16 : 16 ≤ a) (han : a ≤ 255) :
    0 < a9Len a ∧ a9 a 1 = a + 1 ∧ checkA9Row a (a9Len a) = true := by
  have h1 : checkA9One a = true := by
    by_cases h1 : a < 46
    · exact checkA9Range_spec checkA9_1 (by omega) h1
    · by_cases h2 : a < 76
      · exact checkA9Range_spec checkA9_2 (by omega) h2
      · by_cases h3 : a < 106
        · exact checkA9Range_spec checkA9_3 (by omega) h3
        · by_cases h4 : a < 136
          · exact checkA9Range_spec checkA9_4 (by omega) h4
          · by_cases h5 : a < 166
            · exact checkA9Range_spec checkA9_5 (by omega) h5
            · by_cases h6 : a < 196
              · exact checkA9Range_spec checkA9_6 (by omega) h6
              · by_cases h7 : a < 226
                · exact checkA9Range_spec checkA9_7 (by omega) h7
                · exact checkA9Range_spec checkA9_8 (by omega) (by omega)
  simp only [checkA9One, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h1
  exact ⟨h1.1.1, h1.1.2, h1.2⟩

private theorem checkA9Row_spec {a n b : ℕ} (h : checkA9Row a n = true) (hb : b < n) :
    a9 a (b + 2) = a9 (a9 a (b + 1)) (a + 1) ∧ a < a9 a (b + 1) ∧ a9 a (b + 1) ≤ 512 := by
  induction n with
  | zero => omega
  | succ n ih =>
    simp only [checkA9Row, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
    rcases Nat.lt_succ_iff_lt_or_eq.mp hb with hlt | rfl
    · exact ih h.2 hlt
    · exact ⟨h.1.1.1, h.1.1.2, h.1.2⟩

private theorem a9_mod_period {a b : ℕ} (ha : a < 256) (hL : 0 < a9Len a) :
    a9 a (b + 1) = a9 a (b % a9Len a + 1) := by
  have h1 : a ≠ 512 := by omega
  have h2 : a ≠ 256 := by omega
  have h3 : ¬ (256 < a) := by omega
  have hne : (a9Tree.get a).1 ≠ 0 := hL.ne'
  simp only [a9, a9Len, h1, h2, h3, ↓reduceIte, hne, Nat.add_sub_cancel, Nat.mod_mod]

private theorem a9_mod_period_succ {a b : ℕ} (ha : a < 256) (hL : 0 < a9Len a) :
    a9 a (b + 2) = a9 a (b % a9Len a + 2) := by
  have h1 : a ≠ 512 := by omega
  have h2 : a ≠ 256 := by omega
  have h3 : ¬ (256 < a) := by omega
  have hne : (a9Tree.get a).1 ≠ 0 := hL.ne'
  have hm : (b + 1) % (a9Tree.get a).1 = (b % (a9Tree.get a).1 + 1) % (a9Tree.get a).1 := by
    simp [Nat.add_mod]
  simp only [a9, a9Len, h1, h2, h3, ↓reduceIte, hne]
  change (a9Tree.get a).2.get ((b + 1) % (a9Tree.get a).1) =
    (a9Tree.get a).2.get ((b % (a9Tree.get a).1 + 1) % (a9Tree.get a).1)
  rw [hm]

private theorem value512_half_row {b : ℕ} (hb : 0 < b) (hb512 : b ≤ 512) :
    value 512 256 b = 256 + ((b - 1) % 256 + 1) := by
  by_cases hle : b ≤ 256
  · have h := value_half_row (n := 9) (b := b) (by decide) hb (by simpa using hle)
    have hmod : (b - 1) % 256 = b - 1 := Nat.mod_eq_of_lt (by omega)
    rw [hmod]
    simpa [show (2 : ℕ) ^ 9 = 512 by decide, show (2 : ℕ) ^ 8 = 256 by decide,
      show b - 1 + 1 = b by omega] using h
  · have hfh := firstHit_half_row (n := 9) (by decide)
    have hper := value_add_period (n := 9) (a := 256) (p := 256) (b := b - 256)
      (by decide) (by decide) (by simpa using hfh) (by omega) (by omega)
    have h1 : b - 256 + 256 = b := by omega
    rw [h1] at hper
    have h := value_half_row (n := 9) (b := b - 256) (by decide) (by omega) (by omega)
    have hmod : (b - 1) % 256 = b - 256 - 1 := by
      have : b - 1 = (b - 256 - 1) + 256 := by omega
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    rw [hmod]
    simpa [show (2 : ℕ) ^ 9 = 512 by decide, show (2 : ℕ) ^ 8 = 256 by decide,
      show b - 256 - 1 + 1 = b - 256 by omega] using hper.trans h

private theorem value512_upper_half {a b : ℕ} (ha1 : 256 < a) (ha2 : a < 512)
    (hb : 0 < b) (hb512 : b ≤ 512) :
    value 512 a b = 256 + value 256 (a - 256) ((b - 1) % 256 + 1) := by
  set x := a - 256
  have hx1 : 0 < x := by omega
  have hx2 : x < 256 := by omega
  have ha_eq : 256 + x = a := by omega
  by_cases hle : b ≤ 256
  · have hmod : (b - 1) % 256 + 1 = b := by rw [Nat.mod_eq_of_lt (by omega)]; omega
    rw [hmod]
    have h := value_upper_half_shift (m := 9) (x := x) (b := b) (by decide) hx1 (by simpa using hx2) hb (by simpa using hb512)
    rw [show (2 : ℕ) ^ 9 = 512 by decide, show (2 : ℕ) ^ (9 - 1) = 256 by decide, ha_eq,
      positiveResidue_identity hb hle] at h
    exact h
  · have hmod : (b - 1) % 256 + 1 = b - 256 := by
      have : b - 1 = (b - 256 - 1) + 256 := by omega
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]; omega
    rw [hmod]
    obtain ⟨px, hpx⟩ := firstHit_any_row (N := 256) hx1 hx2.le
    obtain ⟨tx, _, rfl⟩ := firstHit_eq_two_pow (n := 8) hx1 (by simpa using hx2.le) hpx
    have htx_lt := firstHit_lt_top_of_lt (n := 8) hx1 (by simpa using hx2) hpx
    have hdvd : 2 ^ tx ∣ 256 := pow_dvd_pow 2 (by
      have := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp htx_lt; omega)
    have hfh_a : FirstHit 512 a (2 ^ tx) := by
      have h := (firstHit_upper_half_shift (m := 9) (x := x) (p := 2 ^ tx) (by decide) hx1 (by simpa using hx2)).mpr
        (by simpa using hpx)
      simpa [show (2 : ℕ) ^ 9 = 512 by decide, show (2 : ℕ) ^ 8 = 256 by decide, ha_eq] using h
    obtain ⟨k, hk⟩ := hdvd
    have hkt : k * 2 ^ tx = 256 := by rw [Nat.mul_comm, ← hk]
    have h1 : b - 256 + k * 2 ^ tx = b := by omega
    have hper := value_add_mul_period (n := 9) (a := a) (p := 2 ^ tx) (k := k) (b := b - 256)
      (by omega) (by omega) (by simpa using hfh_a) (by omega) (by rw [h1]; simpa using hb512)
    rw [h1] at hper
    have h := value_upper_half_shift (m := 9) (x := x) (b := b - 256) (by decide) hx1 (by simpa using hx2)
      (by omega) (by omega)
    rw [show (2 : ℕ) ^ 9 = 512 by decide, show (2 : ℕ) ^ (9 - 1) = 256 by decide, ha_eq,
      positiveResidue_identity (by omega : 0 < b - 256) (by omega : b - 256 ≤ 256)] at h
    exact hper.trans h

theorem a9_eq_value :
    ∀ a b, 16 ≤ a → a ≤ 512 → 0 < b → b ≤ 512 → a9 a b = value 512 a b := by
  have hmain : ∀ k, k ≤ 496 → ∀ b, 0 < b → b ≤ 512 → a9 (512 - k) b = value 512 (512 - k) b := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      intro hk b hb hb512
      set a := 512 - k
      by_cases h512 : a = 512
      · simp only [a9, h512, ↓reduceIte]
        exact ((value_source 512).top hb hb512).symm
      · by_cases h256 : a = 256
        · simp only [a9, h256, ↓reduceIte]
          exact (value512_half_row hb hb512).symm
        · by_cases hgt : 256 < a
          · simp only [a9, h512, h256, hgt, ↓reduceIte]
            rw [a8_eq_value (a - 256) ((b - 1) % 256 + 1) (by omega) (by omega) (by omega)
              (by have := Nat.mod_lt (b - 1) (by decide : 0 < 256); omega)]
            exact (value512_upper_half hgt (by omega) hb hb512).symm
          · have ha16 : 16 ≤ a := by omega
            have ha_lt : a < 256 := by omega
            obtain ⟨hL, hfirst, hrow⟩ := checkA9All_spec ha16 (by omega)
            induction b with
            | zero => omega
            | succ b ihb =>
              cases b with
              | zero =>
                rw [hfirst]
                exact ((value_source 512).first (by omega) (by omega)).symm
              | succ b =>
                have hmod : b % a9Len a < a9Len a := Nat.mod_lt b hL
                obtain ⟨hrec, hgt', hle'⟩ := checkA9Row_spec hrow hmod
                rw [← a9_mod_period ha_lt hL, ← a9_mod_period_succ ha_lt hL] at hrec
                rw [← a9_mod_period ha_lt hL] at hgt' hle'
                have hprev : a9 a (b + 1) = value 512 a (b + 1) := ihb (by omega) (by omega)
                rw [hrec]
                set x := a9 a (b + 1)
                have hk' : 512 - x < k := by omega
                have hk'496 : 512 - x ≤ 496 := by omega
                have hsub : 512 - (512 - x) = x := by omega
                have hhi := ih (512 - x) hk' hk'496 (a + 1) (by omega) (by omega)
                rw [hsub] at hhi
                rw [hhi, hprev]
                exact ((value_source 512).next (by omega) (by omega) (by omega) (by omega)).symm
  intro a b ha ha512 hb hb512
  have h := hmain (512 - a) (by omega) b hb hb512
  have hsub : 512 - (512 - a) = a := by omega
  rwa [hsub] at h

/-- Pure kernel verification of `ShiftMatches4 8`: `iterApp (value 512) 16 k = k * 16` for `1 ≤ k ≤ 16`. -/
theorem shiftMatches4_eight : ShiftMatches4 8 := by
  have hstep : ∀ k : Fin 15, a9 ((k.val + 1) * 16) 16 = (k.val + 2) * 16 := by decide
  have hstep_val : ∀ k, 1 ≤ k → k ≤ 15 → value 512 (k * 16) 16 = (k + 1) * 16 := by
    intro k hk1 hk15
    have h := hstep ⟨k - 1, by omega⟩
    have heq1 : (k - 1 + 1) * 16 = k * 16 := by omega
    have heq2 : (k - 1 + 2) * 16 = (k + 1) * 16 := by omega
    rw [heq1, heq2] at h
    exact (a9_eq_value (k * 16) 16 (by omega) (by omega) (by decide) (by decide)).symm.trans h
  intro k hk1 hk16
  change iterApp (value 512) 16 k = k * 16
  induction k with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero => rfl
    | succ k =>
      change value 512 (iterApp (value 512) 16 (k + 1)) 16 = (k + 2) * 16
      rw [ih (by omega) (by omega)]
      exact hstep_val (k + 1) (by omega) (by omega)

end KernelVerifyEight

/-! ## Section 4. Unconditional Stage-8 Third-Band Atlas Invariance -/

section StageEightUnconditional

variable {o : Ordinal.{u}} {ho : IsSuccPrelimit o}
variable {o' : Ordinal.{v}} {ho' : IsSuccPrelimit o'}

/-- **Unconditional Stage-8 Third-Band Atlas Invariance**:
    For any two limit ranks `o, o'` and any two strong movers `z : Self ho`, `z' : Self ho'`,
    `ThirdBandAtlas z 8 = ThirdBandAtlas z' 8` (invariance on `[γ 5, o)`). -/
theorem thirdBandAtlas_eight_eq (z : Self ho) (z' : Self ho') :
    ThirdBandAtlas z 8 = ThirdBandAtlas z' 8 :=
  thirdBandAtlas_eq_even_of_shiftMatches4_and_no_low z z' (by decide) (by decide)
    shiftMatches4_eight no_low_live_eight

/-- **Unconditional Stage-8 Separating-Point Upper Bound**:
    Every separating source point `x` at stage 8 (`sig z 8 x ∉ Atlas z' 8`) satisfies `x < γ z 5`. -/
theorem separating_eight_lt_gamma_five (z : Self ho) (z' : Self ho')
    {x : Set.Iio o} (hx : sig z 8 x ∉ Atlas z' 8) :
    x < gamma (universeAlgebra ho) z 5 :=
  separating_lt_gamma_sub_three_even z z' (by decide) (by decide)
    shiftMatches4_eight no_low_live_eight hx

end StageEightUnconditional

#print axioms live_at_sub_three_even_subset
#print axioms thirdBandAtlas_eq_of_shiftMatches4
#print axioms separating_lt_gamma_sub_three_of_shiftMatches4
#print axioms thirdBandAtlas_eq_even_of_shiftMatches4_and_no_low
#print axioms separating_lt_gamma_sub_three_even
#print axioms no_low_live_eight
#print axioms shiftMatches4_eight
#print axioms thirdBandAtlas_eight_eq
#print axioms separating_eight_lt_gamma_five

end LogicUnity.CrossRepo.GeminiRecoverThirdBandEven
