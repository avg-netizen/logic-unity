import LogicUnity.CrossRepo.GeminiRecoverAtlasBridge

/-!
# RECOVER: All-`n` Laver-Table Parity Law and Unconditional Upper-Band Atlas Invariance

Settles the all-`n` Laver-table parity conjecture left open by `GeminiRecoverUpperBand`:
for every `n ≥ 4`:
- **Even `n`** unconditionally falls into **Branch A**:
  `value (2^n) (2^(n-3)) (2^(n-2)) = 2^n` and `value (2^(n+1)) (2^(n-2)) (2^(n-1)) = 2^n`.
- **Odd `n`** unconditionally falls into **Branch B**:
  `ShiftMatches n`, i.e., `iterApp (value (2^(n+1))) (2^(n-3))` hits `2^(n-2)`, `2^(n-1)`, `2^n`
  at steps `2`, `4`, `8`.

Consequently, **unconditional all-`n` upper-band atlas invariance** holds for every `n ≥ 4`,
every pair of limit ordinals `o, o'`, and every pair of strong movers `z : Self ho`, `z' : Self ho'`:
`UpperBandAtlas z n = UpperBandAtlas z' n`, and every separating source point at stage `n ≥ 4`
must satisfy `x < γ z (n - 2)`.
-/

set_option maxHeartbeats 2000000
set_option maxRecDepth 2048

namespace LogicUnity.CrossRepo.GeminiRecoverUpperBandParity

open LogicUnity.TrackA ZFSet Ordinal Order Function Proofs.III25
open LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages
open LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy
open Horizon LaverFBridge AppRibbonCopy RealizeQiSource RealizeAbstractTables AppDyadicCritical
open RealizeAbstractRestriction DotRecoverFullOrbitAtlas GeminiRecoverAtlasBridge
open scoped Classical

universe u v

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

/-!
## Section 2: Bridge to Embedding Algebras & All-`n` Top-Band Atlas Invariance
-/

section TopBandInvariance

open LogicUnity.TrackA ZFSet Ordinal Order Function Proofs.III25
open LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages
open LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy
open Horizon LaverFBridge AppRibbonCopy RealizeQiSource RealizeAbstractRestriction
open RealizeAbstractTables AppDyadicCritical RoadRecover
open DotRecoverFullActualOrbitIff DotRecoverFullOrbitAtlas DotRecoverFullAtlasTruncation
open DotRecoverFullOrbitAgeIff
open scoped Classical

variable {o : Ordinal.{u}} {ho : IsSuccPrelimit o}
variable {o' : Ordinal.{v}} {ho' : IsSuccPrelimit o'}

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

/-- If `value (2^n) a (2^k) < 2^n`, then `num a` maps `γ k` to `crit (num (value (2^n) a (2^k)))`. -/
theorem act_num_gamma_eq_crit_of_value_lt_top (z : Self ho) {n k a : ℕ}
    (ha : 0 < a) (haN : a ≤ 2 ^ n) (hk : k ≤ n)
    (hval : value (2 ^ n) a (2 ^ k) < 2 ^ n) :
    (universeAlgebra ho).act (num (universeAlgebra ho) z a) (gamma (universeAlgebra ho) z k) =
      (universeAlgebra ho).crit (num (universeAlgebra ho) z (value (2 ^ n) a (2 ^ k))) := by
  have hv_pos : 0 < value (2 ^ n) a (2 ^ k) :=
    (value_range ha haN (Nat.two_pow_pos k) (pow_le_pow_right₀ (by decide) hk)).1
  have hlt := ladder (universeAlgebra ho) z n (value (2 ^ n) a (2 ^ k)) hv_pos hval
  have hmul := table_mul (universeAlgebra ho) z (2 ^ n) hlt a (2 ^ k) ha haN
    (Nat.two_pow_pos k) (pow_le_pow_right₀ (by decide) hk)
  have hcrit := hmul.crit (.inr le_rfl)
  rw [(universeAlgebra ho).crit_app] at hcrit
  exact hcrit

/-- If `value (2^(n+1)) a (2^k) = 2^n`, then `num a` maps `γ k` to exactly `γ n`. -/
theorem act_num_gamma_eq_gamma_of_value_next (z : Self ho) {n k a : ℕ}
    (ha : 0 < a) (haN : a ≤ 2 ^ (n + 1)) (hk : k ≤ n + 1)
    (hval : value (2 ^ (n + 1)) a (2 ^ k) = 2 ^ n) :
    (universeAlgebra ho).act (num (universeAlgebra ho) z a) (gamma (universeAlgebra ho) z k) =
      gamma (universeAlgebra ho) z n := by
  have hlt : gamma (universeAlgebra ho) z n <
      (universeAlgebra ho).crit (num (universeAlgebra ho) z (2 ^ (n + 1))) :=
    strict (universeAlgebra ho) z (Nat.lt_succ_self n)
  have hmul := table_mul (universeAlgebra ho) z (2 ^ (n + 1)) hlt a (2 ^ k) ha haN
    (Nat.two_pow_pos k) (pow_le_pow_right₀ (by decide) hk)
  rw [hval] at hmul
  have hcrit := hmul.crit (.inr le_rfl)
  rw [(universeAlgebra ho).crit_app] at hcrit
  exact hcrit

/-- On `[γ(n-1), o)`, every letter `a < 2^n` is dead (`γ n ≤ output z n a x`). -/
theorem output_ge_gamma_of_sub_one (z : Self ho) {n : ℕ} (hn : 1 ≤ n)
    {x : Set.Iio o} (hx : gamma (universeAlgebra ho) z (n - 1) ≤ x)
    (a : Letters n) (ha_lt : a.val + 1 < 2 ^ n) :
    gamma (universeAlgebra ho) z n ≤ output z n a x := by
  have ha_pos : 0 < a.val + 1 := Nat.succ_pos _
  obtain ⟨p, hp⟩ := firstHit_any_row ha_pos ha_lt.le
  obtain ⟨t, _, rfl⟩ := firstHit_eq_two_pow ha_pos ha_lt.le hp
  have hlt_top := firstHit_lt_top_of_lt ha_pos ha_lt hp
  have ht_le : t ≤ n - 1 := by
    have := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp hlt_top
    omega
  have hval : value (2 ^ n) (a.val + 1) (2 ^ (n - 1)) = 2 ^ n :=
    (hit_iff_dvd ha_pos ha_lt.le hp (Nat.two_pow_pos _)
      (pow_le_pow_right₀ (by decide) (by omega))).mpr (pow_dvd_pow 2 ht_le)
  have hbase := act_num_gamma_ge_of_value_eq_top z ha_pos ha_lt.le (by omega) hval
  exact hbase.trans (((universeAlgebra ho).act_strictMono _).monotone hx)

/-- On `[γ(n-2), o)` for `n ≥ 4`, every letter outside `{2^(n-3), 2^(n-2), 2^(n-1), 2^n}` is dead. -/
theorem output_ge_gamma_of_sub_two (z : Self ho) {n : ℕ} (hn : 4 ≤ n)
    {x : Set.Iio o} (hx : gamma (universeAlgebra ho) z (n - 2) ≤ x)
    (a : Letters n)
    (h0 : a.val + 1 ≠ 2 ^ (n - 3)) (h1 : a.val + 1 ≠ 2 ^ (n - 2))
    (h2 : a.val + 1 ≠ 2 ^ (n - 1)) (h3 : a.val + 1 ≠ 2 ^ n) :
    gamma (universeAlgebra ho) z n ≤ output z n a x := by
  have ha_pos : 0 < a.val + 1 := Nat.succ_pos _
  have ha_le : a.val + 1 ≤ 2 ^ n := a.isLt
  have hval : value (2 ^ n) (a.val + 1) (2 ^ (n - 2)) = 2 ^ n := by
    have hle := (value_range ha_pos ha_le (Nat.two_pow_pos (n - 2))
      (pow_le_pow_right₀ (by decide) (by omega))).2.1
    by_contra hne
    have hlt : value (2 ^ n) (a.val + 1) (2 ^ (n - 2)) < 2 ^ n := lt_of_le_of_ne hle hne
    rcases live_at_sub_two_subset hn ha_pos ha_le hlt with e | e | e | e
    · exact h0 e
    · exact h1 e
    · exact h2 e
    · exact h3 e
  have hbase := act_num_gamma_ge_of_value_eq_top z ha_pos ha_le (by omega) hval
  exact hbase.trans (((universeAlgebra ho).act_strictMono _).monotone hx)

/-- The canonical signature on `[γ(n-1), γ n)`: only the top letter `2^n` is live. -/
def topSig1 (n : ℕ) : Signature n :=
  (fun a => decide (a.val + 1 = 2 ^ n), fun _ _ => false)

/-- The canonical signature on `[γ n, o)`: no letter is live. -/
def topSig2 (n : ℕ) : Signature n :=
  (fun _ => false, fun _ _ => false)

/-- The two canonical top-band signatures. -/
def canonicalTopBand (n : ℕ) : Set (Signature n) :=
  {topSig1 n, topSig2 n}

/-- The top-band slice of the stage-`n` atlas: signatures of points `x ≥ γ(n-1)`. -/
def TopBandAtlas (z : Self ho) (n : ℕ) : Set (Signature n) :=
  { s : Signature n | ∃ x : Set.Iio o, gamma (universeAlgebra ho) z (n - 1) ≤ x ∧ sig z n x = s }

theorem sig_eq_topSig1 (z : Self ho) {n : ℕ} (hn : 1 ≤ n) {x : Set.Iio o}
    (hlo : gamma (universeAlgebra ho) z (n - 1) ≤ x)
    (hhi : x < gamma (universeAlgebra ho) z n) :
    sig z n x = topSig1 n := by
  have hlive : ∀ a : Letters n, output z n a x < gamma (universeAlgebra ho) z n ↔ a.val + 1 = 2 ^ n := by
    intro a
    constructor
    · intro hlt
      by_contra hne
      have ha_lt : a.val + 1 < 2 ^ n := lt_of_le_of_ne a.isLt hne
      exact (output_ge_gamma_of_sub_one z hn hlo a ha_lt).not_gt hlt
    · intro heq
      unfold output
      rw [heq, (universeAlgebra ho).crit_fix (num (universeAlgebra ho) z (2 ^ n)) x hhi]
      exact hhi
  apply Prod.ext
  · funext a
    simp only [DotRecoverFullOrbitAtlas.sig, topSig1, decide_eq_decide]
    exact hlive a
  · funext a b
    simp only [DotRecoverFullOrbitAtlas.sig, topSig1, decide_eq_false_iff_not]
    rintro ⟨hlt, ha, hb⟩
    have ha' := (hlive a).mp ha
    have hb' := (hlive b).mp hb
    have hab : a = b := Fin.ext (by omega)
    subst hab
    exact lt_irrefl _ hlt

theorem sig_eq_topSig2 (z : Self ho) {n : ℕ} (hn : 1 ≤ n) {x : Set.Iio o}
    (hlo : gamma (universeAlgebra ho) z n ≤ x) :
    sig z n x = topSig2 n := by
  have hlo' : gamma (universeAlgebra ho) z (n - 1) ≤ x :=
    (strict (universeAlgebra ho) z (by omega : n - 1 < n)).le.trans hlo
  have hdead : ∀ a : Letters n, ¬ (output z n a x < gamma (universeAlgebra ho) z n) := by
    intro a
    by_cases htop : a.val + 1 = 2 ^ n
    · unfold output
      rw [htop]
      exact not_lt.mpr (hlo.trans ((universeAlgebra ho).act_strictMono _).le_apply)
    · exact not_lt.mpr (output_ge_gamma_of_sub_one z hn hlo' a (lt_of_le_of_ne a.isLt htop))
  apply Prod.ext
  · funext a
    simp only [DotRecoverFullOrbitAtlas.sig, topSig2, decide_eq_false_iff_not]
    exact hdead a
  · funext a b
    simp only [DotRecoverFullOrbitAtlas.sig, topSig2, decide_eq_false_iff_not]
    rintro ⟨_, ha, _⟩
    exact hdead a ha

/-- **All-`n` Top-Band Canonical Classification**: for every `n ≥ 1` and every `z`,
    `TopBandAtlas z n = {topSig1 n, topSig2 n}`. -/
theorem topBandAtlas_eq_canonical (z : Self ho) {n : ℕ} (hn : 1 ≤ n) :
    TopBandAtlas z n = canonicalTopBand n := by
  ext s
  constructor
  · rintro ⟨x, hx, rfl⟩
    by_cases hlt : x < gamma (universeAlgebra ho) z n
    · exact Or.inl (sig_eq_topSig1 z hn hx hlt)
    · exact Or.inr (sig_eq_topSig2 z hn (not_lt.mp hlt))
  · rintro (rfl | rfl)
    · exact ⟨gamma (universeAlgebra ho) z (n - 1), le_rfl,
        sig_eq_topSig1 z hn le_rfl (strict (universeAlgebra ho) z (by omega))⟩
    · exact ⟨gamma (universeAlgebra ho) z n,
        (strict (universeAlgebra ho) z (by omega)).le,
        sig_eq_topSig2 z hn le_rfl⟩

/-- **Unconditional All-`n` Top-Band Atlas Invariance**: for every `n ≥ 1` and any two
    self-embeddings `z, z'`, the top-band slice `[γ(n-1), o)` of the stage-`n` atlas is identical. -/
theorem topBandAtlas_eq (z : Self ho) (z' : Self ho') {n : ℕ} (hn : 1 ≤ n) :
    TopBandAtlas z n = TopBandAtlas z' n := by
  rw [topBandAtlas_eq_canonical z hn, topBandAtlas_eq_canonical z' hn]

/-- **Unconditional All-`n` Separating-Point Bound**: any point `x` whose stage-`n` signature
    is missing from `Atlas z' n` must lie strictly below `γ(n-1)`. -/
theorem separating_lt_gamma_sub_one (z : Self ho) (z' : Self ho') {n : ℕ} (hn : 1 ≤ n)
    {x : Set.Iio o} (hx : sig z n x ∉ Atlas z' n) :
    x < gamma (universeAlgebra ho) z (n - 1) := by
  by_contra! hge
  have hmem : sig z n x ∈ TopBandAtlas z n := ⟨x, hge, rfl⟩
  rw [topBandAtlas_eq z z' hn] at hmem
  obtain ⟨y, _, hy⟩ := hmem
  exact hx ⟨y, hy⟩

end TopBandInvariance

/-!
## Section 3: All-`n` Upper-Band Atlas Invariance on `[γ(n-2), o)` (Branch A & Branch B)
-/

section UpperBandInvariance

open LogicUnity.TrackA ZFSet Ordinal Order Function Proofs.III25
open LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages
open LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy
open Horizon LaverFBridge AppRibbonCopy RealizeQiSource RealizeAbstractRestriction
open RealizeAbstractTables AppDyadicCritical RoadRecover
open DotRecoverFullActualOrbitIff DotRecoverFullOrbitAtlas DotRecoverFullAtlasTruncation
open DotRecoverFullOrbitAgeIff
open scoped Classical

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

/-- The upper-band slice of the stage-`n` atlas: signatures of points `x ≥ γ(n-2)`. -/
def UpperBandAtlas (z : Self ho) (n : ℕ) : Set (Signature n) :=
  { s : Signature n | ∃ x : Set.Iio o, gamma (universeAlgebra ho) z (n - 2) ≤ x ∧ sig z n x = s }

/-! ### Branch A: `2^(n-3)` dead at `γ(n-2)` and `(2^(n-2))(γ(n-1)) = γ n` (3 signatures) -/

/-- Canonical signature on `[γ(n-2), γ(n-1))` in Branch A:
    live letters are `{2^(n-2), 2^(n-1), 2^n}` with `output(2^n) = output(2^(n-1)) < output(2^(n-2))`. -/
def upperSigA (n : ℕ) : Signature n :=
  (fun a => decide (a.val + 1 = 2 ^ (n - 2) ∨ a.val + 1 = 2 ^ (n - 1) ∨ a.val + 1 = 2 ^ n),
   fun a b => decide ((a.val + 1 = 2 ^ (n - 1) ∨ a.val + 1 = 2 ^ n) ∧ b.val + 1 = 2 ^ (n - 2)))

/-- The 3 canonical upper-band signatures in Branch A. -/
def canonicalUpperBandA (n : ℕ) : Set (Signature n) :=
  {upperSigA n, topSig1 n, topSig2 n}

theorem sig_eq_upperSigA (z : Self ho) {n : ℕ} (hn : 4 ≤ n)
    (hdead : value (2 ^ n) (2 ^ (n - 3)) (2 ^ (n - 2)) = 2 ^ n)
    (hval : value (2 ^ (n + 1)) (2 ^ (n - 2)) (2 ^ (n - 1)) = 2 ^ n)
    {x : Set.Iio o}
    (hlo : gamma (universeAlgebra ho) z (n - 2) ≤ x)
    (hhi : x < gamma (universeAlgebra ho) z (n - 1)) :
    sig z n x = upperSigA n := by
  have hgn1 : gamma (universeAlgebra ho) z (n - 1) < gamma (universeAlgebra ho) z n :=
    strict (universeAlgebra ho) z (by omega)
  have hx_lt_gn : x < gamma (universeAlgebra ho) z n := hhi.trans hgn1
  have hq_val : value (2 ^ n) (2 ^ (n - 2)) (2 ^ (n - 2)) = 2 ^ (n - 1) := by
    have h1 := value_quarter_row (n := n) (by omega) (Nat.two_pow_pos (n - 2)) le_rfl
    have h2 : 2 ^ (n - 2) + 2 ^ (n - 2) = 2 ^ (n - 1) := by
      rw [show n - 1 = (n - 2) + 1 by omega, pow_succ, Nat.mul_two]
    omega
  have hq_lt : value (2 ^ n) (2 ^ (n - 2)) (2 ^ (n - 2)) < 2 ^ n := by
    rw [hq_val]; exact Nat.pow_lt_pow_right (by decide) (by omega)
  have hact1_lo : gamma (universeAlgebra ho) z (n - 1) ≤
      (universeAlgebra ho).act (num (universeAlgebra ho) z (2 ^ (n - 2))) x := by
    have hbase := act_num_gamma_eq_crit_of_value_lt_top z
      (Nat.two_pow_pos (n - 2)) (pow_le_pow_right₀ (by decide) (by omega)) (by omega) hq_lt
    rw [hq_val] at hbase
    exact hbase.symm.le.trans (((universeAlgebra ho).act_strictMono _).monotone hlo)
  have hact1_hi : (universeAlgebra ho).act (num (universeAlgebra ho) z (2 ^ (n - 2))) x <
      gamma (universeAlgebra ho) z n := by
    have hbase := act_num_gamma_eq_gamma_of_value_next z
      (Nat.two_pow_pos (n - 2)) (pow_le_pow_right₀ (by decide) (by omega)) (by omega) hval
    rw [← hbase]
    exact (universeAlgebra ho).act_strictMono _ hhi
  have hact0_dead : gamma (universeAlgebra ho) z n ≤
      (universeAlgebra ho).act (num (universeAlgebra ho) z (2 ^ (n - 3))) x := by
    have hbase := act_num_gamma_ge_of_value_eq_top z
      (Nat.two_pow_pos (n - 3)) (pow_le_pow_right₀ (by decide) (by omega)) (by omega) hdead
    exact hbase.trans (((universeAlgebra ho).act_strictMono _).monotone hlo)
  have hlive : ∀ a : Letters n,
      output z n a x < gamma (universeAlgebra ho) z n ↔
        a.val + 1 = 2 ^ (n - 2) ∨ a.val + 1 = 2 ^ (n - 1) ∨ a.val + 1 = 2 ^ n := by
    intro a
    constructor
    · intro hlt
      by_contra hnot
      push Not at hnot
      rcases hnot with ⟨h1, h2, h3⟩
      by_cases h0 : a.val + 1 = 2 ^ (n - 3)
      · unfold output at hlt; rw [h0] at hlt
        exact hact0_dead.not_gt hlt
      · exact (output_ge_gamma_of_sub_two z hn hlo a h0 h1 h2 h3).not_gt hlt
    · rintro (h1 | h2 | h3)
      · unfold output; rw [h1]; exact hact1_hi
      · unfold output; rw [h2, (universeAlgebra ho).crit_fix _ x hhi]; exact hx_lt_gn
      · unfold output; rw [h3, (universeAlgebra ho).crit_fix _ x hx_lt_gn]; exact hx_lt_gn
  have hval_out : ∀ a : Letters n,
      (a.val + 1 = 2 ^ (n - 1) ∨ a.val + 1 = 2 ^ n) → output z n a x = x := by
    rintro a (h2 | h3)
    · unfold output; rw [h2, (universeAlgebra ho).crit_fix _ x hhi]
    · unfold output; rw [h3, (universeAlgebra ho).crit_fix _ x hx_lt_gn]
  have hp1_ne : 2 ^ (n - 2) ≠ 2 ^ (n - 1) :=
    ne_of_lt (Nat.pow_lt_pow_right (by decide) (by omega))
  have hp2_ne : 2 ^ (n - 2) ≠ 2 ^ n :=
    ne_of_lt (Nat.pow_lt_pow_right (by decide) (by omega))
  apply Prod.ext
  · funext a
    simp only [DotRecoverFullOrbitAtlas.sig, upperSigA, decide_eq_decide]
    exact hlive a
  · funext a b
    simp only [DotRecoverFullOrbitAtlas.sig, upperSigA, decide_eq_decide]
    constructor
    · rintro ⟨hlt, ha, hb⟩
      have ha' := (hlive a).mp ha
      have hb' := (hlive b).mp hb
      rcases hb' with hb1 | hb2 | hb3
      · refine ⟨?_, hb1⟩
        rcases ha' with ha1 | ha2 | ha3
        · exfalso; unfold output at hlt; rw [ha1, hb1] at hlt; exact lt_irrefl _ hlt
        · exact Or.inl ha2
        · exact Or.inr ha3
      · exfalso
        have hbout : output z n b x = x := hval_out b (Or.inl hb2)
        rw [hbout] at hlt
        rcases ha' with ha1 | ha2 | ha3
        · unfold output at hlt; rw [ha1] at hlt
          exact (hhi.trans_le hact1_lo).not_gt hlt
        · rw [hval_out a (Or.inl ha2)] at hlt; exact lt_irrefl _ hlt
        · rw [hval_out a (Or.inr ha3)] at hlt; exact lt_irrefl _ hlt
      · exfalso
        have hbout : output z n b x = x := hval_out b (Or.inr hb3)
        rw [hbout] at hlt
        rcases ha' with ha1 | ha2 | ha3
        · unfold output at hlt; rw [ha1] at hlt
          exact (hhi.trans_le hact1_lo).not_gt hlt
        · rw [hval_out a (Or.inl ha2)] at hlt; exact lt_irrefl _ hlt
        · rw [hval_out a (Or.inr ha3)] at hlt; exact lt_irrefl _ hlt
    · rintro ⟨ha, hb1⟩
      have haout : output z n a x = x := hval_out a ha
      have hbout : gamma (universeAlgebra ho) z (n - 1) ≤ output z n b x := by
        unfold output; rw [hb1]; exact hact1_lo
      refine ⟨?_, (hlive a).mpr (Or.inr ha), (hlive b).mpr (Or.inl hb1)⟩
      rw [haout]
      exact hhi.trans_le hbout

/-- **All-`n` Upper-Band Canonical Classification (Branch A)**:
    for every `n ≥ 4` satisfying `value (2^n) (2^(n-3)) (2^(n-2)) = 2^n` and
    `value (2^(n+1)) (2^(n-2)) (2^(n-1)) = 2^n`, `UpperBandAtlas z n` has the 3 canonical signatures. -/
theorem upperBandAtlas_eq_canonicalA (z : Self ho) {n : ℕ} (hn : 4 ≤ n)
    (hdead : value (2 ^ n) (2 ^ (n - 3)) (2 ^ (n - 2)) = 2 ^ n)
    (hval : value (2 ^ (n + 1)) (2 ^ (n - 2)) (2 ^ (n - 1)) = 2 ^ n) :
    UpperBandAtlas z n = canonicalUpperBandA n := by
  ext s
  constructor
  · rintro ⟨x, hx, rfl⟩
    by_cases hlt : x < gamma (universeAlgebra ho) z (n - 1)
    · exact Or.inl (sig_eq_upperSigA z hn hdead hval hx hlt)
    · have hge := not_lt.mp hlt
      by_cases hlt2 : x < gamma (universeAlgebra ho) z n
      · exact Or.inr (Or.inl (sig_eq_topSig1 z (by omega) hge hlt2))
      · exact Or.inr (Or.inr (sig_eq_topSig2 z (by omega) (not_lt.mp hlt2)))
  · rintro (rfl | rfl | rfl)
    · exact ⟨gamma (universeAlgebra ho) z (n - 2), le_rfl,
        sig_eq_upperSigA z hn hdead hval le_rfl (strict (universeAlgebra ho) z (by omega))⟩
    · exact ⟨gamma (universeAlgebra ho) z (n - 1),
        (strict (universeAlgebra ho) z (by omega)).le,
        sig_eq_topSig1 z (by omega) le_rfl (strict (universeAlgebra ho) z (by omega))⟩
    · exact ⟨gamma (universeAlgebra ho) z n,
        (strict (universeAlgebra ho) z (by omega)).le,
        sig_eq_topSig2 z (by omega) le_rfl⟩

/-- **All-`n` Upper-Band Atlas Invariance (Branch A)**. -/
theorem upperBandAtlas_eq_branchA (z : Self ho) (z' : Self ho') {n : ℕ} (hn : 4 ≤ n)
    (hdead : value (2 ^ n) (2 ^ (n - 3)) (2 ^ (n - 2)) = 2 ^ n)
    (hval : value (2 ^ (n + 1)) (2 ^ (n - 2)) (2 ^ (n - 1)) = 2 ^ n) :
    UpperBandAtlas z n = UpperBandAtlas z' n := by
  rw [upperBandAtlas_eq_canonicalA z hn hdead hval,
      upperBandAtlas_eq_canonicalA z' hn hdead hval]

/-- **All-`n` Separating-Point Bound (Branch A)**: any point `x` whose stage-`n` signature
    is missing from `Atlas z' n` must lie strictly below `γ(n-2)`. -/
theorem separating_lt_gamma_sub_two_branchA (z : Self ho) (z' : Self ho') {n : ℕ} (hn : 4 ≤ n)
    (hdead : value (2 ^ n) (2 ^ (n - 3)) (2 ^ (n - 2)) = 2 ^ n)
    (hval : value (2 ^ (n + 1)) (2 ^ (n - 2)) (2 ^ (n - 1)) = 2 ^ n)
    {x : Set.Iio o} (hx : sig z n x ∉ Atlas z' n) :
    x < gamma (universeAlgebra ho) z (n - 2) := by
  by_contra! hge
  have hmem : sig z n x ∈ UpperBandAtlas z n := ⟨x, hge, rfl⟩
  rw [upperBandAtlas_eq_branchA z z' hn hdead hval] at hmem
  obtain ⟨y, _, hy⟩ := hmem
  exact hx ⟨y, hy⟩

/-! ### Branch B: Shifted sub-algebra `g = num z (2^(n-3))` matches `γ(n-2), γ(n-1), γ n` (5 signatures) -/

/-- Finite Laver-table condition on `A_{n+1}` saying that the left-iterated powers of
    `2^(n-3)` hit `2^(n-2)`, `2^(n-1)`, and `2^n` at steps `2`, `4`, and `8`. -/
def ShiftMatches (n : ℕ) : Prop :=
  iterApp (value (2 ^ (n + 1))) (2 ^ (n - 3)) 2 = 2 ^ (n - 2) ∧
  iterApp (value (2 ^ (n + 1))) (2 ^ (n - 3)) 4 = 2 ^ (n - 1) ∧
  iterApp (value (2 ^ (n + 1))) (2 ^ (n - 3)) 8 = 2 ^ n

/-- Canonical signature on `[γ(n-2), μ(g)) ∩ range(g)` in Branch B. -/
def upperSigBIn (n : ℕ) : Signature n :=
  (fun a => decide (a.val + 1 = 2 ^ (n - 3) ∨ a.val + 1 = 2 ^ (n - 2) ∨
                    a.val + 1 = 2 ^ (n - 1) ∨ a.val + 1 = 2 ^ n),
   fun a b => decide ((a.val + 1 = 2 ^ (n - 1) ∨ a.val + 1 = 2 ^ n) ∧
                      (b.val + 1 = 2 ^ (n - 3) ∨ b.val + 1 = 2 ^ (n - 2))))

/-- Canonical signature on `[γ(n-2), μ(g)) \ range(g)` in Branch B. -/
def upperSigBOut (n : ℕ) : Signature n :=
  (fun a => decide (a.val + 1 = 2 ^ (n - 3) ∨ a.val + 1 = 2 ^ (n - 2) ∨
                    a.val + 1 = 2 ^ (n - 1) ∨ a.val + 1 = 2 ^ n),
   fun a b => decide (((a.val + 1 = 2 ^ (n - 1) ∨ a.val + 1 = 2 ^ n) ∧
                       (b.val + 1 = 2 ^ (n - 3) ∨ b.val + 1 = 2 ^ (n - 2))) ∨
                      (a.val + 1 = 2 ^ (n - 2) ∧ b.val + 1 = 2 ^ (n - 3))))

/-- Canonical signature on `[μ(g), γ(n-1))` in Branch B: only `{2^(n-1), 2^n}` are live,
    both fixing `x`. -/
def upperSigBMid (n : ℕ) : Signature n :=
  (fun a => decide (a.val + 1 = 2 ^ (n - 1) ∨ a.val + 1 = 2 ^ n),
   fun _ _ => false)

/-- The 5 canonical upper-band signatures in Branch B. -/
def canonicalUpperBandB (n : ℕ) : Set (Signature n) :=
  {upperSigBIn n, upperSigBOut n, upperSigBMid n, topSig1 n, topSig2 n}

/-- Helper: `crit (num g 4) = g(g(crit g))` for any self-embedding `g`. -/
private theorem crit_num_four_eq (g : Self ho) :
    (universeAlgebra ho).crit (num (universeAlgebra ho) g 4) =
      (universeAlgebra ho).act g ((universeAlgebra ho).act g ((universeAlgebra ho).crit g)) := by
  have hc2 : (universeAlgebra ho).crit (num (universeAlgebra ho) g 2) =
      (universeAlgebra ho).act g ((universeAlgebra ho).crit g) :=
    (universeAlgebra ho).crit_app g g
  have hfix : (universeAlgebra ho).act (num (universeAlgebra ho) g 2) ((universeAlgebra ho).crit g) =
      (universeAlgebra ho).crit g :=
    (universeAlgebra ho).crit_fix _ _ (by rw [hc2]; exact (universeAlgebra ho).crit_lt g)
  have hact3 : (universeAlgebra ho).act (num (universeAlgebra ho) g 3) ((universeAlgebra ho).crit g) =
      (universeAlgebra ho).act g ((universeAlgebra ho).act g ((universeAlgebra ho).crit g)) := by
    calc (universeAlgebra ho).act (num (universeAlgebra ho) g 3) ((universeAlgebra ho).crit g)
        = (universeAlgebra ho).act ((universeAlgebra ho).app (num (universeAlgebra ho) g 2) g)
            ((universeAlgebra ho).act (num (universeAlgebra ho) g 2) ((universeAlgebra ho).crit g)) := by
            rw [hfix]; rfl
      _ = (universeAlgebra ho).act (num (universeAlgebra ho) g 2)
            ((universeAlgebra ho).act g ((universeAlgebra ho).crit g)) :=
            (universeAlgebra ho).act_app (num (universeAlgebra ho) g 2) g ((universeAlgebra ho).crit g)
      _ = (universeAlgebra ho).act g ((universeAlgebra ho).act g ((universeAlgebra ho).crit g)) :=
            (universeAlgebra ho).act_app g g ((universeAlgebra ho).crit g)
  change (universeAlgebra ho).crit ((universeAlgebra ho).app (num (universeAlgebra ho) g 3) g) = _
  rw [(universeAlgebra ho).crit_app, hact3]

/-- Helper: under `ShiftMatches n`, the sub-embedding `g := num z (2^(n-3))` satisfies
    `k1 g = γ(n-2)`, `k2 g = γ(n-1)`, `gamma g 3 = γ n`, and `Agree (γ n) (num g 2) (num z (2^(n-2)))`. -/
private theorem shift_identities (z : Self ho) {n : ℕ} (hn : 4 ≤ n) (hS : ShiftMatches n) :
    let g := num (universeAlgebra ho) z (2 ^ (n - 3))
    (universeAlgebra ho).act g ((universeAlgebra ho).crit g) = gamma (universeAlgebra ho) z (n - 2) ∧
    (universeAlgebra ho).act g ((universeAlgebra ho).act g ((universeAlgebra ho).crit g)) =
      gamma (universeAlgebra ho) z (n - 1) ∧
    gamma (universeAlgebra ho) g 3 = gamma (universeAlgebra ho) z n ∧
    Agree (universeAlgebra ho) (gamma (universeAlgebra ho) z n)
      (num (universeAlgebra ho) g 2) (num (universeAlgebra ho) z (2 ^ (n - 2))) := by
  rcases hS with ⟨h2, h4, h8⟩
  have ha0_pos : 0 < 2 ^ (n - 3) := Nat.two_pow_pos _
  have ha0_le : 2 ^ (n - 3) ≤ 2 ^ (n + 1) := pow_le_pow_right₀ (by decide) (by omega)
  have hag2 := num_sub_agree z ha0_pos ha0_le 2 (by omega)
  rw [h2] at hag2
  have hag4 := num_sub_agree z ha0_pos ha0_le 4 (by omega)
  rw [h4] at hag4
  have hag8 := num_sub_agree z ha0_pos ha0_le 8 (by omega)
  rw [h8] at hag8
  refine ⟨?_, ?_, ?_, hag2⟩
  · have hc := hag2.crit (.inr (strict (universeAlgebra ho) z (by omega : n - 2 < n)).le)
    rw [show (universeAlgebra ho).crit (num (universeAlgebra ho) (num (universeAlgebra ho) z (2 ^ (n - 3))) 2) =
      (universeAlgebra ho).act (num (universeAlgebra ho) z (2 ^ (n - 3)))
        ((universeAlgebra ho).crit (num (universeAlgebra ho) z (2 ^ (n - 3)))) from
      (universeAlgebra ho).crit_app _ _] at hc
    exact hc
  · have hc := hag4.crit (.inr (strict (universeAlgebra ho) z (by omega : n - 1 < n)).le)
    rw [crit_num_four_eq] at hc
    exact hc
  · exact hag8.crit (.inr le_rfl)

theorem sig_eq_upperSigB_below_mu (z : Self ho) {n : ℕ} (hn : 4 ≤ n) (hS : ShiftMatches n)
    {x : Set.Iio o}
    (hlo : gamma (universeAlgebra ho) z (n - 2) ≤ x)
    (hmu : x < GeminiRecoverUnrelatedMovers.mu (num (universeAlgebra ho) z (2 ^ (n - 3)))) :
    ((∃ u : Set.Iio o, (universeAlgebra ho).act (num (universeAlgebra ho) z (2 ^ (n - 3))) u = x) →
      sig z n x = upperSigBIn n) ∧
    ((¬ ∃ u : Set.Iio o, (universeAlgebra ho).act (num (universeAlgebra ho) z (2 ^ (n - 3))) u = x) →
      sig z n x = upperSigBOut n) := by
  set g := num (universeAlgebra ho) z (2 ^ (n - 3))
  obtain ⟨hk1, hk2, hg3, hag2⟩ := shift_identities z hn hS
  have hx_lt_gn1 : x < gamma (universeAlgebra ho) z (n - 1) := by
    rw [← hk2]; exact hmu.trans (GeminiRecoverUnrelatedMovers.mu_lt_k2 g)
  have hx_lt_gn : x < gamma (universeAlgebra ho) z n :=
    hx_lt_gn1.trans (strict (universeAlgebra ho) z (by omega))
  have hact0_lt : (universeAlgebra ho).act g x < gamma (universeAlgebra ho) z n := by
    rw [← hg3]; exact (GeminiRecoverUnrelatedMovers.act_z_lt_gamma_three_iff g x).mpr hmu
  have hact2g_lt : (universeAlgebra ho).act (num (universeAlgebra ho) g 2) x <
      gamma (universeAlgebra ho) z n := by
    rw [← hg3]; exact (GeminiRecoverUnrelatedMovers.act_num_two_lt_gamma_three_iff g x).mpr hmu
  have hact1_eq : (universeAlgebra ho).act (num (universeAlgebra ho) z (2 ^ (n - 2))) x =
      (universeAlgebra ho).act (num (universeAlgebra ho) g 2) x :=
    (hag2.act x (.inl hact2g_lt.le)).symm
  have hx_lt_act1 : x < (universeAlgebra ho).act (num (universeAlgebra ho) g 2) x := by
    have hle := ((universeAlgebra ho).act_strictMono (num (universeAlgebra ho) g 2)).le_apply (x := x)
    refine lt_of_le_of_ne hle ?_
    intro heq
    have hfix := (DotRecoverFullOrbitAtlas.fixed_iff (num (universeAlgebra ho) g 2) x).mp heq.symm
    have hc2 : (universeAlgebra ho).crit (num (universeAlgebra ho) g 2) =
        gamma (universeAlgebra ho) z (n - 2) := by
      rw [show num (universeAlgebra ho) g 2 = (universeAlgebra ho).app g g from rfl,
        (universeAlgebra ho).crit_app, hk1]
    rw [hc2] at hfix
    exact hlo.not_gt hfix
  have hlive : ∀ a : Letters n,
      output z n a x < gamma (universeAlgebra ho) z n ↔
        a.val + 1 = 2 ^ (n - 3) ∨ a.val + 1 = 2 ^ (n - 2) ∨
        a.val + 1 = 2 ^ (n - 1) ∨ a.val + 1 = 2 ^ n := by
    intro a
    constructor
    · intro hlt
      by_contra hnot
      push Not at hnot
      rcases hnot with ⟨h0, h1, h2, h3⟩
      exact (output_ge_gamma_of_sub_two z hn hlo a h0 h1 h2 h3).not_gt hlt
    · rintro (h0 | h1 | h2 | h3)
      · unfold output; rw [h0]; exact hact0_lt
      · unfold output; rw [h1, hact1_eq]; exact hact2g_lt
      · unfold output; rw [h2, (universeAlgebra ho).crit_fix _ x hx_lt_gn1]; exact hx_lt_gn
      · unfold output; rw [h3, (universeAlgebra ho).crit_fix _ x hx_lt_gn]; exact hx_lt_gn
  have hval_hi : ∀ a : Letters n,
      (a.val + 1 = 2 ^ (n - 1) ∨ a.val + 1 = 2 ^ n) → output z n a x = x := by
    rintro a (h2 | h3)
    · unfold output; rw [h2, (universeAlgebra ho).crit_fix _ x hx_lt_gn1]
    · unfold output; rw [h3, (universeAlgebra ho).crit_fix _ x hx_lt_gn]
  have hact1_le_0 : (universeAlgebra ho).act (num (universeAlgebra ho) g 2) x ≤
      (universeAlgebra ho).act g x :=
    GeminiRecoverUnrelatedMovers.self_app_le g x
  constructor
  · intro hmem
    have heq01 : (universeAlgebra ho).act (num (universeAlgebra ho) g 2) x =
        (universeAlgebra ho).act g x :=
      (GeminiRecoverUnrelatedMovers.self_app_eq_iff_mem_range g x).mpr hmem
    have hval_lo : ∀ a : Letters n,
        (a.val + 1 = 2 ^ (n - 3) ∨ a.val + 1 = 2 ^ (n - 2)) →
          output z n a x = (universeAlgebra ho).act g x := by
      rintro a (h0 | h1)
      · unfold output; rw [h0]
      · unfold output; rw [h1, hact1_eq, heq01]
    have hx_lt_g : x < (universeAlgebra ho).act g x := heq01 ▸ hx_lt_act1
    apply Prod.ext
    · funext a
      simp only [DotRecoverFullOrbitAtlas.sig, upperSigBIn, decide_eq_decide]
      exact hlive a
    · funext a b
      simp only [DotRecoverFullOrbitAtlas.sig, upperSigBIn, decide_eq_decide]
      constructor
      · rintro ⟨hlt, ha, hb⟩
        have ha' := (hlive a).mp ha
        have hb' := (hlive b).mp hb
        rcases ha' with ha0 | ha1 | ha2 | ha3
        · exfalso
          rw [hval_lo a (Or.inl ha0)] at hlt
          rcases hb' with hb0 | hb1 | hb2 | hb3
          · rw [hval_lo b (Or.inl hb0)] at hlt; exact lt_irrefl _ hlt
          · rw [hval_lo b (Or.inr hb1)] at hlt; exact lt_irrefl _ hlt
          · rw [hval_hi b (Or.inl hb2)] at hlt; exact hx_lt_g.not_gt hlt
          · rw [hval_hi b (Or.inr hb3)] at hlt; exact hx_lt_g.not_gt hlt
        · exfalso
          rw [hval_lo a (Or.inr ha1)] at hlt
          rcases hb' with hb0 | hb1 | hb2 | hb3
          · rw [hval_lo b (Or.inl hb0)] at hlt; exact lt_irrefl _ hlt
          · rw [hval_lo b (Or.inr hb1)] at hlt; exact lt_irrefl _ hlt
          · rw [hval_hi b (Or.inl hb2)] at hlt; exact hx_lt_g.not_gt hlt
          · rw [hval_hi b (Or.inr hb3)] at hlt; exact hx_lt_g.not_gt hlt
        · refine ⟨Or.inl ha2, ?_⟩
          rcases hb' with hb0 | hb1 | hb2 | hb3
          · exact Or.inl hb0
          · exact Or.inr hb1
          · exfalso; rw [hval_hi a (Or.inl ha2), hval_hi b (Or.inl hb2)] at hlt; exact lt_irrefl _ hlt
          · exfalso; rw [hval_hi a (Or.inl ha2), hval_hi b (Or.inr hb3)] at hlt; exact lt_irrefl _ hlt
        · refine ⟨Or.inr ha3, ?_⟩
          rcases hb' with hb0 | hb1 | hb2 | hb3
          · exact Or.inl hb0
          · exact Or.inr hb1
          · exfalso; rw [hval_hi a (Or.inr ha3), hval_hi b (Or.inl hb2)] at hlt; exact lt_irrefl _ hlt
          · exfalso; rw [hval_hi a (Or.inr ha3), hval_hi b (Or.inr hb3)] at hlt; exact lt_irrefl _ hlt
      · rintro ⟨ha, hb⟩
        refine ⟨?_, (hlive a).mpr (Or.inr (Or.inr ha)), (hlive b).mpr (by tauto)⟩
        rw [hval_hi a ha, hval_lo b hb]
        exact hx_lt_g
  · intro hnotmem
    have hlt01 : (universeAlgebra ho).act (num (universeAlgebra ho) g 2) x <
        (universeAlgebra ho).act g x :=
      (GeminiRecoverUnrelatedMovers.self_app_lt_iff_not_mem_range g x).mpr hnotmem
    have hx_lt_g : x < (universeAlgebra ho).act g x := hx_lt_act1.trans hlt01
    apply Prod.ext
    · funext a
      simp only [DotRecoverFullOrbitAtlas.sig, upperSigBOut, decide_eq_decide]
      exact hlive a
    · funext a b
      simp only [DotRecoverFullOrbitAtlas.sig, upperSigBOut, decide_eq_decide]
      constructor
      · rintro ⟨hlt, ha, hb⟩
        have ha' := (hlive a).mp ha
        have hb' := (hlive b).mp hb
        rcases ha' with ha0 | ha1 | ha2 | ha3
        · exfalso
          have haout : output z n a x = (universeAlgebra ho).act g x := by unfold output; rw [ha0]
          rw [haout] at hlt
          rcases hb' with hb0 | hb1 | hb2 | hb3
          · unfold output at hlt; rw [hb0] at hlt; exact lt_irrefl _ hlt
          · unfold output at hlt; rw [hb1, hact1_eq] at hlt; exact hlt01.not_gt hlt
          · rw [hval_hi b (Or.inl hb2)] at hlt; exact hx_lt_g.not_gt hlt
          · rw [hval_hi b (Or.inr hb3)] at hlt; exact hx_lt_g.not_gt hlt
        · have haout : output z n a x = (universeAlgebra ho).act (num (universeAlgebra ho) g 2) x := by
            unfold output; rw [ha1, hact1_eq]
          rw [haout] at hlt
          rcases hb' with hb0 | hb1 | hb2 | hb3
          · exact Or.inr ⟨ha1, hb0⟩
          · exfalso; unfold output at hlt; rw [hb1, hact1_eq] at hlt; exact lt_irrefl _ hlt
          · exfalso; rw [hval_hi b (Or.inl hb2)] at hlt; exact hx_lt_act1.not_gt hlt
          · exfalso; rw [hval_hi b (Or.inr hb3)] at hlt; exact hx_lt_act1.not_gt hlt
        · refine Or.inl ⟨Or.inl ha2, ?_⟩
          rcases hb' with hb0 | hb1 | hb2 | hb3
          · exact Or.inl hb0
          · exact Or.inr hb1
          · exfalso; rw [hval_hi a (Or.inl ha2), hval_hi b (Or.inl hb2)] at hlt; exact lt_irrefl _ hlt
          · exfalso; rw [hval_hi a (Or.inl ha2), hval_hi b (Or.inr hb3)] at hlt; exact lt_irrefl _ hlt
        · refine Or.inl ⟨Or.inr ha3, ?_⟩
          rcases hb' with hb0 | hb1 | hb2 | hb3
          · exact Or.inl hb0
          · exact Or.inr hb1
          · exfalso; rw [hval_hi a (Or.inr ha3), hval_hi b (Or.inl hb2)] at hlt; exact lt_irrefl _ hlt
          · exfalso; rw [hval_hi a (Or.inr ha3), hval_hi b (Or.inr hb3)] at hlt; exact lt_irrefl _ hlt
      · rintro (⟨ha, hb0 | hb1⟩ | ⟨ha1, hb0⟩)
        · refine ⟨?_, (hlive a).mpr (Or.inr (Or.inr ha)), (hlive b).mpr (Or.inl hb0)⟩
          rw [hval_hi a ha]; unfold output; rw [hb0]; exact hx_lt_g
        · refine ⟨?_, (hlive a).mpr (Or.inr (Or.inr ha)), (hlive b).mpr (Or.inr (Or.inl hb1))⟩
          rw [hval_hi a ha]; unfold output; rw [hb1, hact1_eq]; exact hx_lt_act1
        · refine ⟨?_, (hlive a).mpr (Or.inr (Or.inl ha1)), (hlive b).mpr (Or.inl hb0)⟩
          unfold output; rw [ha1, hact1_eq, hb0]; exact hlt01

theorem sig_eq_upperSigBMid (z : Self ho) {n : ℕ} (hn : 4 ≤ n) (hS : ShiftMatches n)
    {x : Set.Iio o}
    (hmu : GeminiRecoverUnrelatedMovers.mu (num (universeAlgebra ho) z (2 ^ (n - 3))) ≤ x)
    (hhi : x < gamma (universeAlgebra ho) z (n - 1)) :
    sig z n x = upperSigBMid n := by
  set g := num (universeAlgebra ho) z (2 ^ (n - 3))
  obtain ⟨hk1, hk2, hg3, hag2⟩ := shift_identities z hn hS
  have hlo : gamma (universeAlgebra ho) z (n - 2) ≤ x := by
    rw [← hk1]; exact (GeminiRecoverUnrelatedMovers.k1_lt_mu g).le.trans hmu
  have hx_lt_gn : x < gamma (universeAlgebra ho) z n :=
    hhi.trans (strict (universeAlgebra ho) z (by omega))
  have hact0_dead : ¬ ((universeAlgebra ho).act g x < gamma (universeAlgebra ho) z n) := by
    rw [← hg3, GeminiRecoverUnrelatedMovers.act_z_lt_gamma_three_iff g x]
    exact not_lt.mpr hmu
  have hact1_dead : ¬ ((universeAlgebra ho).act (num (universeAlgebra ho) z (2 ^ (n - 2))) x <
      gamma (universeAlgebra ho) z n) := by
    intro hlt
    have heq := hag2.act x (.inr hlt.le)
    have hlt' : (universeAlgebra ho).act (num (universeAlgebra ho) g 2) x <
        gamma (universeAlgebra ho) g 3 := by
      rw [heq, hg3]; exact hlt
    exact (not_lt.mpr hmu) ((GeminiRecoverUnrelatedMovers.act_num_two_lt_gamma_three_iff g x).mp hlt')
  have hlive : ∀ a : Letters n,
      output z n a x < gamma (universeAlgebra ho) z n ↔
        a.val + 1 = 2 ^ (n - 1) ∨ a.val + 1 = 2 ^ n := by
    intro a
    constructor
    · intro hlt
      by_contra hnot
      push Not at hnot
      rcases hnot with ⟨h2, h3⟩
      by_cases h0 : a.val + 1 = 2 ^ (n - 3)
      · unfold output at hlt; rw [h0] at hlt; exact hact0_dead hlt
      · by_cases h1 : a.val + 1 = 2 ^ (n - 2)
        · unfold output at hlt; rw [h1] at hlt; exact hact1_dead hlt
        · exact (output_ge_gamma_of_sub_two z hn hlo a h0 h1 h2 h3).not_gt hlt
    · rintro (h2 | h3)
      · unfold output; rw [h2, (universeAlgebra ho).crit_fix _ x hhi]; exact hx_lt_gn
      · unfold output; rw [h3, (universeAlgebra ho).crit_fix _ x hx_lt_gn]; exact hx_lt_gn
  have hval_hi : ∀ a : Letters n,
      (a.val + 1 = 2 ^ (n - 1) ∨ a.val + 1 = 2 ^ n) → output z n a x = x := by
    rintro a (h2 | h3)
    · unfold output; rw [h2, (universeAlgebra ho).crit_fix _ x hhi]
    · unfold output; rw [h3, (universeAlgebra ho).crit_fix _ x hx_lt_gn]
  apply Prod.ext
  · funext a
    simp only [DotRecoverFullOrbitAtlas.sig, upperSigBMid, decide_eq_decide]
    exact hlive a
  · funext a b
    simp only [DotRecoverFullOrbitAtlas.sig, upperSigBMid, decide_eq_false_iff_not]
    rintro ⟨hlt, ha, hb⟩
    rw [hval_hi a ((hlive a).mp ha), hval_hi b ((hlive b).mp hb)] at hlt
    exact lt_irrefl _ hlt

/-- **All-`n` Upper-Band Canonical Classification (Branch B)**:
    for every `n ≥ 4` satisfying `ShiftMatches n`, `UpperBandAtlas z n` has the 5 canonical signatures. -/
theorem upperBandAtlas_eq_canonicalB (z : Self ho) {n : ℕ} (hn : 4 ≤ n) (hS : ShiftMatches n) :
    UpperBandAtlas z n = canonicalUpperBandB n := by
  set g := num (universeAlgebra ho) z (2 ^ (n - 3))
  obtain ⟨hk1, hk2, _, _⟩ := shift_identities z hn hS
  ext s
  constructor
  · rintro ⟨x, hx, rfl⟩
    by_cases hlt1 : x < gamma (universeAlgebra ho) z (n - 1)
    · by_cases hmu : x < GeminiRecoverUnrelatedMovers.mu g
      · by_cases hmem : ∃ u : Set.Iio o, (universeAlgebra ho).act g u = x
        · exact Or.inl ((sig_eq_upperSigB_below_mu z hn hS hx hmu).1 hmem)
        · exact Or.inr (Or.inl ((sig_eq_upperSigB_below_mu z hn hS hx hmu).2 hmem))
      · exact Or.inr (Or.inr (Or.inl (sig_eq_upperSigBMid z hn hS (not_lt.mp hmu) hlt1)))
    · have hge1 := not_lt.mp hlt1
      by_cases hlt2 : x < gamma (universeAlgebra ho) z n
      · exact Or.inr (Or.inr (Or.inr (Or.inl (sig_eq_topSig1 z (by omega) hge1 hlt2))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (sig_eq_topSig2 z (by omega) (not_lt.mp hlt2)))))
  · rintro (rfl | rfl | rfl | rfl | rfl)
    · refine ⟨gamma (universeAlgebra ho) z (n - 2), le_rfl, ?_⟩
      have hmu : gamma (universeAlgebra ho) z (n - 2) < GeminiRecoverUnrelatedMovers.mu g := by
        rw [← hk1]; exact GeminiRecoverUnrelatedMovers.k1_lt_mu g
      exact (sig_eq_upperSigB_below_mu z hn hS le_rfl hmu).1 ⟨(universeAlgebra ho).crit g, hk1⟩
    · obtain ⟨x, hx1, hx2, hx3⟩ := GeminiRecoverUnrelatedMovers.exists_gap_below_mu g
      have hlo : gamma (universeAlgebra ho) z (n - 2) ≤ x := by rw [← hk1]; exact hx1.le
      refine ⟨x, hlo, (sig_eq_upperSigB_below_mu z hn hS hlo hx2).2 ?_⟩
      rintro ⟨u, hu⟩; exact hx3 u hu
    · have hlo : gamma (universeAlgebra ho) z (n - 2) ≤ GeminiRecoverUnrelatedMovers.mu g := by
        rw [← hk1]; exact (GeminiRecoverUnrelatedMovers.k1_lt_mu g).le
      have hhi : GeminiRecoverUnrelatedMovers.mu g < gamma (universeAlgebra ho) z (n - 1) := by
        rw [← hk2]; exact GeminiRecoverUnrelatedMovers.mu_lt_k2 g
      exact ⟨GeminiRecoverUnrelatedMovers.mu g, hlo, sig_eq_upperSigBMid z hn hS le_rfl hhi⟩
    · exact ⟨gamma (universeAlgebra ho) z (n - 1),
        (strict (universeAlgebra ho) z (by omega)).le,
        sig_eq_topSig1 z (by omega) le_rfl (strict (universeAlgebra ho) z (by omega))⟩
    · exact ⟨gamma (universeAlgebra ho) z n,
        (strict (universeAlgebra ho) z (by omega)).le,
        sig_eq_topSig2 z (by omega) le_rfl⟩

/-- **All-`n` Upper-Band Atlas Invariance (Branch B)**. -/
theorem upperBandAtlas_eq_branchB (z : Self ho) (z' : Self ho') {n : ℕ} (hn : 4 ≤ n)
    (hS : ShiftMatches n) :
    UpperBandAtlas z n = UpperBandAtlas z' n := by
  rw [upperBandAtlas_eq_canonicalB z hn hS, upperBandAtlas_eq_canonicalB z' hn hS]

/-- **All-`n` Separating-Point Bound (Branch B)**: any point `x` whose stage-`n` signature
    is missing from `Atlas z' n` must lie strictly below `γ(n-2)`. -/
theorem separating_lt_gamma_sub_two_branchB (z : Self ho) (z' : Self ho') {n : ℕ} (hn : 4 ≤ n)
    (hS : ShiftMatches n) {x : Set.Iio o} (hx : sig z n x ∉ Atlas z' n) :
    x < gamma (universeAlgebra ho) z (n - 2) := by
  by_contra! hge
  have hmem : sig z n x ∈ UpperBandAtlas z n := ⟨x, hge, rfl⟩
  rw [upperBandAtlas_eq_branchB z z' hn hS] at hmem
  obtain ⟨y, _, hy⟩ := hmem
  exact hx ⟨y, hy⟩

end UpperBandInvariance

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

/-- **Branch B (`ShiftMatches n`) holds unconditionally for every odd `n ≥ 5`**. -/
theorem branchB_of_odd {n : ℕ} (hn : 5 ≤ n) (hodd : Odd n) : ShiftMatches n := by
  set m := n + 1
  set a := 2 ^ (n - 3)
  have hm : 6 ≤ m := by omega
  have heven_m : Even m := by rcases hodd with ⟨r, hr⟩; exact ⟨r + 1, by omega⟩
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
  have h16a : 2 ^ m = 16 * a := by
    change 2 ^ (n + 1) = 16 * 2 ^ (n - 3)
    rw [show n + 1 = (n - 3) + 4 by omega, pow_add]; ring
  -- Step 2: `a * a = 2a`.
  have hs2 : value (2 ^ m) a a = 2 * a := by
    rw [value_sub_four_diag_odd hn hodd, h2a]
  have hm1 : 2 ^ (m - 1) = 8 * a := by simpa [m] using h8a
  have hm2 : 2 ^ (m - 2) = 4 * a := by
    rw [show m - 2 = n - 1 by omega]; exact h4a
  have hm3 : 2 ^ (m - 3) = 2 * a := by
    rw [show m - 3 = n - 2 by omega]; exact h2a
  have hm4 : 2 ^ (m - 4) = a := by
    rw [show m - 4 = n - 3 by omega]
  -- Step 3: `(2a) * a = 3a` (from `quarter_sub_two_pow_parity` at `m`, odd `k = m - 3`).
  have hs3 : value (2 ^ m) (2 * a) a = 3 * a := by
    have hk_odd : Odd (m - 3) := by rcases heven_m with ⟨r, hr⟩; exact ⟨r - 2, by omega⟩
    have hq := (quarter_sub_two_pow_parity (n := m) (k := m - 3) (by omega) le_rfl).2 hk_odd
    have hle_a : a ≤ 2 ^ (m - 3 - 1) := by rw [show m - 3 - 1 = m - 4 by omega, hm4]
    have h := hq.2.2 a ha_pos hle_a
    rw [hm2, hm3, show 4 * a - 2 * a = 2 * a by omega] at h
    omega
  -- Step 4: `(3a) * a = 4a` (from `quarter_sub_two_pow_parity` at `m`, even `k = m - 4`).
  have hs4 : value (2 ^ m) (3 * a) a = 4 * a := by
    have hk_even : Even (m - 4) := by rcases heven_m with ⟨r, hr⟩; exact ⟨r - 2, by omega⟩
    have hq := (quarter_sub_two_pow_parity (n := m) (k := m - 4) (by omega) (by omega)).1 hk_even
    have h := hq.2.2 a ha_pos (by rw [hm4])
    rw [hm2, hm4, show 4 * a - a = 3 * a by omega] at h
    omega
  -- Step 5: `(4a) * a = 5a` and `(4a) * (2a) = 6a` (from `value_quarter_row` at `m`).
  have hs5 : value (2 ^ m) (4 * a) a = 5 * a := by
    have h := value_quarter_row (n := m) (b := a) (by omega) ha_pos (by omega)
    rw [hm2] at h; omega
  have h4a_2a : value (2 ^ m) (4 * a) (2 * a) = 6 * a := by
    have h := value_quarter_row (n := m) (b := 2 * a) (by omega) (by omega) (by omega)
    rw [hm2] at h; omega
  -- Step 6: `(5a) * a = 6a` via LD `(5a)*(5a) = (4a)*(a*a) = 6a` and `p_m(5a) ∣ 4a`.
  have hs6 : value (2 ^ m) (5 * a) a = 6 * a := by
    have h5a5a : value (2 ^ m) (5 * a) (5 * a) = 6 * a := by
      calc value (2 ^ m) (5 * a) (5 * a)
          = value (2 ^ m) (value (2 ^ m) (4 * a) a) (value (2 ^ m) (4 * a) a) := by rw [hs5]
        _ = value (2 ^ m) (4 * a) (value (2 ^ m) a a) :=
            (dyadic_left_distrib m (by omega) (by omega) ha_pos (by omega) ha_pos (by omega)).symm
        _ = value (2 ^ m) (4 * a) (2 * a) := by rw [hs2]
        _ = 6 * a := h4a_2a
    -- `p_n(5a) = p_{n-1}(a) = 2a` (Lemma 0 + quarter row in `A_{n-1}`), so `p_m(5a) ∣ 4a`.
    have hfh_prev : FirstHit (2 ^ (n - 1)) a (2 * a) := by
      have h := firstHit_quarter_row (n := n - 1) (by omega)
      simpa [a, show n - 1 - 2 = n - 3 by omega, show n - 1 - 1 = n - 2 by omega, h2a] using h
    have hfh_n : FirstHit (2 ^ n) (5 * a) (2 * a) := by
      have h := (firstHit_upper_half_shift (m := n) (x := a) (p := 2 * a) (by omega) ha_pos (by omega)).mpr hfh_prev
      rwa [show 2 ^ (n - 1) + a = 5 * a by omega] at h
    have hhit_n : value (2 ^ n) (5 * a) (2 ^ (n - 2)) = 2 ^ n := by
      rw [h2a]
      exact (hit_iff_dvd (by omega) (by omega) hfh_n (by omega) (by omega)).mpr dvd_rfl
    have hhit_m : value (2 ^ m) (5 * a) (2 ^ (n - 1)) = 2 ^ m := by
      have h := hit_next_double (n := n) (r := n - 2) (by omega) (by omega) (by omega) hhit_n
      rwa [show n - 2 + 1 = n - 1 by omega] at h
    have hmod : (5 * a) % 2 ^ (n - 1) = a % 2 ^ (n - 1) := by
      rw [h4a, show 5 * a = 1 * (4 * a) + a by omega, Nat.mul_add_mod_self_right]
    rw [← value_eq_of_mod_hit (r := n - 1) (by omega) (by omega) (by omega) hhit_m
      (by omega) (by omega) ha_pos (by omega) hmod, h5a5a]
  -- Step 7: `(6a) * a = 7a` (Lemma 0.3 at `m`, `j = m - 3`).
  have hs7 : value (2 ^ m) (6 * a) a = 7 * a := by
    have h := value_half_sub_two_pow (m := m) (j := m - 3) (b := a) (by omega) (by omega) ha_pos (by omega)
    rw [hm1, hm3, show 8 * a - 2 * a = 6 * a by omega] at h
    omega
  -- Step 8: `(7a) * a = 8a` (Lemma 0.3 at `m`, `j = m - 4`).
  have hs8 : value (2 ^ m) (7 * a) a = 8 * a := by
    have h := value_half_sub_two_pow (m := m) (j := m - 4) (b := a) (by omega) (by omega) ha_pos (by omega)
    rw [hm1, hm4, show 8 * a - a = 7 * a by omega] at h
    omega
  -- Assemble `iterApp (value (2^(n+1))) a` at steps `2, 4, 8`.
  have hi2 : iterApp (value (2 ^ m)) a 2 = 2 * a := by
    simp only [iterApp]; exact hs2
  have hi4 : iterApp (value (2 ^ m)) a 4 = 4 * a := by
    simp only [iterApp, hs2, hs3, hs4]
  have hi8 : iterApp (value (2 ^ m)) a 8 = 8 * a := by
    simp only [iterApp, hs2, hs3, hs4, hs5, hs6, hs7, hs8]
  exact ⟨by rw [hi2, h2a], by rw [hi4, h4a], by rw [hi8, h8a]⟩

/-- **UNCONDITIONAL ALL-`n` UPPER-BAND ATLAS INVARIANCE**:
    for EVERY `n ≥ 4`, EVERY two limit ranks `o, o'`, and EVERY two strong movers
    `z : Self ho`, `z' : Self ho'`,
    `UpperBandAtlas z n = UpperBandAtlas z' n` (with zero finite Laver-table hypotheses!). -/
theorem upperBandAtlas_eq_unconditional {o : Ordinal.{u}} {ho : IsSuccPrelimit o}
    {o' : Ordinal.{v}} {ho' : IsSuccPrelimit o'}
    (z : Self ho) (z' : Self ho') {n : ℕ} (hn : 4 ≤ n) :
    UpperBandAtlas z n = UpperBandAtlas z' n := by
  rcases Nat.even_or_odd n with heven | hodd
  · obtain ⟨hdead, hval⟩ := branchA_of_even hn heven
    exact upperBandAtlas_eq_branchA z z' hn hdead hval
  · have hn5 : 5 ≤ n := by rcases hodd with ⟨r, hr⟩; omega
    exact upperBandAtlas_eq_branchB z z' hn (branchB_of_odd hn5 hodd)

/-- **UNCONDITIONAL ALL-`n` SEPARATING-POINT BOUND**:
    for EVERY `n ≥ 4`, EVERY two limit ranks `o, o'`, EVERY two strong movers
    `z : Self ho`, `z' : Self ho'`, and EVERY source point `x < o`,
    if `sig z n x ∉ Atlas z' n`, then `x < γ z (n - 2)`. -/
theorem separating_lt_gamma_sub_two_unconditional {o : Ordinal.{u}} {ho : IsSuccPrelimit o}
    {o' : Ordinal.{v}} {ho' : IsSuccPrelimit o'} (z : Self ho) (z' : Self ho') {n : ℕ}
    (hn : 4 ≤ n) {x : Set.Iio o} (hx : sig z n x ∉ Atlas z' n) :
    x < gamma (universeAlgebra ho) z (n - 2) := by
  by_contra! hge
  have hmem : sig z n x ∈ UpperBandAtlas z n := ⟨x, hge, rfl⟩
  rw [upperBandAtlas_eq_unconditional z z' hn] at hmem
  obtain ⟨y, _, hy⟩ := hmem
  exact hx ⟨y, hy⟩

end AllNParityAndUnconditionalUpperBand

#print axioms eighth_row_parity
#print axioms quarter_sub_two_pow_parity
#print axioms branchA_of_even
#print axioms forbidden_band_even
#print axioms branchB_of_odd
#print axioms upperBandAtlas_eq_unconditional
#print axioms separating_lt_gamma_sub_two_unconditional

end LogicUnity.CrossRepo.GeminiRecoverUpperBandParity
