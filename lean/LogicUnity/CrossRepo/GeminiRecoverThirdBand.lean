import LogicUnity.CrossRepo.GeminiRecoverAtlasBridge

/-!
# RECOVER: All-`n` Third-Band Period Classification, `[γ(n-3), o)` Atlas Invariance, and Unconditional Stage-7 Third Band

Proves general all-`n` Laver-table period laws at the third band `2^(n-3)` and applies them
to establish all-`n` mover- and rank-independent atlas invariance on `[γ(n-3), o)` (Row 12 `RECOVER`):

1. **All-`n` Upper-Half Period Preservation** (`firstHit_upper_half`, `n ≥ 1`):
   For every `n ≥ 1` and every `a` with `2^(n-1) < a < 2^n`,
   `FirstHit (2^n) a p ↔ FirstHit (2^(n-1)) (a - 2^(n-1)) p`.
   No upper-half row ever doubles its period from `A_{n-1}` to `A_n`.
2. **All-`n` Third-Band Period Classification Above `2^(n-3)`** (`live_at_sub_three_ge_eighth`, `n ≥ 5`):
   Whenever `FirstHit (2^n) (2^(n-3)) (2^(n-1))` holds, every `a ∈ [2^(n-3), 2^n]` with
   `value (2^n) a (2^(n-3)) < 2^n` must lie in `{1, 2, 3, 4, 5, 6, 8} * 2^(n-3)`.
3. **All-`n` Third-Band `[γ(n-3), o)` Atlas Invariance** (`thirdBandAtlas_eq`,
   `separating_lt_gamma_sub_three`, `n ≥ 5`):
   Whenever `FirstHit (2^n) (2^(n-3)) (2^(n-1))`, `value (2^(n+1)) (2^(n-3)) (2^(n-3)) = 2^(n-2)`,
   and `∀ a, 0 < a → a < 2^(n-3) → value (2^n) a (2^(n-3)) = 2^n` (observed at `n = 7, 11`),
   the stage-`n` signature on `[γ(n-3), o)` is a fixed lift of the stage-3 signature of
   `g := num z (2^(n-3))` on `[crit g, o)`. Hence for all limit ranks `o, o'` and all strong
   movers `z : Self ho`, `z' : Self ho'`, `ThirdBandAtlas z n = ThirdBandAtlas z' n`, and every
   separating point `x` (`sig z n x ∉ Atlas z' n`) satisfies `x < γ z (n - 3)`.
4. **Unconditional Stage-7 Third-Band Invariance** (`thirdBandAtlas_seven_eq`,
   `separating_lt_gamma_four_stage_seven`):
   Pure kernel verification (no `native_decide`, no `sorry`) of the three finite-table facts at
   `n = 7` yields `ThirdBandAtlas z 7 = ThirdBandAtlas z' 7` and `sig z 7 x ∉ Atlas z' 7 → x < γ z 4`
   unconditionally for all strong movers and all limit ranks.
-/

set_option maxHeartbeats 2000000
set_option maxRecDepth 2048

namespace LogicUnity.CrossRepo.GeminiRecoverThirdBand

open LogicUnity.TrackA ZFSet Ordinal Order Function Proofs.III25
open LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages
open LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy
open Horizon LaverFBridge AppRibbonCopy RealizeQiSource RealizeAbstractTables AppDyadicCritical
open RealizeAbstractRestriction DotRecoverFullOrbitAtlas GeminiRecoverAtlasBridge
open scoped Classical

universe u v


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


section EmbeddingBridge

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

end EmbeddingBridge

section EighthRowPeriodLaws


private theorem firstHit_unique_local {n a p₁ p₂ : ℕ} (ha : 0 < a) (haN : a ≤ 2 ^ n)
    (h1 : FirstHit (2 ^ n) a p₁) (h2 : FirstHit (2 ^ n) a p₂) : p₁ = p₂ := by
  have hp1_le : p₁ ≤ 2 ^ n :=
    Nat.le_of_dvd (Nat.two_pow_pos n) ((topColumn_iff_periods_dvd _).mp (dyadic_top n) a p₁ ha haN h1)
  have hp2_le : p₂ ≤ 2 ^ n :=
    Nat.le_of_dvd (Nat.two_pow_pos n) ((topColumn_iff_periods_dvd _).mp (dyadic_top n) a p₂ ha haN h2)
  have ht1 : value (2 ^ n) a p₁ = 2 ^ n := (hit_iff_dvd ha haN h1 h1.1 hp1_le).mpr dvd_rfl
  have ht2 : value (2 ^ n) a p₂ = 2 ^ n := (hit_iff_dvd ha haN h2 h2.1 hp2_le).mpr dvd_rfl
  have hd1 : p₂ ∣ p₁ := (hit_iff_dvd ha haN h2 h1.1 hp1_le).mp ht1
  have hd2 : p₁ ∣ p₂ := (hit_iff_dvd ha haN h1 h2.1 hp2_le).mp ht2
  exact Nat.dvd_antisymm hd2 hd1

/-- **All-`n` Eighth-Row Period Dichotomy**: for every `n ≥ 4`, the period of `2^(n-3)` in `A_n`
    is either `2^(n-2)` or `2^(n-1)`. -/
theorem eighth_period_dichotomy {n : ℕ} (hn : 4 ≤ n) :
    FirstHit (2 ^ n) (2 ^ (n - 3)) (2 ^ (n - 2)) ∨
    FirstHit (2 ^ n) (2 ^ (n - 3)) (2 ^ (n - 1)) := by
  set a := 2 ^ (n - 3)
  have ha_pos : 0 < a := Nat.two_pow_pos _
  have ha_lt_n : a < 2 ^ n := Nat.pow_lt_pow_right (by decide) (by omega)
  have ha_lt_prev : a < 2 ^ (n - 1) := Nat.pow_lt_pow_right (by decide) (by omega)
  obtain ⟨p, hp⟩ := firstHit_any_row (N := 2 ^ n) ha_pos ha_lt_n.le
  obtain ⟨t, _, rfl⟩ := firstHit_eq_two_pow ha_pos ha_lt_n.le hp
  have hlt_top := firstHit_lt_top_of_lt ha_pos ha_lt_n hp
  have ht_le : t ≤ n - 1 := by
    have := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp hlt_top
    omega
  -- In `A_{n-1}`, `a = 2^((n-1)-2)` has period `2^(n-2)` (`firstHit_quarter_row`),
  -- so `value (2^(n-1)) a a = 2^(n-2) < 2^(n-1)`, forcing `t ≥ n - 2`.
  have hprev_val : value (2 ^ (n - 1)) a a = 2 ^ (n - 2) := by
    have h1 := value_quarter_row (n := n - 1) (by omega) (Nat.two_pow_pos (n - 3)) le_rfl
    have hsub : n - 1 - 2 = n - 3 := by omega
    rw [hsub] at h1
    have hsum : 2 ^ (n - 3) + 2 ^ (n - 3) = 2 ^ (n - 2) := by
      rw [show n - 2 = (n - 3) + 1 by omega, pow_succ, Nat.mul_two]
    change value (2 ^ (n - 1)) (2 ^ (n - 3)) (2 ^ (n - 3)) = 2 ^ (n - 2)
    rw [h1, hsum]
  have ht_ge : n - 2 ≤ t := by
    by_contra! hlt
    have hle_a : t ≤ n - 3 := by omega
    have htop : value (2 ^ n) a a = 2 ^ n :=
      (hit_iff_dvd ha_pos ha_lt_n.le hp ha_pos ha_lt_n.le).mpr (pow_dvd_pow 2 hle_a)
    have hproj := value_proj_le (m := n - 1) (n := n) (by omega) ha_pos ha_lt_n.le ha_pos ha_lt_n.le
    rw [htop, positiveResidue_identity ha_pos ha_lt_prev.le, hprev_val] at hproj
    have hpr_top : PositiveResidue (2 ^ (n - 1)) (2 ^ n) = 2 ^ (n - 1) := by
      unfold PositiveResidue
      have hpow : 2 ^ n = 2 * 2 ^ (n - 1) := by
        conv_lhs => rw [show n = (n - 1) + 1 by omega, pow_succ, Nat.mul_comm]
      have hpos : 0 < 2 ^ (n - 1) := Nat.two_pow_pos _
      have h1 : 2 ^ n - 1 = 1 * 2 ^ (n - 1) + (2 ^ (n - 1) - 1) := by omega
      rw [h1, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt (by omega : 2 ^ (n - 1) - 1 < 2 ^ (n - 1))]
      omega
    rw [hpr_top] at hproj
    have : 2 ^ (n - 2) < 2 ^ (n - 1) := Nat.pow_lt_pow_right (by decide) (by omega)
    omega
  have hcases : t = n - 2 ∨ t = n - 1 := by omega
  rcases hcases with rfl | rfl
  · exact Or.inl hp
  · exact Or.inr hp

/-- Self-application of the eighth-row in `A_n` takes only the two values `2^(n-2)` or `3 * 2^(n-2)`. -/
private theorem eighth_self_cases {n : ℕ} (hn : 4 ≤ n) :
    value (2 ^ n) (2 ^ (n - 3)) (2 ^ (n - 3)) = 2 ^ (n - 2) ∨
    value (2 ^ n) (2 ^ (n - 3)) (2 ^ (n - 3)) = 3 * 2 ^ (n - 2) := by
  set a := 2 ^ (n - 3)
  have ha_pos : 0 < a := Nat.two_pow_pos _
  have ha_lt_n : a < 2 ^ n := Nat.pow_lt_pow_right (by decide) (by omega)
  have ha_lt_prev : a < 2 ^ (n - 1) := Nat.pow_lt_pow_right (by decide) (by omega)
  have hpow1 : 2 ^ (n - 1) = 2 * 2 ^ (n - 2) := by
    conv_lhs => rw [show n - 1 = (n - 2) + 1 by omega, pow_succ, Nat.mul_comm]
  have hpow : 2 ^ n = 2 * 2 ^ (n - 1) := by
    conv_lhs => rw [show n = (n - 1) + 1 by omega, pow_succ, Nat.mul_comm]
  have hprev_val : value (2 ^ (n - 1)) a a = 2 ^ (n - 2) := by
    have h1 := value_quarter_row (n := n - 1) (by omega) (Nat.two_pow_pos (n - 3)) le_rfl
    have hsub : n - 1 - 2 = n - 3 := by omega
    rw [hsub] at h1
    have hsum : 2 ^ (n - 3) + 2 ^ (n - 3) = 2 ^ (n - 2) := by
      rw [show n - 2 = (n - 3) + 1 by omega, pow_succ, Nat.mul_two]
    change value (2 ^ (n - 1)) (2 ^ (n - 3)) (2 ^ (n - 3)) = 2 ^ (n - 2)
    rw [h1, hsum]
  have hproj := value_proj_le (m := n - 1) (n := n) (by omega) ha_pos ha_lt_n.le ha_pos ha_lt_n.le
  rw [positiveResidue_identity ha_pos ha_lt_prev.le, hprev_val] at hproj
  set y := value (2 ^ n) a a
  have hy_range := value_range ha_pos ha_lt_n.le ha_pos ha_lt_n.le
  have hy_pos : 0 < y := hy_range.1
  have hy_le : y ≤ 2 ^ n := hy_range.2.1
  unfold PositiveResidue at hproj
  have hdiv := Nat.div_add_mod (y - 1) (2 ^ (n - 1))
  have hq_lt : (y - 1) / 2 ^ (n - 1) < 2 := by
    rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _)]; omega
  match hq : (y - 1) / 2 ^ (n - 1) with
  | 0 => left; rw [hq, Nat.mul_zero, Nat.zero_add] at hdiv; omega
  | 1 => right; rw [hq, Nat.mul_one] at hdiv; omega
  | k + 2 => omega

/-- **Self-Application Characterization (Half-Period)**: for `n ≥ 4`,
    `FirstHit (2^n) (2^(n-3)) (2^(n-1)) ↔ value (2^n) (2^(n-3)) (2^(n-3)) = 2^(n-2)`. -/
theorem eighth_self_iff_half_period {n : ℕ} (hn : 4 ≤ n) :
    FirstHit (2 ^ n) (2 ^ (n - 3)) (2 ^ (n - 1)) ↔
      value (2 ^ n) (2 ^ (n - 3)) (2 ^ (n - 3)) = 2 ^ (n - 2) := by
  set a := 2 ^ (n - 3)
  have ha_pos : 0 < a := Nat.two_pow_pos _
  have ha_lt : a < 2 ^ n := Nat.pow_lt_pow_right (by decide) (by omega)
  have h2a : 2 ^ (n - 2) = 2 * a := by
    conv_lhs => rw [show n - 2 = (n - 3) + 1 by omega, pow_succ, Nat.mul_comm]
  have h4a : 2 ^ (n - 1) = 4 * a := by
    have : 2 ^ (n - 1) = 2 * 2 ^ (n - 2) := by
      conv_lhs => rw [show n - 1 = (n - 2) + 1 by omega, pow_succ, Nat.mul_comm]
    omega
  have h8a : 2 ^ n = 8 * a := by
    have : 2 ^ n = 2 * 2 ^ (n - 1) := by
      conv_lhs => rw [show n = (n - 1) + 1 by omega, pow_succ, Nat.mul_comm]
    omega
  constructor
  · intro hp
    obtain ⟨v, _, hv_eq, hform⟩ := pigeonhole_half_period (by omega) ha_pos ha_lt hp
    have hv : v = n - 3 := ((Nat.pow_right_injective (by decide : 1 < 2)) hv_eq).symm
    subst v
    have hf := hform a ha_pos (by omega)
    rw [Nat.div_eq_of_lt (by omega : a - 1 < a), Nat.mod_eq_of_lt (by omega : a - 1 < a)] at hf
    omega
  · intro hself
    -- LD gives `a * (2a) = (a * a) * (a * a) = (2a) * (2a) = 4a < 8a`,
    -- ruling out `FirstHit (8a) a (2a)`.
    have h2a_2a : value (2 ^ n) (2 ^ (n - 2)) (2 ^ (n - 2)) = 2 ^ (n - 1) := by
      have h1 := value_quarter_row (n := n) (by omega) (Nat.two_pow_pos (n - 2)) le_rfl
      omega
    have ha_2a : value (2 ^ n) a (2 ^ (n - 2)) = 2 ^ (n - 1) := by
      calc value (2 ^ n) a (2 ^ (n - 2))
          = value (2 ^ n) a (value (2 ^ n) a a) := by rw [hself]
        _ = value (2 ^ n) (value (2 ^ n) a a) (value (2 ^ n) a a) :=
            dyadic_left_distrib n ha_pos ha_lt.le ha_pos ha_lt.le ha_pos ha_lt.le
        _ = value (2 ^ n) (2 ^ (n - 2)) (2 ^ (n - 2)) := by rw [hself]
        _ = 2 ^ (n - 1) := h2a_2a
    rcases eighth_period_dichotomy hn with hq | hh
    · exfalso
      have htop : value (2 ^ n) a (2 ^ (n - 2)) = 2 ^ n :=
        (hit_iff_dvd ha_pos ha_lt.le hq (Nat.two_pow_pos _) (by omega)).mpr dvd_rfl
      omega
    · exact hh

/-- **Self-Application Characterization (Quarter-Period)**: for `n ≥ 4`,
    `FirstHit (2^n) (2^(n-3)) (2^(n-2)) ↔ value (2^n) (2^(n-3)) (2^(n-3)) = 3 * 2^(n-2)`. -/
theorem eighth_self_iff_quarter_period {n : ℕ} (hn : 4 ≤ n) :
    FirstHit (2 ^ n) (2 ^ (n - 3)) (2 ^ (n - 2)) ↔
      value (2 ^ n) (2 ^ (n - 3)) (2 ^ (n - 3)) = 3 * 2 ^ (n - 2) := by
  have ha_pos : 0 < 2 ^ (n - 3) := Nat.two_pow_pos _
  have ha_lt : 2 ^ (n - 3) < 2 ^ n := Nat.pow_lt_pow_right (by decide) (by omega)
  have hne_per : 2 ^ (n - 2) ≠ 2 ^ (n - 1) :=
    ne_of_lt (Nat.pow_lt_pow_right (by decide) (by omega))
  have hne_val : 2 ^ (n - 2) ≠ 3 * 2 ^ (n - 2) := by
    have : 0 < 2 ^ (n - 2) := Nat.two_pow_pos _
    omega
  constructor
  · intro hq
    rcases eighth_self_cases hn with hlow | hhigh
    · exfalso
      have hh := (eighth_self_iff_half_period hn).mpr hlow
      exact hne_per (firstHit_unique_local ha_pos ha_lt.le hq hh)
    · exact hhigh
  · intro hhigh
    rcases eighth_period_dichotomy hn with hq | hh
    · exact hq
    · exfalso
      have hlow := (eighth_self_iff_half_period hn).mp hh
      omega

/-- **No Consecutive Half-Period Eighth-Rows**: for every `n ≥ 4`, if `2^(n-3)` has period
    `2^(n-1)` in `A_n`, then `2^(n-2)` MUST have period `2^(n-1)` (and NOT `2^n`) in `A_{n+1}`. -/
theorem no_consecutive_half_period_eighth {n : ℕ} (hn : 4 ≤ n)
    (hp : FirstHit (2 ^ n) (2 ^ (n - 3)) (2 ^ (n - 1))) :
    FirstHit (2 ^ (n + 1)) (2 ^ (n - 2)) (2 ^ (n - 1)) := by
  set a := 2 ^ (n - 3)
  have ha_pos : 0 < a := Nat.two_pow_pos _
  have h2a : 2 ^ (n - 2) = 2 * a := by
    conv_lhs => rw [show n - 2 = (n - 3) + 1 by omega, pow_succ, Nat.mul_comm]
  have h4a : 2 ^ (n - 1) = 4 * a := by
    have : 2 ^ (n - 1) = 2 * 2 ^ (n - 2) := by
      conv_lhs => rw [show n - 1 = (n - 2) + 1 by omega, pow_succ, Nat.mul_comm]
    omega
  have h8a : 2 ^ n = 8 * a := by
    have : 2 ^ n = 2 * 2 ^ (n - 1) := by
      conv_lhs => rw [show n = (n - 1) + 1 by omega, pow_succ, Nat.mul_comm]
    omega
  have h16a : 2 ^ (n + 1) = 16 * a := by
    rw [pow_succ, Nat.mul_comm, h8a]; ring
  have hsub3 : n + 1 - 3 = n - 2 := by omega
  have hsub2 : n + 1 - 2 = n - 1 := by omega
  have hsub1 : n + 1 - 1 = n := by omega
  rcases eighth_period_dichotomy (n := n + 1) (by omega) with hq | hh
  · rwa [hsub3, hsub2] at hq
  · exfalso
    rw [hsub3, hsub1] at hh
    -- From `p_{n+1}(2a) = 8a`, `pigeonhole_half_period` gives explicit values on `2a`.
    obtain ⟨v2, _, hv2_eq, hform2⟩ := pigeonhole_half_period (n := n + 1) (by omega)
      (by omega : 0 < 2 ^ (n - 2)) (by omega : 2 ^ (n - 2) < 2 ^ (n + 1))
      (by simpa [hsub1] using hh)
    have hv2 : v2 = n - 2 := ((Nat.pow_right_injective (by decide : 1 < 2)) hv2_eq).symm
    subst v2
    have hpow_v2 : 2 ^ (n - 2 + 1) = 4 * a := by rw [pow_succ, Nat.mul_comm, h2a]; ring
    have h2a_a : value (2 ^ (n + 1)) (2 * a) a = 3 * a := by
      have hf := hform2 a ha_pos (by rw [hsub1]; omega)
      rw [h2a] at hf
      rw [Nat.div_eq_of_lt (by omega : a - 1 < 2 * a),
        Nat.mod_eq_of_lt (by omega : a - 1 < 2 * a)] at hf
      omega
    have h2a_a1 : value (2 ^ (n + 1)) (2 * a) (a + 1) = 3 * a + 1 := by
      have hf := hform2 (a + 1) (by omega) (by rw [hsub1]; omega)
      rw [h2a] at hf
      rw [Nat.div_eq_of_lt (by omega : a + 1 - 1 < 2 * a),
        Nat.mod_eq_of_lt (by omega : a + 1 - 1 < 2 * a)] at hf
      omega
    have h2a_2a : value (2 ^ (n + 1)) (2 * a) (2 * a) = 4 * a := by
      have hf := hform2 (2 * a) (by omega) (by rw [hsub1]; omega)
      rw [h2a] at hf
      rw [Nat.div_eq_of_lt (by omega : 2 * a - 1 < 2 * a),
        Nat.mod_eq_of_lt (by omega : 2 * a - 1 < 2 * a)] at hf
      omega
    have h2a_4a : value (2 ^ (n + 1)) (2 * a) (4 * a) = 8 * a := by
      have hf := hform2 (4 * a) (by omega) (by rw [hsub1]; omega)
      rw [h2a] at hf
      have h1 : 4 * a - 1 = (2 * a) * 1 + (2 * a - 1) := by omega
      rw [h1, Nat.mul_add_div (by omega : 0 < 2 * a),
        Nat.div_eq_of_lt (by omega : 2 * a - 1 < 2 * a),
        Nat.mul_comm (2 * a) 1, Nat.mul_add_mod_self_right,
        Nat.mod_eq_of_lt (by omega : 2 * a - 1 < 2 * a), hpow_v2] at hf
      omega
    -- Row recurrence on `2a` at `a` gives `(3a) *_{n+1} (2a + 1) = 3a + 1`, so `p_{n+1}(3a) ∣ 4a`.
    have h3a_4a : value (2 ^ (n + 1)) (3 * a) (4 * a) = 2 ^ (n + 1) := by
      have hstep := (value_source (2 ^ (n + 1))).next (by omega : 0 < 2 * a) (by omega) ha_pos (by omega)
      rw [h2a_a, h2a_a1] at hstep
      obtain ⟨p3, hp3⟩ := firstHit_any_row (N := 2 ^ (n + 1)) (by omega : 0 < 3 * a) (by omega)
      obtain ⟨t3, _, rfl⟩ := firstHit_eq_two_pow (by omega : 0 < 3 * a) (by omega) hp3
      have hp3_le : 2 ^ t3 ≤ 2 * a := by
        by_contra! hgt
        have hlt := value_strictMono_of_firstHit (by omega : 0 < 3 * a) (by omega) hp3
          (by omega : 0 < 1) (by omega : 1 < 2 * a + 1) (by omega)
        rw [(value_source (2 ^ (n + 1))).first (by omega : 0 < 3 * a) (by omega)] at hlt
        omega
      have hdvd : 2 ^ t3 ∣ 4 * a := by
        have h1 : t3 ≤ n - 2 := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp (by omega)
        exact h4a ▸ pow_dvd_pow 2 (by omega : t3 ≤ n - 1)
      exact (hit_iff_dvd (by omega : 0 < 3 * a) (by omega) hp3 (by omega : 0 < 4 * a) (by omega)).mpr hdvd
    -- Meanwhile `p_n(a) = 4a` gives `a *_n (2a) = 4a`, so `a *_{n+1} (2a) ∈ {4a, 12a}`,
    -- and since `p_{n+1}(2a) = 8a`, `(2a) *_{n+1} (a *_{n+1} (2a)) = (2a) *_{n+1} (4a) = 8a`.
    have ha_2a_n : value (2 ^ n) a (2 * a) = 4 * a := by
      have hself := (eighth_self_iff_half_period hn).mp hp
      have hq : value (2 ^ n) (2 ^ (n - 2)) (2 ^ (n - 2)) = 2 ^ (n - 1) := by
        have h1 := value_quarter_row (n := n) (by omega) (Nat.two_pow_pos (n - 2)) le_rfl
        omega
      calc value (2 ^ n) a (2 * a)
          = value (2 ^ n) a (value (2 ^ n) a a) := by rw [hself, h2a]
        _ = value (2 ^ n) (value (2 ^ n) a a) (value (2 ^ n) a a) :=
            dyadic_left_distrib n ha_pos (by omega) ha_pos (by omega) ha_pos (by omega)
        _ = value (2 ^ n) (2 ^ (n - 2)) (2 ^ (n - 2)) := by rw [hself]
        _ = 4 * a := by rw [hq, h4a]
    set w := value (2 ^ (n + 1)) a (2 * a)
    have hw_range := value_range (N := 2 ^ (n + 1)) ha_pos (by omega) (by omega : 0 < 2 * a) (by omega)
    have hw_proj := value_proj_le (m := n) (n := n + 1) (by omega) ha_pos (by omega) (by omega : 0 < 2 * a) (by omega)
    rw [positiveResidue_identity ha_pos (by omega),
      positiveResidue_identity (by omega : 0 < 2 * a) (by omega), ha_2a_n] at hw_proj
    have hw_cases : w = 4 * a ∨ w = 12 * a := by
      change PositiveResidue (2 ^ n) w = 4 * a at hw_proj
      unfold PositiveResidue at hw_proj
      have hdiv := Nat.div_add_mod (w - 1) (2 ^ n)
      have hq_lt : (w - 1) / 2 ^ n < 2 := by
        rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos n)]; omega
      match hq : (w - 1) / 2 ^ n with
      | 0 => left; rw [hq, Nat.mul_zero, Nat.zero_add] at hdiv; omega
      | 1 => right; rw [hq, Nat.mul_one] at hdiv; omega
      | k + 2 => omega
    have hway1 : value (2 ^ (n + 1)) (2 * a) w = 8 * a := by
      rcases hw_cases with hw4 | hw12
      · rw [hw4, h2a_4a]
      · rw [hw12, show 12 * a = 4 * a + 2 ^ n by omega,
          value_add_period (by omega : 0 < 2 * a) (by omega) (by simpa [h2a] using hh) (by omega) (by omega),
          h2a_4a]
    have hway2 : value (2 ^ (n + 1)) (2 * a) w = 2 ^ (n + 1) := by
      calc value (2 ^ (n + 1)) (2 * a) w
          = value (2 ^ (n + 1)) (value (2 ^ (n + 1)) (2 * a) a)
              (value (2 ^ (n + 1)) (2 * a) (2 * a)) :=
            dyadic_left_distrib (n + 1) (by omega) (by omega) ha_pos (by omega) (by omega) (by omega)
        _ = value (2 ^ (n + 1)) (3 * a) (4 * a) := by rw [h2a_a, h2a_2a]
        _ = 2 ^ (n + 1) := h3a_4a
    omega

/-- Corollary: if `2^(n-3)` has half-period `2^(n-1)` in `A_n`, then at stage `n + 1`
    the eighth-row `2^(n-2)` is dead at `2^(n-1)` and has self-application `3 * 2^(n-1)`. -/
theorem dead_next_of_half_period {n : ℕ} (hn : 4 ≤ n)
    (hp : FirstHit (2 ^ n) (2 ^ (n - 3)) (2 ^ (n - 1))) :
    value (2 ^ (n + 1)) (2 ^ (n - 2)) (2 ^ (n - 1)) = 2 ^ (n + 1) ∧
    value (2 ^ (n + 1)) (2 ^ (n - 2)) (2 ^ (n - 2)) = 3 * 2 ^ (n - 1) := by
  have hq := no_consecutive_half_period_eighth hn hp
  have h1 : value (2 ^ (n + 1)) (2 ^ (n - 2)) (2 ^ (n - 1)) = 2 ^ (n + 1) :=
    (hit_iff_dvd (Nat.two_pow_pos _) (pow_le_pow_right₀ (by decide) (by omega)) hq
      (Nat.two_pow_pos _) (pow_le_pow_right₀ (by decide) (by omega))).mpr dvd_rfl
  have h2 : value (2 ^ (n + 1)) (2 ^ (n - 2)) (2 ^ (n - 2)) = 3 * 2 ^ (n - 1) := by
    have hiff := (eighth_self_iff_quarter_period (n := n + 1) (by omega)).mp
      (by simpa [show n + 1 - 3 = n - 2 by omega, show n + 1 - 2 = n - 1 by omega] using hq)
    simpa [show n + 1 - 3 = n - 2 by omega, show n + 1 - 2 = n - 1 by omega] using hiff
  exact ⟨h1, h2⟩

/-- **Forced Next-Stage Step & Three-Eighths Law**: for every `n ≥ 5`, if `2^(n-3)` has
    half-period `2^(n-1)` in `A_n`, then in `A_{n+1}` we unconditionally have:
    - `value (2^(n+1)) (2^(n-2)) (2^(n-3)) = 3 * 2^(n-3)`
    - `FirstHit (2^(n+1)) (3 * 2^(n-3)) (2^(n-1))`
    - `value (2^(n+1)) (3 * 2^(n-3)) (2^(n-3)) = 2^(n-1)` -/
theorem eighth_next_step_and_three_eighths {n : ℕ} (hn : 5 ≤ n)
    (hp : FirstHit (2 ^ n) (2 ^ (n - 3)) (2 ^ (n - 1))) :
    value (2 ^ (n + 1)) (2 ^ (n - 2)) (2 ^ (n - 3)) = 3 * 2 ^ (n - 3) ∧
    FirstHit (2 ^ (n + 1)) (3 * 2 ^ (n - 3)) (2 ^ (n - 1)) ∧
    value (2 ^ (n + 1)) (3 * 2 ^ (n - 3)) (2 ^ (n - 3)) = 2 ^ (n - 1) := by
  set a := 2 ^ (n - 3)
  have ha_pos : 0 < a := Nat.two_pow_pos _
  have h2a : 2 ^ (n - 2) = 2 * a := by
    conv_lhs => rw [show n - 2 = (n - 3) + 1 by omega, pow_succ, Nat.mul_comm]
  have h4a : 2 ^ (n - 1) = 4 * a := by
    have : 2 ^ (n - 1) = 2 * 2 ^ (n - 2) := by
      conv_lhs => rw [show n - 1 = (n - 2) + 1 by omega, pow_succ, Nat.mul_comm]
    omega
  have h8a : 2 ^ n = 8 * a := by
    have : 2 ^ n = 2 * 2 ^ (n - 1) := by
      conv_lhs => rw [show n = (n - 1) + 1 by omega, pow_succ, Nat.mul_comm]
    omega
  have h16a : 2 ^ (n + 1) = 16 * a := by
    rw [pow_succ, Nat.mul_comm, h8a]; ring
  -- Step 1: By `no_consecutive_half_period_eighth` at `n - 1`, `2^(n-4)` is dead at `a` in `A_{n-1}`.
  have hprev_dead : value (2 ^ (n - 1)) (2 ^ (n - 4)) a = 2 ^ (n - 1) := by
    have hsub3 : n - 1 - 3 = n - 4 := by omega
    have hsub2 : n - 1 - 2 = n - 3 := by omega
    have hsub1 : n - 1 - 1 = n - 2 := by omega
    rcases eighth_period_dichotomy (n := n - 1) (by omega) with hq | hh
    · rw [hsub3, hsub2] at hq
      exact (hit_iff_dvd (Nat.two_pow_pos _) (pow_le_pow_right₀ (by decide) (by omega)) hq
        ha_pos (by omega)).mpr dvd_rfl
    · exfalso
      rw [hsub3, hsub1] at hh
      have hbad := no_consecutive_half_period_eighth (n := n - 1) (by omega)
        (by simpa [hsub3, hsub1] using hh)
      rw [show n - 1 + 1 = n by omega, hsub2, hsub1] at hbad
      have heq := firstHit_unique_local ha_pos (by omega) hp hbad
      omega
  -- Step 2: For every `1 ≤ c < 2a` with `c ≠ a`, `p_n(2a + c) ≤ a` (hence `p_{n+1}(2a + c) ∣ 2a`).
  have hstep_ne : ∀ c, 0 < c → c < 2 * a → c ≠ a →
      value (2 ^ (n + 1)) (2 * a + c) (2 * a + 1) = 2 * a + c + 1 := by
    intro c hc hc_lt hc_ne
    set y := 2 * a + c
    have hy_pos : 0 < y := by omega
    have hy_lt_n : y < 2 ^ n := by omega
    have hy_lt_next : y < 2 ^ (n + 1) := by omega
    -- First `p_n(y) ∣ 2a` by `live_at_sub_two_subset` at `n`.
    obtain ⟨pn, hpn⟩ := firstHit_any_row (N := 2 ^ n) hy_pos hy_lt_n.le
    obtain ⟨tn, _, rfl⟩ := firstHit_eq_two_pow hy_pos hy_lt_n.le hpn
    have hyn_dead2a : value (2 ^ n) y (2 * a) = 2 ^ n := by
      have hle := (value_range hy_pos hy_lt_n.le (by omega : 0 < 2 * a) (by omega)).2.1
      by_contra hne
      have hlt : value (2 ^ n) y (2 ^ (n - 2)) < 2 ^ n := by rw [h2a]; omega
      rcases live_at_sub_two_subset (by omega) hy_pos hy_lt_n.le hlt with e | e | e | e <;> omega
    have htn_dvd_2a : 2 ^ tn ∣ 2 * a :=
      (hit_iff_dvd hy_pos hy_lt_n.le hpn (by omega : 0 < 2 * a) (by omega)).mp hyn_dead2a
    -- Next `value (2^(n-1)) c a = 4a` by `live_at_sub_two_subset` at `n - 1` + `hprev_dead`.
    have hc_dead_prev : value (2 ^ (n - 1)) c a = 2 ^ (n - 1) := by
      have hle := (value_range hc (by omega : c ≤ 2 ^ (n - 1)) ha_pos (by omega)).2.1
      by_contra hne
      have hlt : value (2 ^ (n - 1)) c (2 ^ (n - 1 - 2)) < 2 ^ (n - 1) := by
        rw [show n - 1 - 2 = n - 3 by omega]
        exact lt_of_le_of_ne hle hne
      rcases live_at_sub_two_subset (n := n - 1) (by omega) hc (by omega) hlt with e | e | e | e
      · rw [show n - 1 - 3 = n - 4 by omega] at e
        rw [e, show n - 1 - 2 = n - 3 by omega] at hlt
        exact hlt.ne hprev_dead
      · rw [show n - 1 - 2 = n - 3 by omega] at e; exact hc_ne e
      · rw [show n - 1 - 1 = n - 2 by omega] at e; omega
      · omega
    -- Hence `value (2^n) y a = value (2^n) y (a + 2a) = value (2^n) (2a) (value (2^n) c a) = 8a`.
    have hy_eq_q : y = value (2 ^ n) (2 * a) c := by
      have hq := value_quarter_row (n := n) (by omega) hc (by omega)
      rw [h2a] at hq; omega
    have h3a_eq_q : 3 * a = value (2 ^ n) (2 * a) a := by
      have hq := value_quarter_row (n := n) (by omega) ha_pos (by omega)
      rw [h2a] at hq; omega
    obtain ⟨kn, hkn⟩ := htn_dvd_2a
    have hkn' : kn * 2 ^ tn = 2 * a := by rw [hkn]; ring
    have hy_add : value (2 ^ n) y (a + 2 * a) = value (2 ^ n) y a := by
      rw [← hkn']
      exact value_add_mul_period hy_pos hy_lt_n hpn ha_pos (by omega)
    have hca_dvd : 2 ^ (n - 1) ∣ value (2 ^ n) c a := by
      have hproj := value_proj_le (m := n - 1) (n := n) (by omega) hc (by omega) ha_pos (by omega)
      rw [positiveResidue_identity hc (by omega),
        positiveResidue_identity ha_pos (by omega), hc_dead_prev] at hproj
      set u := value (2 ^ n) c a
      have hu_pos : 0 < u := (value_range hc (by omega) ha_pos (by omega)).1
      unfold PositiveResidue at hproj
      have hdiv := Nat.div_add_mod (u - 1) (2 ^ (n - 1))
      have hmod : (u - 1) % 2 ^ (n - 1) = 2 ^ (n - 1) - 1 := by omega
      rw [hmod] at hdiv
      refine ⟨(u - 1) / 2 ^ (n - 1) + 1, ?_⟩
      have hpos1 : 0 < 2 ^ (n - 1) := Nat.two_pow_pos _
      rw [Nat.mul_add, Nat.mul_one]
      omega
    have h2a_ca : value (2 ^ n) (2 * a) (value (2 ^ n) c a) = 2 ^ n := by
      have hca_r := value_range (N := 2 ^ n) hc (by omega) ha_pos (by omega)
      have hfq := firstHit_quarter_row (n := n) (by omega)
      rw [h2a] at hfq
      exact (hit_iff_dvd (by omega : 0 < 2 * a) (by omega) hfq hca_r.1 hca_r.2.1).mpr hca_dvd
    have hya_top : value (2 ^ n) y a = 2 ^ n := by
      calc value (2 ^ n) y a
          = value (2 ^ n) y (a + 2 * a) := hy_add.symm
        _ = value (2 ^ n) (value (2 ^ n) (2 * a) c) (value (2 ^ n) (2 * a) a) := by
            rw [← hy_eq_q, ← h3a_eq_q, show a + 2 * a = 3 * a by omega]
        _ = value (2 ^ n) (2 * a) (value (2 ^ n) c a) :=
            (dyadic_left_distrib n (by omega) (by omega) hc (by omega) ha_pos (by omega)).symm
        _ = 2 ^ n := h2a_ca
    have htn_le : tn ≤ n - 3 := by
      have hdvd : 2 ^ tn ∣ a := (hit_iff_dvd hy_pos hy_lt_n.le hpn ha_pos (by omega)).mp hya_top
      exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp (Nat.le_of_dvd ha_pos hdvd)
    -- By `period_next`, `p_{n+1}(y) ≤ 2 * 2^tn ≤ 2^(n-2) = 2a`, so `p_{n+1}(y) ∣ 2a`.
    obtain ⟨pnext, hpnext⟩ := firstHit_any_row (N := 2 ^ (n + 1)) hy_pos hy_lt_next.le
    obtain ⟨tnext, _, rfl⟩ := firstHit_eq_two_pow hy_pos hy_lt_next.le hpnext
    have heval1 : evalL n (shiftWord (y - 1)) = y := by
      rw [shiftWord_eval, Nat.sub_add_cancel hy_pos]; exact positiveResidue_identity hy_pos hy_lt_n.le
    have heval2 : evalL (n + 1) (shiftWord (y - 1)) = y := by
      rw [shiftWord_eval, Nat.sub_add_cancel hy_pos]; exact positiveResidue_identity hy_pos hy_lt_next.le
    have hnext_le : 2 ^ tnext ≤ 2 * 2 ^ tn := by
      have h1 : FirstHit (2 ^ n) (evalL n (shiftWord (y - 1))) (2 ^ tn) := by rw [heval1]; exact hpn
      have h2 : FirstHit (2 ^ (n + 1)) (evalL (n + 1) (shiftWord (y - 1))) (2 ^ tnext) := by
        rw [heval2]; exact hpnext
      exact period_next h1 h2
    have htnext_le : tnext ≤ n - 2 := by
      have h1 : 2 ^ tnext ≤ 2 ^ (tn + 1) := by rw [pow_succ, Nat.mul_comm]; exact hnext_le
      have h2 : tnext ≤ tn + 1 := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp h1
      omega
    obtain ⟨k, hk⟩ := pow_dvd_pow 2 htnext_le
    have hk' : k * 2 ^ tnext = 2 * a := by rw [← h2a, hk]; ring
    have hper := value_add_mul_period (k := k) hy_pos hy_lt_next hpnext (by omega : 0 < 1) (by omega)
    rw [show 1 + k * 2 ^ tnext = 2 * a + 1 by omega,
      (value_source (2 ^ (n + 1))).first hy_pos hy_lt_next] at hper
    exact hper
  -- Step 3: Induction gives `value (2^(n+1)) (2a) b = 2a + b` for `1 ≤ b ≤ a`.
  have h2a_linear : ∀ b, 0 < b → b ≤ a → value (2 ^ (n + 1)) (2 * a) b = 2 * a + b := by
    intro b hb
    induction b with
    | zero => omega
    | succ b ih =>
      intro hba
      cases b with
      | zero => exact (value_source (2 ^ (n + 1))).first (by omega) (by omega)
      | succ b =>
        rw [(value_source (2 ^ (n + 1))).next (by omega) (by omega) (by omega) (by omega),
          ih (by omega) (by omega), hstep_ne (b + 1) (by omega) (by omega) (by omega)]
        omega
  have h2a_a : value (2 ^ (n + 1)) (2 * a) a = 3 * a := by
    have := h2a_linear a ha_pos le_rfl; omega
  -- Step 4: Prove `FirstHit (2^(n+1)) (3a) (4a)`.
  -- Upper bound: `p_n(3a) ≤ 2a`, so `p_{n+1}(3a) ≤ 4a` by `period_next`.
  obtain ⟨p3n, hp3n⟩ := firstHit_any_row (N := 2 ^ n) (by omega : 0 < 3 * a) (by omega)
  obtain ⟨t3n, _, rfl⟩ := firstHit_eq_two_pow (by omega : 0 < 3 * a) (by omega) hp3n
  have h3a_dead_n : value (2 ^ n) (3 * a) (2 * a) = 2 ^ n := by
    have hle := (value_range (N := 2 ^ n) (by omega : 0 < 3 * a) (by omega)
      (by omega : 0 < 2 * a) (by omega)).2.1
    by_contra hne
    have hlt : value (2 ^ n) (3 * a) (2 ^ (n - 2)) < 2 ^ n := by rw [h2a]; omega
    rcases live_at_sub_two_subset (by omega) (by omega : 0 < 3 * a) (by omega) hlt with e | e | e | e <;> omega
  have ht3n_le : t3n ≤ n - 2 := by
    have hdvd : 2 ^ t3n ∣ 2 ^ (n - 2) :=
      (hit_iff_dvd (by omega : 0 < 3 * a) (by omega) hp3n (Nat.two_pow_pos _) (by omega)).mp
        (by rw [h2a]; exact h3a_dead_n)
    exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp (Nat.le_of_dvd (Nat.two_pow_pos _) hdvd)
  obtain ⟨p3, hp3⟩ := firstHit_any_row (N := 2 ^ (n + 1)) (by omega : 0 < 3 * a) (by omega)
  obtain ⟨t3, _, rfl⟩ := firstHit_eq_two_pow (by omega : 0 < 3 * a) (by omega) hp3
  have ht3_le : t3 ≤ n - 1 := by
    have he1 : evalL n (shiftWord (3 * a - 1)) = 3 * a := by
      rw [shiftWord_eval, Nat.sub_add_cancel (by omega)]; exact positiveResidue_identity (by omega) (by omega)
    have he2 : evalL (n + 1) (shiftWord (3 * a - 1)) = 3 * a := by
      rw [shiftWord_eval, Nat.sub_add_cancel (by omega)]; exact positiveResidue_identity (by omega) (by omega)
    have hnext := period_next
      (by rw [he1]; exact hp3n : FirstHit (2 ^ n) (evalL n (shiftWord (3 * a - 1))) (2 ^ t3n))
      (by rw [he2]; exact hp3 : FirstHit (2 ^ (n + 1)) (evalL (n + 1) (shiftWord (3 * a - 1))) (2 ^ t3))
    have h1 : 2 ^ t3 ≤ 2 ^ (t3n + 1) := by rw [pow_succ, Nat.mul_comm]; exact hnext
    have h2 : t3 ≤ t3n + 1 := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp h1
    omega
  -- Lower bound: if `t3 ≤ n - 2`, then `(3a) *_{n+1} (2a + 1) = 3a + 1`, so `(2a) *_{n+1} (2a) = 4a`,
  -- contradicting `dead_next_of_half_period` (`(2a) *_{n+1} (2a) = 3 * 4a = 12a`).
  have ht3_ge : n - 1 ≤ t3 := by
    by_contra! hlt
    have ht3_le2 : t3 ≤ n - 2 := by omega
    obtain ⟨k, hk⟩ := pow_dvd_pow 2 ht3_le2
    have hk' : k * 2 ^ t3 = 2 * a := by rw [← h2a, hk]; ring
    have h3a_step : value (2 ^ (n + 1)) (3 * a) (2 * a + 1) = 3 * a + 1 := by
      have hper := value_add_mul_period (k := k) (by omega : 0 < 3 * a) (by omega) hp3 (by omega : 0 < 1) (by omega)
      rw [show 1 + k * 2 ^ t3 = 2 * a + 1 by omega,
        (value_source (2 ^ (n + 1))).first (by omega) (by omega)] at hper
      exact hper
    have h2a_lin2 : ∀ b, 0 < b → b ≤ 2 * a → value (2 ^ (n + 1)) (2 * a) b = 2 * a + b := by
      intro b hb
      induction b with
      | zero => omega
      | succ b ih =>
        intro hb2
        cases b with
        | zero => exact (value_source (2 ^ (n + 1))).first (by omega) (by omega)
        | succ b =>
          rw [(value_source (2 ^ (n + 1))).next (by omega) (by omega) (by omega) (by omega),
            ih (by omega) (by omega)]
          by_cases hba : b + 1 = a
          · rw [hba, show 2 * a + a = 3 * a by omega, h3a_step]; omega
          · rw [hstep_ne (b + 1) (by omega) (by omega) hba]; omega
    have h2a_2a_low : value (2 ^ (n + 1)) (2 * a) (2 * a) = 4 * a := by
      have := h2a_lin2 (2 * a) (by omega) le_rfl; omega
    have h2a_2a_high := (dead_next_of_half_period (by omega) hp).2
    rw [h2a, h4a] at h2a_2a_high
    omega
  have ht3_eq : t3 = n - 1 := le_antisymm ht3_le ht3_ge
  subst ht3_eq
  -- Step 5: Prove `value (2^(n+1)) (3a) a = 4a`.
  -- First compute `value (2^n) (3a) a = 4a` via LD at level `n`.
  have h3a_a_n : value (2 ^ n) (3 * a) a = 4 * a := by
    obtain ⟨k3n, hk3n⟩ := pow_dvd_pow 2 ht3n_le
    have hk3n' : k3n * 2 ^ t3n = 2 * a := by rw [← h2a, hk3n]; ring
    have hper := value_add_mul_period (k := k3n) (by omega : 0 < 3 * a) (by omega) hp3n ha_pos (by omega)
    rw [hk3n', show a + 2 * a = 3 * a by omega] at hper
    have h3a_q : 3 * a = value (2 ^ n) (2 * a) a := by
      have hq := value_quarter_row (n := n) (by omega) ha_pos (by omega)
      rw [h2a] at hq; omega
    have hself_n : value (2 ^ n) a a = 2 * a := by
      rw [← h2a]; exact (eighth_self_iff_half_period (by omega)).mp hp
    have h2a_2a_n : value (2 ^ n) (2 * a) (2 * a) = 4 * a := by
      have hq := value_quarter_row (n := n) (by omega) (by omega : 0 < 2 * a) (by omega)
      rw [h2a] at hq; omega
    calc value (2 ^ n) (3 * a) a
        = value (2 ^ n) (3 * a) (3 * a) := hper.symm
      _ = value (2 ^ n) (value (2 ^ n) (2 * a) a) (value (2 ^ n) (2 * a) a) := by rw [← h3a_q]
      _ = value (2 ^ n) (2 * a) (value (2 ^ n) a a) :=
          (dyadic_left_distrib n (by omega) (by omega) ha_pos (by omega) ha_pos (by omega)).symm
      _ = value (2 ^ n) (2 * a) (2 * a) := by rw [hself_n]
      _ = 4 * a := h2a_2a_n
  -- Project `value (2^(n+1)) (3a) (2a)` to `A_n`: equals `8a` mod `8a`, and `< 16a` since `2a < 4a = p_{n+1}(3a)`.
  have h3a_2a_next : value (2 ^ (n + 1)) (3 * a) (2 * a) = 8 * a := by
    have hproj := value_proj_le (m := n) (n := n + 1) (by omega)
      (by omega : 0 < 3 * a) (by omega) (by omega : 0 < 2 * a) (by omega)
    rw [positiveResidue_identity (by omega : 0 < 3 * a) (by omega),
      positiveResidue_identity (by omega : 0 < 2 * a) (by omega), h3a_dead_n] at hproj
    set z2 := value (2 ^ (n + 1)) (3 * a) (2 * a)
    have hz2_r := value_range (N := 2 ^ (n + 1)) (by omega : 0 < 3 * a) (by omega)
      (by omega : 0 < 2 * a) (by omega)
    have hz2_ne : z2 ≠ 2 ^ (n + 1) := fun heq => by
      have hdvd := (hit_iff_dvd (by omega : 0 < 3 * a) (by omega) hp3 (by omega : 0 < 2 * a) (by omega)).mp heq
      have hle := Nat.le_of_dvd (by omega : 0 < 2 * a) hdvd
      omega
    change PositiveResidue (2 ^ n) z2 = 2 ^ n at hproj
    unfold PositiveResidue at hproj
    have hdiv := Nat.div_add_mod (z2 - 1) (2 ^ n)
    have hq_lt : (z2 - 1) / 2 ^ n < 2 := by
      rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos n)]; omega
    match hq : (z2 - 1) / 2 ^ n with
    | 0 => rw [hq, Nat.mul_zero, Nat.zero_add] at hdiv; omega
    | 1 => exfalso; rw [hq, Nat.mul_one] at hdiv; omega
    | k + 2 => omega
  -- Finally `value (2^(n+1)) (3a) a < value (2^(n+1)) (3a) (2a) = 8a`, and `≡ 4a (mod 8a)`, so `= 4a`.
  have h3a_a_next : value (2 ^ (n + 1)) (3 * a) a = 4 * a := by
    have hlt := value_strictMono_of_firstHit (by omega : 0 < 3 * a) (by omega) hp3
      ha_pos (by omega : a < 2 * a) (by omega)
    rw [h3a_2a_next] at hlt
    have hproj := value_proj_le (m := n) (n := n + 1) (by omega)
      (by omega : 0 < 3 * a) (by omega) ha_pos (by omega)
    rw [positiveResidue_identity (by omega : 0 < 3 * a) (by omega),
      positiveResidue_identity ha_pos (by omega), h3a_a_n] at hproj
    set z1 := value (2 ^ (n + 1)) (3 * a) a
    have hz1_pos : 0 < z1 := (value_range (N := 2 ^ (n + 1)) (by omega : 0 < 3 * a) (by omega)
      ha_pos (by omega)).1
    rw [positiveResidue_identity hz1_pos (by omega)] at hproj
    exact hproj
  refine ⟨by rw [h2a]; exact h2a_a, hp3, by rw [h4a]; exact h3a_a_next⟩

end EighthRowPeriodLaws


/-! ## Section 2. All-`n` Upper-Half Period Preservation and Third-Band Period Classification -/

section ThirdBandPeriodClassification

/-- **All-`n` Upper-Half Period Preservation**: for every `n ≥ 1` and `2^(n-1) < a < 2^n`,
    the period of `a` in `A_n` equals the period of `a - 2^(n-1)` in `A_{n-1}`. -/
theorem firstHit_upper_half {n a p : ℕ} (hn : 1 ≤ n)
    (ha_lo : 2 ^ (n - 1) < a) (ha_hi : a < 2 ^ n) :
    FirstHit (2 ^ n) a p ↔ FirstHit (2 ^ (n - 1)) (a - 2 ^ (n - 1)) p := by
  have h2n : 2 ^ n = 2 * 2 ^ (n - 1) := by
    conv_lhs => rw [show n = (n - 1) + 1 by omega, pow_succ, Nat.mul_comm]
  have ha_pos : 0 < a := by omega
  have ha'_pos : 0 < a - 2 ^ (n - 1) := by omega
  have ha'_lt : a - 2 ^ (n - 1) < 2 ^ (n - 1) := by omega
  have hres_a : PositiveResidue (2 ^ (n - 1)) a = a - 2 ^ (n - 1) := by
    unfold PositiveResidue
    have h1 : a - 1 = (a - 2 ^ (n - 1) - 1) + 2 ^ (n - 1) := by omega
    rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    omega
  have hhit_iff : ∀ b, 0 < b → b ≤ 2 ^ (n - 1) →
      (value (2 ^ n) a b = 2 ^ n ↔ value (2 ^ (n - 1)) (a - 2 ^ (n - 1)) b = 2 ^ (n - 1)) := by
    intro b hb hb_le
    have hbN : b ≤ 2 ^ n := by omega
    have hproj := value_proj_le (m := n - 1) (n := n) (by omega) ha_pos ha_hi.le hb hbN
    rw [hres_a, positiveResidue_identity hb hb_le] at hproj
    obtain ⟨hv_pos, hv_le, hv_gt⟩ := value_range ha_pos ha_hi.le hb hbN
    have hv_gt_a : a < value (2 ^ n) a b := hv_gt ha_hi
    constructor
    · intro heq
      rw [heq] at hproj
      rw [← hproj]
      unfold PositiveResidue
      have h1 : 2 ^ n - 1 = (2 ^ (n - 1) - 1) + 2 ^ (n - 1) := by omega
      rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      omega
    · intro heq
      rw [heq] at hproj
      -- Since `a < value (2^n) a b ≤ 2^n` and `2^(n-1) < a`, `value (2^n) a b - 2^(n-1) ∈ [1, 2^(n-1)]`.
      have hres_v : PositiveResidue (2 ^ (n - 1)) (value (2 ^ n) a b) =
          value (2 ^ n) a b - 2 ^ (n - 1) := by
        unfold PositiveResidue
        have h1 : value (2 ^ n) a b - 1 = (value (2 ^ n) a b - 2 ^ (n - 1) - 1) + 2 ^ (n - 1) := by omega
        rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        omega
      rw [hres_v] at hproj
      omega
  constructor
  · intro hp
    have hp_le : p ≤ 2 ^ (n - 1) := by
      have hp_lt := firstHit_lt_top_of_lt ha_pos ha_hi hp
      obtain ⟨t, _, rfl⟩ := firstHit_eq_two_pow ha_pos ha_hi.le hp
      have ht : t ≤ n - 1 := by
        have := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp hp_lt
        omega
      exact pow_le_pow_right₀ (by decide) ht
    refine ⟨hp.1, hp_le, (hhit_iff p hp.1 hp_le).mp hp.2.2.1, ?_⟩
    intro j hj hjp
    obtain ⟨_, hle', _⟩ := value_range (N := 2 ^ (n - 1)) ha'_pos ha'_lt.le hj (by omega)
    exact lt_of_le_of_ne hle' fun heq =>
      (hp.2.2.2 j hj hjp).ne ((hhit_iff j hj (by omega)).mpr heq)
  · intro hp'
    have hp'_le : p ≤ 2 ^ (n - 1) :=
      Nat.le_of_dvd (Nat.two_pow_pos _)
        ((topColumn_iff_periods_dvd _).mp (dyadic_top (n - 1)) _ p ha'_pos ha'_lt.le hp')
    refine ⟨hp'.1, by omega, (hhit_iff p hp'.1 hp'_le).mpr hp'.2.2.1, ?_⟩
    intro j hj hjp
    obtain ⟨_, hle, _⟩ := value_range (N := 2 ^ n) ha_pos ha_hi.le hj (by omega)
    exact lt_of_le_of_ne hle fun heq =>
      (hp'.2.2.2 j hj hjp).ne ((hhit_iff j hj (by omega)).mp heq)

/-- **All-`n` Third-Band Period Classification Above `2^(n-3)`**:
    for every `n ≥ 5` with half-period eighth-row `FirstHit (2^n) (2^(n-3)) (2^(n-1))`,
    every `a ∈ [2^(n-3), 2^n]` that is live at `2^(n-3)` (`value (2^n) a (2^(n-3)) < 2^n`)
    must lie in `{1, 2, 3, 4, 5, 6, 8} * 2^(n-3)`. -/
theorem live_at_sub_three_ge_eighth {n a : ℕ} (hn : 5 ≤ n)
    (hp : FirstHit (2 ^ n) (2 ^ (n - 3)) (2 ^ (n - 1)))
    (ha_lo : 2 ^ (n - 3) ≤ a) (ha_hi : a ≤ 2 ^ n)
    (hlive : value (2 ^ n) a (2 ^ (n - 3)) < 2 ^ n) :
    a = 2 ^ (n - 3) ∨ a = 2 * 2 ^ (n - 3) ∨ a = 3 * 2 ^ (n - 3) ∨
    a = 4 * 2 ^ (n - 3) ∨ a = 5 * 2 ^ (n - 3) ∨ a = 6 * 2 ^ (n - 3) ∨
    a = 8 * 2 ^ (n - 3) := by
  set q := 2 ^ (n - 3)
  have hq_pos : 0 < q := Nat.two_pow_pos _
  have h2q : 2 ^ (n - 2) = 2 * q := by
    conv_lhs => rw [show n - 2 = (n - 3) + 1 by omega, pow_succ, Nat.mul_comm]
  have h4q : 2 ^ (n - 1) = 4 * q := by
    have : 2 ^ (n - 1) = 2 * 2 ^ (n - 2) := by
      conv_lhs => rw [show n - 1 = (n - 2) + 1 by omega, pow_succ, Nat.mul_comm]
    omega
  have h8q : 2 ^ n = 8 * q := by
    have : 2 ^ n = 2 * 2 ^ (n - 1) := by
      conv_lhs => rw [show n = (n - 1) + 1 by omega, pow_succ, Nat.mul_comm]
    omega
  -- Exact formula for row `q` from `pigeonhole_half_period`.
  have hq_lt : q < 2 ^ n := by omega
  obtain ⟨v, _, hv_eq, hq_form⟩ := pigeonhole_half_period (by omega : 2 ≤ n) hq_pos hq_lt hp
  have hv : v = n - 3 := Nat.pow_right_injective (by decide : 2 ≤ 2) hv_eq.symm
  subst hv
  -- Helper: `q *_n (m*q + r) = (2*m + 1)*q + r` for `m ≤ 1` and `1 ≤ r ≤ q`.
  have hq_eval : ∀ m r, m ≤ 1 → 0 < r → r ≤ q →
      value (2 ^ n) q (m * q + r) = (2 * m + 1) * q + r := by
    intro m r hm hr hrq
    have hm01 : m = 0 ∨ m = 1 := by omega
    rcases hm01 with rfl | rfl
    · have h1 := hq_form r (by omega) (by rw [h4q]; omega)
      have hdiv : (r - 1) / q = 0 := Nat.div_eq_of_lt (by omega)
      have hmod : (r - 1) % q = r - 1 := Nat.mod_eq_of_lt (by omega)
      simp only [zero_mul, zero_add] at *
      rw [hdiv, hmod] at h1
      omega
    · have h1 := hq_form (q + r) (by omega) (by rw [h4q]; omega)
      have hdiv : (q + r - 1) / q = 1 := by
        have : q + r - 1 = (r - 1) + q * 1 := by omega
        rw [this, Nat.add_mul_div_left _ _ hq_pos, Nat.div_eq_of_lt (by omega)]
      have hmod : (q + r - 1) % q = r - 1 := by
        have : q + r - 1 = (r - 1) + q * 1 := by omega
        rw [this, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
      simp only [one_mul] at *
      rw [hdiv, hmod] at h1
      have h2 : 2 ^ (n - 3 + 1) = 2 * q := by rw [pow_succ, Nat.mul_comm]
      rw [h2] at h1
      omega
  -- Helper: no odd-block interior `(2*m + 1)*q + r` (`m ≤ 1`, `1 ≤ r < q`) is live at `q`.
  have hodd_dead : ∀ m r, m ≤ 1 → 0 < r → r < q →
      value (2 ^ n) ((2 * m + 1) * q + r) q = 2 ^ n := by
    intro m r hm hr hrq
    have hm01 : m = 0 ∨ m = 1 := by omega
    have hmq_le : m * q + r < 2 ^ n := by rcases hm01 with rfl | rfl <;> omega
    set x := (2 * m + 1) * q + r
    have hx_pos : 0 < x := by omega
    have hx_lt : x < 2 ^ n := by rcases hm01 with rfl | rfl <;> omega
    have hstep1 : value (2 ^ n) q (m * q + r) = x := hq_eval m r hm hr hrq.le
    have hstep2 : value (2 ^ n) q 1 = q + 1 := by
      simpa using hq_eval 0 1 (by omega) (by omega) (by omega)
    have hstep3 : value (2 ^ n) q (m * q + r + 1) = x + 1 := by
      have := hq_eval m (r + 1) hm (by omega) (by omega)
      have heq : m * q + (r + 1) = m * q + r + 1 := by omega
      rw [heq] at this
      omega
    have hld := dyadic_left_distrib n hq_pos hq_lt.le (by omega : 0 < m * q + r) hmq_le.le
      (by omega : 0 < 1) (by omega)
    rw [hstep1, hstep2, (value_source (2 ^ n)).first (by omega) hmq_le, hstep3] at hld
    -- So `value (2^n) x (q + 1) = x + 1 = value (2^n) x 1`.
    have heq_q1 : value (2 ^ n) x (q + 1) = value (2 ^ n) x 1 := by
      rw [← hld, (value_source (2 ^ n)).first hx_pos hx_lt]
    obtain ⟨px, hpx⟩ := firstHit_any_row (N := 2 ^ n) hx_pos hx_lt.le
    obtain ⟨tx, _, rfl⟩ := firstHit_eq_two_pow hx_pos hx_lt.le hpx
    have htx_le : tx ≤ n - 3 := by
      by_contra! hgt
      have hq1_le : q + 1 ≤ 2 ^ tx := by
        have : q < 2 ^ tx := Nat.pow_lt_pow_right (by decide) hgt
        omega
      have hlt := value_strictMono_of_firstHit hx_pos hx_lt hpx (by omega : 0 < 1) (by omega : 1 < q + 1) hq1_le
      omega
    exact (hit_iff_dvd hx_pos hx_lt.le hpx hq_pos (by omega)).mpr (pow_dvd_pow 2 htx_le)
  -- Now split on the position of `a`.
  by_cases ha8 : a = 8 * q
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ha8)))))
  have ha_lt : a < 2 ^ n := by omega
  by_cases ha_hi4 : 4 * q < a
  · -- Upper half `4*q < a < 8*q`: period equals period in `A_{n-1}` by `firstHit_upper_half`.
    obtain ⟨pa, hpa⟩ := firstHit_any_row (N := 2 ^ n) (by omega : 0 < a) ha_lt.le
    have hpa' := (firstHit_upper_half (by omega : 1 ≤ n) (by rw [h4q]; exact ha_hi4) ha_lt).mp hpa
    set a' := a - 4 * q
    have ha'_eq : a - 2 ^ (n - 1) = a' := by rw [h4q]
    rw [ha'_eq] at hpa'
    have ha'_pos : 0 < a' := by omega
    have ha'_lt : a' < 2 ^ (n - 1) := by omega
    have hlive' : value (2 ^ (n - 1)) a' (2 ^ (n - 1 - 2)) < 2 ^ (n - 1) := by
      have hsub : n - 1 - 2 = n - 3 := by omega
      rw [hsub]
      obtain ⟨_, hle', _⟩ := value_range (N := 2 ^ (n - 1)) ha'_pos ha'_lt.le hq_pos (by omega)
      refine lt_of_le_of_ne hle' ?_
      intro htop'
      have hdvd := (hit_iff_dvd ha'_pos ha'_lt.le hpa' hq_pos (by omega)).mp htop'
      have htop := (hit_iff_dvd (by omega : 0 < a) ha_lt.le hpa hq_pos (by omega)).mpr hdvd
      omega
    rcases live_at_sub_two_subset (n := n - 1) (by omega) ha'_pos ha'_lt.le hlive' with e | e | e | e
    · -- `a' = 2^(n-4)` is impossible since `n - 1` cannot also have a half-period eighth-row!
      exfalso
      have hsub3 : n - 1 - 3 = n - 4 := by omega
      rw [hsub3] at e
      rcases eighth_period_dichotomy (n := n - 1) (by omega) with hq_prev | hh_prev
      · have hsub2 : n - 1 - 2 = n - 3 := by omega
        rw [hsub3, hsub2] at hq_prev
        have htop' := (hit_iff_dvd (Nat.two_pow_pos _) (pow_le_pow_right₀ (by decide) (by omega))
          hq_prev hq_pos (by omega)).mpr dvd_rfl
        rw [e, hsub2] at hlive'
        exact hlive'.ne htop'
      · have hno := no_consecutive_half_period_eighth (n := n - 1) (by omega) hh_prev
        have h1 : n - 1 + 1 = n := by omega
        have h2 : n - 1 - 2 = n - 3 := by omega
        have h3 : n - 1 - 1 = n - 2 := by omega
        rw [h1, h2, h3] at hno
        have heq := firstHit_unique_local hq_pos hq_lt.le hp hno
        rw [h4q, h2q] at heq
        omega
    · have hsub2 : n - 1 - 2 = n - 3 := by omega
      rw [hsub2] at e
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega)))))
    · have hsub1 : n - 1 - 1 = n - 2 := by omega
      rw [hsub1, h2q] at e
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega))))))
    · omega
  by_cases ha4 : a = 4 * q
  · exact Or.inr (Or.inr (Or.inr (Or.inl ha4)))
  by_cases ha3 : a = 3 * q
  · exact Or.inr (Or.inr (Or.inl ha3))
  by_cases ha2 : a = 2 * q
  · exact Or.inr (Or.inl ha2)
  by_cases ha1 : a = q
  · exact Or.inl ha1
  -- Remaining cases: `q < a < 2*q`, `3*q < a < 4*q`, or `2*q < a < 3*q`.
  exfalso
  by_cases h12 : a < 2 * q
  · have h := hodd_dead 0 (a - q) (by omega) (by omega) (by omega)
    have heq : (2 * 0 + 1) * q + (a - q) = a := by omega
    rw [heq] at h; omega
  by_cases h34 : 3 * q < a
  · have h := hodd_dead 1 (a - 3 * q) (by omega) (by omega) (by omega)
    have heq : (2 * 1 + 1) * q + (a - 3 * q) = a := by omega
    rw [heq] at h; omega
  -- Final case: `2*q < a < 3*q`. Write `a = 2*q + r` with `1 ≤ r < q`.
  set r := a - 2 * q
  have hr_pos : 0 < r := by omega
  have hr_lt : r < q := by omega
  have ha_eq : a = 2 * q + r := by omega
  -- Quarter-row in `A_n`: `(2*q) *_n b = 2*q + b` for `1 ≤ b ≤ 2*q`.
  have h2q_lin : ∀ b, 0 < b → b ≤ 2 * q → value (2 ^ n) (2 * q) b = 2 * q + b := by
    intro b hb hble
    have := value_quarter_row (n := n) (by omega) hb (by rw [h2q]; exact hble)
    rwa [h2q] at this
  -- First, `p_n(a) = 2*q`: LD with `2*q` gives `a *_n (2*q + 1) = a + 1 = a *_n 1`, so `p_n(a) ≤ 2*q`.
  have hld1 := dyadic_left_distrib n (by omega : 0 < 2 * q) (by omega) hr_pos (by omega)
    (by omega : 0 < 1) (by omega)
  rw [h2q_lin r hr_pos (by omega), h2q_lin 1 (by omega) (by omega),
    (value_source (2 ^ n)).first hr_pos (by omega), h2q_lin (r + 1) (by omega) (by omega)] at hld1
  have heq_2q1 : value (2 ^ n) a (2 * q + 1) = value (2 ^ n) a 1 := by
    rw [ha_eq, ← hld1, (value_source (2 ^ n)).first (by omega) (by omega)]; omega
  obtain ⟨pa, hpa⟩ := firstHit_any_row (N := 2 ^ n) (by omega : 0 < a) ha_lt.le
  obtain ⟨ta, _, rfl⟩ := firstHit_eq_two_pow (by omega : 0 < a) ha_lt.le hpa
  have hta_le : ta ≤ n - 2 := by
    by_contra! hgt
    have h2q1_le : 2 * q + 1 ≤ 2 ^ ta := by
      have : 2 * q < 2 ^ ta := by rw [← h2q]; exact Nat.pow_lt_pow_right (by decide) hgt
      omega
    have hlt := value_strictMono_of_firstHit (by omega : 0 < a) ha_lt hpa
      (by omega : 0 < 1) (by omega : 1 < 2 * q + 1) h2q1_le
    omega
  have hta_gt : n - 3 < ta := by
    by_contra! hle
    have htop := (hit_iff_dvd (by omega : 0 < a) ha_lt.le hpa hq_pos (by omega)).mpr (pow_dvd_pow 2 hle)
    omega
  have hta_eq : ta = n - 2 := by omega
  subst hta_eq
  rw [h2q] at hpa
  -- Second, in `A_{n-1}`, `a ∈ (2*q, 3*q)` is dead at `q = 2^((n-1)-2)` by `live_at_sub_two_subset`,
  -- so `value (2^n) a q = 4*q`.
  have ha_dead_prev : value (2 ^ (n - 1)) a q = 2 ^ (n - 1) := by
    obtain ⟨_, hle', _⟩ := value_range (N := 2 ^ (n - 1)) (by omega : 0 < a) (by omega) hq_pos (by omega)
    by_contra hne
    have hlt' : value (2 ^ (n - 1)) a (2 ^ (n - 1 - 2)) < 2 ^ (n - 1) := by
      rw [show n - 1 - 2 = n - 3 by omega]
      exact lt_of_le_of_ne hle' hne
    rcases live_at_sub_two_subset (n := n - 1) (by omega) (by omega : 0 < a) (by omega) hlt' with e | e | e | e
    · rw [show n - 1 - 3 = n - 4 by omega] at e
      have : 2 ^ (n - 4) ≤ q := pow_le_pow_right₀ (by decide) (by omega)
      omega
    · rw [show n - 1 - 2 = n - 3 by omega] at e; omega
    · rw [show n - 1 - 1 = n - 2 by omega, h2q] at e; omega
    · omega
  have ha_q_eq : value (2 ^ n) a q = 4 * q := by
    have hproj := value_proj_le (m := n - 1) (n := n) (by omega) (by omega : 0 < a) ha_lt.le hq_pos (by omega)
    rw [positiveResidue_identity (by omega : 0 < a) (by omega),
      positiveResidue_identity hq_pos (by omega), ha_dead_prev, h4q] at hproj
    obtain ⟨hv_pos, hv_le, _⟩ := value_range (by omega : 0 < a) ha_lt.le hq_pos (by omega)
    unfold PositiveResidue at hproj
    have hdiv := Nat.div_add_mod (value (2 ^ n) a q - 1) (4 * q)
    have hlt_div : (value (2 ^ n) a q - 1) / (4 * q) < 2 := by
      rw [Nat.div_lt_iff_lt_mul (by omega)]; omega
    match hq0 : (value (2 ^ n) a q - 1) / (4 * q) with
    | 0 => rw [hq0] at hdiv; omega
    | 1 => rw [hq0] at hdiv; omega
    | _ + 2 => omega
  -- By periodicity `p_n(a) = 2*q`, `value (2^n) a (3*q) = 4*q`.
  have ha_3q_eq : value (2 ^ n) a (3 * q) = 4 * q := by
    have hper := value_add_period (by omega : 0 < a) ha_lt hpa hq_pos (by omega)
    rw [show q + 2 * q = 3 * q by omega] at hper
    rw [hper, ha_q_eq]
  -- Let `u := value (2^n) r q`. By LD with `2*q`, `(2*q) *_n u = a *_n (3*q) = 4*q`.
  set u := value (2 ^ n) r q
  obtain ⟨hu_pos, hu_le, _⟩ := value_range (N := 2 ^ n) hr_pos (by omega) hq_pos (by omega)
  have h2q_u : value (2 ^ n) (2 * q) u = 4 * q := by
    have hld2 := dyadic_left_distrib n (by omega : 0 < 2 * q) (by omega) hr_pos (by omega) hq_pos (by omega)
    rw [h2q_lin r hr_pos (by omega), h2q_lin q hq_pos (by omega), ← ha_eq,
      show 2 * q + q = 3 * q by omega, ha_3q_eq] at hld2
    exact hld2
  -- On the other hand, by LD with `q`, `q *_n u = (q + r) *_n (2*q) = 8*q`.
  have hq_u : value (2 ^ n) q u = 2 ^ n := by
    have hld3 := dyadic_left_distrib n hq_pos hq_lt.le hr_pos (by omega) hq_pos (by omega)
    have hqr : value (2 ^ n) q r = q + r := by simpa using hq_eval 0 r (by omega) hr_pos hr_lt.le
    have hqq : value (2 ^ n) q q = 2 * q := by
      have := hq_eval 0 q (by omega) hq_pos le_rfl
      simp only [zero_mul, zero_add] at this
      omega
    rw [hqr, hqq] at hld3
    -- `q + r` has period dividing `q`, so `(q + r) *_n (2*q) = 2^n`.
    have hqr_dead : value (2 ^ n) (q + r) q = 2 ^ n := by
      simpa using hodd_dead 0 r (by omega) hr_pos hr_lt
    obtain ⟨pqr, hpqr⟩ := firstHit_any_row (N := 2 ^ n) (by omega : 0 < q + r) (by omega)
    have hdvd_qr : pqr ∣ q := (hit_iff_dvd (by omega) (by omega) hpqr hq_pos (by omega)).mp hqr_dead
    have hqr_2q : value (2 ^ n) (q + r) (2 * q) = 2 ^ n :=
      (hit_iff_dvd (by omega) (by omega) hpqr (by omega) (by omega)).mpr (dvd_trans hdvd_qr (dvd_mul_left q 2))
    rw [hqr_2q] at hld3
    exact hld3
  -- Since `FirstHit (2^n) q (4*q)`, `hq_u` forces `4*q ∣ u`.
  have h4q_dvd_u : 4 * q ∣ u := by
    rw [← h4q]
    exact (hit_iff_dvd hq_pos hq_lt.le hp hu_pos hu_le).mp hq_u
  -- But `FirstHit (2^n) (2*q) (4*q)` says `(2*q) *_n u = 8*q` whenever `4*q ∣ u`, contradicting `h2q_u = 4*q`!
  have hfq := firstHit_quarter_row (n := n) (by omega)
  rw [h2q, h4q] at hfq
  have h2q_u_top : value (2 ^ n) (2 * q) u = 2 ^ n :=
    (hit_iff_dvd (by omega) (by omega) hfq hu_pos hu_le).mpr h4q_dvd_u
  omega

/-- All 8 iterated left-applications of `2^(n-3)` in `A_{n+1}` equal `k * 2^(n-3)` for `1 ≤ k ≤ 8`,
    assuming `FirstHit (2^n) (2^(n-3)) (2^(n-1))` and `value (2^(n+1)) (2^(n-3)) (2^(n-3)) = 2^(n-2)`. -/
theorem iterApp_sub_three_all {n : ℕ} (hn : 5 ≤ n)
    (hp : FirstHit (2 ^ n) (2 ^ (n - 3)) (2 ^ (n - 1)))
    (hself_next : value (2 ^ (n + 1)) (2 ^ (n - 3)) (2 ^ (n - 3)) = 2 ^ (n - 2)) :
    ∀ k, 1 ≤ k → k ≤ 8 →
      iterApp (value (2 ^ (n + 1))) (2 ^ (n - 3)) k = k * 2 ^ (n - 3) := by
  set a := 2 ^ (n - 3)
  have ha_pos : 0 < a := Nat.two_pow_pos _
  have h2a : 2 ^ (n - 2) = 2 * a := by
    conv_lhs => rw [show n - 2 = (n - 3) + 1 by omega, pow_succ, Nat.mul_comm]
  have h4a : 2 ^ (n - 1) = 4 * a := by
    have : 2 ^ (n - 1) = 2 * 2 ^ (n - 2) := by
      conv_lhs => rw [show n - 1 = (n - 2) + 1 by omega, pow_succ, Nat.mul_comm]
    omega
  have h8a : 2 ^ n = 8 * a := by
    have : 2 ^ n = 2 * 2 ^ (n - 1) := by
      conv_lhs => rw [show n = (n - 1) + 1 by omega, pow_succ, Nat.mul_comm]
    omega
  have h16a : 2 ^ (n + 1) = 16 * a := by
    rw [pow_succ, Nat.mul_comm, h8a]; ring
  obtain ⟨h2a_a, _, h3a_a⟩ := eighth_next_step_and_three_eighths hn hp
  have h4a_lin : ∀ b, 0 < b → b ≤ 4 * a → value (2 ^ (n + 1)) (4 * a) b = 4 * a + b := by
    intro b hb hble
    have hq := value_quarter_row (n := n + 1) (by omega) hb (by rw [show n + 1 - 2 = n - 1 by omega, h4a]; exact hble)
    rwa [show n + 1 - 2 = n - 1 by omega, h4a] at hq
  have hshift4 : ∀ c, 0 < c → c < 4 * a →
      value (2 ^ (n + 1)) (4 * a + c) a = value (2 ^ (n + 1)) (4 * a) (value (2 ^ (n + 1)) c a) := by
    intro c hc hc_lt
    set y := 4 * a + c
    have hy_pos : 0 < y := by omega
    have hy_lt : y < 2 ^ (n + 1) := by omega
    obtain ⟨py, hpy⟩ := firstHit_any_row (N := 2 ^ (n + 1)) hy_pos hy_lt.le
    have hy_dead : value (2 ^ (n + 1)) y (4 * a) = 2 ^ (n + 1) := by
      have hle := (value_range (N := 2 ^ (n + 1)) hy_pos hy_lt.le (by omega : 0 < 4 * a) (by omega)).2.1
      by_contra hne
      have hlt : value (2 ^ (n + 1)) y (2 ^ (n + 1 - 2)) < 2 ^ (n + 1) := by
        rw [show n + 1 - 2 = n - 1 by omega, h4a]; omega
      rcases live_at_sub_two_subset (n := n + 1) (by omega) hy_pos hy_lt.le hlt with e | e | e | e
      · rw [show n + 1 - 3 = n - 2 by omega, h2a] at e; omega
      · rw [show n + 1 - 2 = n - 1 by omega, h4a] at e; omega
      · rw [show n + 1 - 1 = n by omega, h8a] at e; omega
      · omega
    obtain ⟨k, hk⟩ := (hit_iff_dvd hy_pos hy_lt.le hpy (by omega : 0 < 4 * a) (by omega)).mp hy_dead
    have hk' : k * py = 4 * a := by rw [hk]; ring
    have hper := value_add_mul_period (k := k) hy_pos hy_lt hpy ha_pos (by omega)
    rw [hk'] at hper
    calc value (2 ^ (n + 1)) y a
        = value (2 ^ (n + 1)) y (a + 4 * a) := hper.symm
      _ = value (2 ^ (n + 1)) (value (2 ^ (n + 1)) (4 * a) c) (value (2 ^ (n + 1)) (4 * a) a) := by
          rw [h4a_lin c hc hc_lt.le, h4a_lin a ha_pos (by omega), show a + 4 * a = 4 * a + a by omega]
      _ = value (2 ^ (n + 1)) (4 * a) (value (2 ^ (n + 1)) c a) :=
          (dyadic_left_distrib (n + 1) (by omega) (by omega) hc (by omega) ha_pos (by omega)).symm
  have hi1 : iterApp (value (2 ^ (n + 1))) a 1 = 1 * a := by simp [iterApp]
  have hi2 : iterApp (value (2 ^ (n + 1))) a 2 = 2 * a := by
    change value (2 ^ (n + 1)) a a = 2 * a; rw [hself_next, h2a]
  have hi3 : iterApp (value (2 ^ (n + 1))) a 3 = 3 * a := by
    change value (2 ^ (n + 1)) (iterApp (value (2 ^ (n + 1))) a 2) a = 3 * a
    rw [hi2, ← h2a]; exact h2a_a
  have hi4 : iterApp (value (2 ^ (n + 1))) a 4 = 4 * a := by
    change value (2 ^ (n + 1)) (iterApp (value (2 ^ (n + 1))) a 3) a = 4 * a
    rw [hi3, h3a_a, h4a]
  have hi5 : iterApp (value (2 ^ (n + 1))) a 5 = 5 * a := by
    change value (2 ^ (n + 1)) (iterApp (value (2 ^ (n + 1))) a 4) a = 5 * a
    rw [hi4, h4a_lin a ha_pos (by omega)]; omega
  have hi6 : iterApp (value (2 ^ (n + 1))) a 6 = 6 * a := by
    change value (2 ^ (n + 1)) (iterApp (value (2 ^ (n + 1))) a 5) a = 6 * a
    rw [hi5, show 5 * a = 4 * a + a by omega, hshift4 a ha_pos (by omega),
      hself_next, h2a, h4a_lin (2 * a) (by omega) (by omega)]
    omega
  have hi7 : iterApp (value (2 ^ (n + 1))) a 7 = 7 * a := by
    change value (2 ^ (n + 1)) (iterApp (value (2 ^ (n + 1))) a 6) a = 7 * a
    rw [hi6, show 6 * a = 4 * a + 2 * a by omega, hshift4 (2 * a) (by omega) (by omega),
      ← h2a, h2a_a, h4a_lin (3 * a) (by omega) (by omega)]
    omega
  have hi8 : iterApp (value (2 ^ (n + 1))) a 8 = 8 * a := by
    change value (2 ^ (n + 1)) (iterApp (value (2 ^ (n + 1))) a 7) a = 8 * a
    rw [hi7, show 7 * a = 4 * a + 3 * a by omega, hshift4 (3 * a) (by omega) (by omega),
      h3a_a, h4a, h4a_lin (4 * a) (by omega) le_rfl]
    omega
  intro k hk1 hk8
  interval_cases k
  · exact hi1
  · exact hi2
  · exact hi3
  · exact hi4
  · exact hi5
  · exact hi6
  · exact hi7
  · exact hi8

end ThirdBandPeriodClassification

/-! ## Section 3. All-`n` Third-Band `[γ(n-3), o)` Atlas Invariance -/

section ThirdBandInvariance

variable {o : Ordinal.{u}} {ho : IsSuccPrelimit o}
variable {o' : Ordinal.{v}} {ho' : IsSuccPrelimit o'}

/-- The third-band slice of the stage-`n` atlas: signatures of points `x ≥ γ(n-3)`. -/
def ThirdBandAtlas (z : Self ho) (n : ℕ) : Set (Signature n) :=
  { s : Signature n | ∃ x : Set.Iio o, gamma (universeAlgebra ho) z (n - 3) ≤ x ∧ sig z n x = s }

/-- Map a stage-`n` letter `a` (`a.val + 1 ∈ [1, 2^n]`) to its stage-3 index `i` if
    `a.val + 1 = (i.val + 1) * 2^(n-3)`, else `none`. -/
def idx3 (n : ℕ) (a : Letters n) : Option (Letters 3) :=
  if h : (a.val + 1) % 2 ^ (n - 3) = 0 ∧ (a.val + 1) / 2 ^ (n - 3) ≤ 8 ∧ 0 < (a.val + 1) / 2 ^ (n - 3) then
    some ⟨(a.val + 1) / 2 ^ (n - 3) - 1, by omega⟩
  else
    none

/-- Lift a stage-3 signature to a stage-`n` signature by placing it on the multiples of `2^(n-3)`
    and setting all other letters to dead (`false`). -/
def liftSig3 (n : ℕ) (s : Signature 3) : Signature n :=
  (fun a => match idx3 n a with
    | none => false
    | some i => s.1 i,
   fun a b => match idx3 n a, idx3 n b with
    | some i, some j => s.2 i j
    | _, _ => false)

/-- Purely syntactic predicate on stage-3 signatures characterizing `x ≥ crit g = gamma g 0`. -/
def isGeCrit3 (s : Signature 3) : Prop :=
  ¬ (s.1 ⟨0, by decide⟩ = true ∧ s.2 ⟨7, by decide⟩ ⟨0, by decide⟩ = false)

theorem isGeCrit3_iff (g : Self ho) (x : Set.Iio o) :
    isGeCrit3 (sig g 3 x) ↔ gamma (universeAlgebra ho) g 0 ≤ x := by
  unfold isGeCrit3 DotRecoverFullOrbitAtlas.sig output
  have hcrit0 : gamma (universeAlgebra ho) g 0 = (universeAlgebra ho).crit g := rfl
  have hlt03 : gamma (universeAlgebra ho) g 0 < gamma (universeAlgebra ho) g 3 :=
    strict (universeAlgebra ho) g (by omega)
  constructor
  · intro h
    by_contra! hx
    apply h
    have hgx : (universeAlgebra ho).act (num (universeAlgebra ho) g 1) x = x :=
      (universeAlgebra ho).crit_fix g x hx
    have h8x : (universeAlgebra ho).act (num (universeAlgebra ho) g 8) x = x :=
      (universeAlgebra ho).crit_fix (num (universeAlgebra ho) g 8) x (hx.trans hlt03)
    have hx3 : x < gamma (universeAlgebra ho) g 3 := hx.trans hlt03
    simp [hgx, h8x, hx3]
  · intro hx ⟨h1, h2⟩
    have hgx_lt : (universeAlgebra ho).act (num (universeAlgebra ho) g 1) x <
        gamma (universeAlgebra ho) g 3 := by
      simpa using h1
    have hx_le_gx : x ≤ (universeAlgebra ho).act g x :=
      ((universeAlgebra ho).act_strictMono g).le_apply
    have hx_lt_gx : x < (universeAlgebra ho).act g x := by
      refine lt_of_le_of_ne hx_le_gx ?_
      intro heq
      have hfix := (DotRecoverFullOrbitAtlas.fixed_iff g x).mp heq.symm
      exact hx.not_gt hfix
    have hx3 : x < gamma (universeAlgebra ho) g 3 := hx_lt_gx.trans hgx_lt
    have h8x : (universeAlgebra ho).act (num (universeAlgebra ho) g 8) x = x :=
      (universeAlgebra ho).crit_fix (num (universeAlgebra ho) g 8) x hx3
    have htrue : decide ((universeAlgebra ho).act (num (universeAlgebra ho) g 8) x <
        (universeAlgebra ho).act (num (universeAlgebra ho) g 1) x ∧
        (universeAlgebra ho).act (num (universeAlgebra ho) g 8) x < gamma (universeAlgebra ho) g 3 ∧
        (universeAlgebra ho).act (num (universeAlgebra ho) g 1) x < gamma (universeAlgebra ho) g 3) = true := by
      rw [h8x]
      exact decide_eq_true ⟨hx_lt_gx, hx3, hgx_lt⟩
    simp [htrue] at h2

/-- Under the third-band finite-table hypotheses, every point `x ≥ γ(n-3)` has its stage-`n`
    signature given exactly by `liftSig3 n (sig g 3 x)` where `g = num z (2^(n-3))`. -/
theorem sig_eq_liftSig3 (z : Self ho) {n : ℕ} (hn : 5 ≤ n)
    (hp : FirstHit (2 ^ n) (2 ^ (n - 3)) (2 ^ (n - 1)))
    (hself_next : value (2 ^ (n + 1)) (2 ^ (n - 3)) (2 ^ (n - 3)) = 2 ^ (n - 2))
    (hlow : ∀ a, 0 < a → a < 2 ^ (n - 3) → value (2 ^ n) a (2 ^ (n - 3)) = 2 ^ n)
    {x : Set.Iio o} (hx : gamma (universeAlgebra ho) z (n - 3) ≤ x) :
    sig z n x = liftSig3 n (sig (num (universeAlgebra ho) z (2 ^ (n - 3))) 3 x) := by
  set q := 2 ^ (n - 3)
  set g := num (universeAlgebra ho) z q
  have hq_pos : 0 < q := Nat.two_pow_pos _
  have h8q : 2 ^ n = 8 * q := by
    have h1 : 2 ^ (n - 2) = 2 * q := by
      conv_lhs => rw [show n - 2 = (n - 3) + 1 by omega, pow_succ, Nat.mul_comm]
    have h2 : 2 ^ (n - 1) = 4 * q := by
      have : 2 ^ (n - 1) = 2 * 2 ^ (n - 2) := by
        conv_lhs => rw [show n - 1 = (n - 2) + 1 by omega, pow_succ, Nat.mul_comm]
      omega
    have h3 : 2 ^ n = 2 * 2 ^ (n - 1) := by
      conv_lhs => rw [show n = (n - 1) + 1 by omega, pow_succ, Nat.mul_comm]
    omega
  have hq_le_next : q ≤ 2 ^ (n + 1) := pow_le_pow_right₀ (by decide) (by omega)
  have hall := iterApp_sub_three_all hn hp hself_next
  -- For every `1 ≤ k ≤ 8`, `num g k` agrees with `num z (k * q)` up to `γ z n`.
  have hag : ∀ k, 1 ≤ k → k ≤ 8 →
      Agree (universeAlgebra ho) (gamma (universeAlgebra ho) z n)
        (num (universeAlgebra ho) g k) (num (universeAlgebra ho) z (k * q)) := by
    intro k hk1 hk8
    have h := num_sub_agree z hq_pos hq_le_next k (by omega)
    rwa [hall k hk1 hk8] at h
  -- `gamma g 3 = gamma z n`.
  have hg3 : gamma (universeAlgebra ho) g 3 = gamma (universeAlgebra ho) z n := by
    have h8 := hag 8 (by omega) le_rfl
    have h8q' : 8 * q = 2 ^ n := h8q.symm
    rw [h8q'] at h8
    exact h8.crit (.inr le_rfl)
  -- Helper: when `idx3 n a = some i`, `a.val + 1 = (i.val + 1) * q`, so `output z n a x` matches `output g 3 i x` below `γ n`.
  have hsome : ∀ (a : Letters n) (i : Letters 3), idx3 n a = some i →
      (output z n a x < gamma (universeAlgebra ho) z n ↔
        output g 3 i x < gamma (universeAlgebra ho) g 3) ∧
      (output z n a x < gamma (universeAlgebra ho) z n → output z n a x = output g 3 i x) := by
    intro a i hidx
    unfold idx3 at hidx
    split_ifs at hidx with hcond
    · injection hidx with hi
      have ha_eq : a.val + 1 = (i.val + 1) * q := by
        have hival : i.val = (a.val + 1) / q - 1 := by rw [← hi]
        have hdiv : (a.val + 1) / q * q = a.val + 1 := Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero hcond.1)
        rw [hival, Nat.sub_add_cancel hcond.2.2, hdiv]
      have hag_i := hag (i.val + 1) (by omega) (by omega)
      rw [← ha_eq] at hag_i
      constructor
      · constructor
        · intro hlt
          have heq := hag_i.act x (.inr hlt.le)
          change output g 3 i x = output z n a x at heq
          rw [heq, hg3]; exact hlt
        · intro hlt
          rw [hg3] at hlt
          have heq := hag_i.act x (.inl hlt.le)
          change output g 3 i x = output z n a x at heq
          rw [← heq]; exact hlt
      · intro hlt
        exact (hag_i.act x (.inr hlt.le)).symm
  -- Helper: when `idx3 n a = none`, `a` is not a multiple of `q`, hence dead on `[γ(n-3), o)`.
  have hnone : ∀ a : Letters n, idx3 n a = none →
      gamma (universeAlgebra ho) z n ≤ output z n a x := by
    intro a hidx
    have ha_pos : 0 < a.val + 1 := Nat.succ_pos _
    have ha_le : a.val + 1 ≤ 2 ^ n := a.isLt
    have hnot_mul : ¬ (q ∣ (a.val + 1)) := by
      intro hdvd
      have hmod : (a.val + 1) % q = 0 := Nat.mod_eq_zero_of_dvd hdvd
      have hdiv_le : (a.val + 1) / q ≤ 8 := by
        have h1 : (a.val + 1) / q ≤ (8 * q) / q := Nat.div_le_div_right (by omega)
        rwa [Nat.mul_div_cancel _ hq_pos] at h1
      have hdiv_pos : 0 < (a.val + 1) / q := by
        rcases hdvd with ⟨k, hk⟩
        have hk_pos : 0 < k := Nat.pos_of_ne_zero (fun h => by rw [h, mul_zero] at hk; omega)
        rw [hk, Nat.mul_div_cancel_left _ hq_pos]
        exact hk_pos
      have hcond : (a.val + 1) % q = 0 ∧ (a.val + 1) / q ≤ 8 ∧ 0 < (a.val + 1) / q :=
        ⟨hmod, hdiv_le, hdiv_pos⟩
      unfold idx3 at hidx
      rw [dif_pos hcond] at hidx
      cases hidx
    have hval_top : value (2 ^ n) (a.val + 1) q = 2 ^ n := by
      by_cases ha_lo : q ≤ a.val + 1
      · obtain ⟨_, hle, _⟩ := value_range ha_pos ha_le hq_pos (by omega)
        by_contra hne
        have hlt : value (2 ^ n) (a.val + 1) q < 2 ^ n := lt_of_le_of_ne hle hne
        rcases live_at_sub_three_ge_eighth hn hp ha_lo ha_le hlt with e | e | e | e | e | e | e
        · exact hnot_mul ⟨1, by omega⟩
        · exact hnot_mul ⟨2, by omega⟩
        · exact hnot_mul ⟨3, by omega⟩
        · exact hnot_mul ⟨4, by omega⟩
        · exact hnot_mul ⟨5, by omega⟩
        · exact hnot_mul ⟨6, by omega⟩
        · exact hnot_mul ⟨8, by omega⟩
      · exact hlow (a.val + 1) ha_pos (by omega)
    have hbase := act_num_gamma_ge_of_value_eq_top z ha_pos ha_le (by omega) hval_top
    exact hbase.trans (((universeAlgebra ho).act_strictMono _).monotone hx)
  -- Assemble `sig z n x = liftSig3 n (sig g 3 x)`.
  apply Prod.ext
  · funext a
    unfold liftSig3 DotRecoverFullOrbitAtlas.sig
    dsimp only
    cases hidx : idx3 n a with
    | none =>
      exact decide_eq_false (not_lt.mpr (hnone a hidx))
    | some i =>
      exact decide_eq_decide.mpr (hsome a i hidx).1
  · funext a b
    unfold liftSig3 DotRecoverFullOrbitAtlas.sig
    dsimp only
    cases hidxa : idx3 n a with
    | none =>
      have hda := not_lt.mpr (hnone a hidxa)
      exact decide_eq_false (fun h => hda h.2.1)
    | some i =>
      cases hidxb : idx3 n b with
      | none =>
        have hdb := not_lt.mpr (hnone b hidxb)
        exact decide_eq_false (fun h => hdb h.2.2)
      | some j =>
        obtain ⟨hi_iff, hi_eq⟩ := hsome a i hidxa
        obtain ⟨hj_iff, hj_eq⟩ := hsome b j hidxb
        apply decide_eq_decide.mpr
        constructor
        · rintro ⟨hlt, ha', hb'⟩
          rw [hi_eq ha', hj_eq hb'] at hlt
          exact ⟨hlt, hi_iff.mp ha', hj_iff.mp hb'⟩
        · rintro ⟨hlt, hi', hj'⟩
          have ha' := hi_iff.mpr hi'
          have hb' := hj_iff.mpr hj'
          rw [← hi_eq ha', ← hj_eq hb'] at hlt
          exact ⟨hlt, ha', hb'⟩

/-- **All-`n` Third-Band Atlas Invariance**: for every `n ≥ 5` satisfying the three finite-table
    conditions (`hp`, `hself_next`, `hlow`), every two limit ordinals `o, o'`, and every two
    strong movers `z : Self ho`, `z' : Self ho'`, `ThirdBandAtlas z n = ThirdBandAtlas z' n`. -/
theorem thirdBandAtlas_eq (z : Self ho) (z' : Self ho') {n : ℕ} (hn : 5 ≤ n)
    (hp : FirstHit (2 ^ n) (2 ^ (n - 3)) (2 ^ (n - 1)))
    (hself_next : value (2 ^ (n + 1)) (2 ^ (n - 3)) (2 ^ (n - 3)) = 2 ^ (n - 2))
    (hlow : ∀ a, 0 < a → a < 2 ^ (n - 3) → value (2 ^ n) a (2 ^ (n - 3)) = 2 ^ n) :
    ThirdBandAtlas z n = ThirdBandAtlas z' n := by
  set g := num (universeAlgebra ho) z (2 ^ (n - 3))
  set g' := num (universeAlgebra ho') z' (2 ^ (n - 3))
  have hat3 : Atlas g 3 = Atlas g' 3 :=
    GeminiRecoverUnrelatedMovers.atlas_eq_of_le_four g g' (by omega)
  have hchar : ∀ {o₁ : Ordinal.{u}} {ho₁ : IsSuccPrelimit o₁} (w : Self ho₁),
      ThirdBandAtlas w n =
        liftSig3 n '' { s ∈ Atlas (num (universeAlgebra ho₁) w (2 ^ (n - 3))) 3 | isGeCrit3 s } := by
    intro o₁ ho₁ w
    ext s
    constructor
    · rintro ⟨x, hx, rfl⟩
      refine ⟨sig (num (universeAlgebra ho₁) w (2 ^ (n - 3))) 3 x,
        ⟨⟨x, rfl⟩, (isGeCrit3_iff _ x).mpr hx⟩, (sig_eq_liftSig3 w hn hp hself_next hlow hx).symm⟩
    · rintro ⟨t, ⟨⟨x, rfl⟩, hge⟩, rfl⟩
      have hx : gamma (universeAlgebra ho₁) w (n - 3) ≤ x := (isGeCrit3_iff _ x).mp hge
      exact ⟨x, hx, sig_eq_liftSig3 w hn hp hself_next hlow hx⟩
  -- Apply `hchar` at both universes `u` and `v`.
  ext s
  constructor
  · rintro ⟨x, hx, rfl⟩
    have hmem : sig g 3 x ∈ Atlas g' 3 := by
      rw [← hat3]; exact ⟨x, rfl⟩
    obtain ⟨x', hx'⟩ := hmem
    have hge' : gamma (universeAlgebra ho') z' (n - 3) ≤ x' := by
      have h1 : isGeCrit3 (sig g 3 x) := (isGeCrit3_iff g x).mpr hx
      rw [← hx'] at h1
      exact (isGeCrit3_iff g' x').mp h1
    refine ⟨x', hge', ?_⟩
    rw [sig_eq_liftSig3 z' hn hp hself_next hlow hge',
      sig_eq_liftSig3 z hn hp hself_next hlow hx, hx']
  · rintro ⟨x', hx', rfl⟩
    have hmem : sig g' 3 x' ∈ Atlas g 3 := by
      rw [hat3]; exact ⟨x', rfl⟩
    obtain ⟨x, hx⟩ := hmem
    have hge : gamma (universeAlgebra ho) z (n - 3) ≤ x := by
      have h1 : isGeCrit3 (sig g' 3 x') := (isGeCrit3_iff g' x').mpr hx'
      rw [← hx] at h1
      exact (isGeCrit3_iff g x).mp h1
    refine ⟨x, hge, ?_⟩
    rw [sig_eq_liftSig3 z hn hp hself_next hlow hge,
      sig_eq_liftSig3 z' hn hp hself_next hlow hx', hx]

/-- Corollary: under the third-band finite-table hypotheses at stage `n ≥ 5`, every separating
    source point `x` (`sig z n x ∉ Atlas z' n`) must lie strictly below `γ z (n - 3)`. -/
theorem separating_lt_gamma_sub_three (z : Self ho) (z' : Self ho') {n : ℕ} (hn : 5 ≤ n)
    (hp : FirstHit (2 ^ n) (2 ^ (n - 3)) (2 ^ (n - 1)))
    (hself_next : value (2 ^ (n + 1)) (2 ^ (n - 3)) (2 ^ (n - 3)) = 2 ^ (n - 2))
    (hlow : ∀ a, 0 < a → a < 2 ^ (n - 3) → value (2 ^ n) a (2 ^ (n - 3)) = 2 ^ n)
    {x : Set.Iio o} (hx : sig z n x ∉ Atlas z' n) :
    x < gamma (universeAlgebra ho) z (n - 3) := by
  by_contra! hge
  have hmem : sig z n x ∈ ThirdBandAtlas z n := ⟨x, hge, rfl⟩
  rw [thirdBandAtlas_eq z z' hn hp hself_next hlow] at hmem
  obtain ⟨x', _, hx'⟩ := hmem
  exact hx ⟨x', hx'⟩

end ThirdBandInvariance

/-! ## Section 4: Unconditional Stage-7 (`n = 7`) Third-Band Atlas Invariance

Pure kernel verification (`decide`, zero `native_decide`) of the compressed period-prefix tables
for `A_7` (`N = 128`, rows `1..127`, 1,131 entries) and `A_8` (`N = 256`, rows `16..255`, 2,545
entries) discharges all three finite-table hypotheses at `n = 7`:
1. `FirstHit 128 16 64`
2. `value 256 16 16 = 32`
3. `∀ a, 0 < a → a < 16 → value 128 a 16 = 128`

This yields unconditional invariance of `ThirdBandAtlas z 7` on `[γ(4), o)` and proves that any
stage-7 separating point must lie strictly below `γ(4)`. -/

section StageSevenUnconditional

/-- Binary-indexed lookup tree for fast kernel-side `decide` verification. -/
private inductive BTree (α : Type) where
  | leaf : BTree α
  | node : α → BTree α → BTree α → BTree α

private abbrev L {α : Type} : BTree α := .leaf
private abbrev N {α : Type} : α → BTree α → BTree α → BTree α := .node

private def BTree.get {α : Type} (d : α) : BTree α → ℕ → α
  | .leaf, _ => d
  | .node v l r, n =>
    if n == 0 then v
    else if n % 2 == 0 then l.get d (n / 2)
    else r.get d (n / 2)

/-- Look up `(a, b)` in a compressed period-prefix table for `A_n` (`N = 2^n`). -/
private def tblLookup (N : ℕ) (tbl : BTree (ℕ × BTree ℕ)) (a b : ℕ) : ℕ :=
  if a == N then b
  else
    let entry := tbl.get (0, .leaf) a
    entry.2.get 0 ((b - 1) % entry.1 + 1)

private def allRangeGo (p : ℕ → Bool) : ℕ → ℕ → Bool
  | 0, _ => true
  | n + 1, k => p k && allRangeGo p n (k + 1)

/-- Check `p k = true` for all `k` with `lo ≤ k < hi`. -/
private def allRange (lo hi : ℕ) (p : ℕ → Bool) : Bool :=
  allRangeGo p (hi - lo) lo

private theorem allRange_spec {lo hi : ℕ} {p : ℕ → Bool}
    (h : allRange lo hi p = true) {k : ℕ} (hlo : lo ≤ k) (hhi : k < hi) :
    p k = true := by
  unfold allRange at h
  have hgo : ∀ m start, allRangeGo p m start = true →
      ∀ j, start ≤ j → j < start + m → p j = true := by
    intro m
    induction m with
    | zero => intro start _ j h1 h2; omega
    | succ m ih =>
      intro start hm j h1 h2
      unfold allRangeGo at hm
      simp only [Bool.and_eq_true] at hm
      rcases eq_or_lt_of_le h1 with rfl | hgt
      · exact hm.1
      · exact ih (start + 1) hm.2 j (by omega) (by omega)
  exact hgo (hi - lo) lo h k hlo (by omega)

private def checkRow (M : ℕ) (tbl : BTree (ℕ × BTree ℕ)) (a : ℕ) : Bool :=
  let entry := tbl.get (0, .leaf) a
  let len := entry.1
  let row := entry.2
  decide (0 < len) &&
  decide (len ≤ M) &&
  (row.get 0 1 == a + 1) &&
  (row.get 0 len == M) &&
  allRange 1 (len + 1) (fun b =>
    let v := row.get 0 b
    decide (a < v) && decide (v ≤ M)) &&
  allRange 1 len (fun b =>
    row.get 0 (b + 1) == tblLookup M tbl (row.get 0 b) (a + 1))

private def checkTable (M lo : ℕ) (tbl : BTree (ℕ × BTree ℕ)) : Bool :=
  allRange lo M (checkRow M tbl)

private theorem checkTable_spec {M lo : ℕ} {tbl : BTree (ℕ × BTree ℕ)}
    (hlo_pos : 1 ≤ lo) (hlo_le : lo ≤ M) (hok : checkTable M lo tbl = true) :
    ∀ a b, lo ≤ a → a ≤ M → 1 ≤ b → b ≤ M → value M a b = tblLookup M tbl a b := by
  intro a
  suffices h : ∀ d a, M - a = d → lo ≤ a → a ≤ M →
      ∀ b, 1 ≤ b → b ≤ M → value M a b = tblLookup M tbl a b from
    fun b ha1 ha2 hb1 hb2 => h (M - a) a rfl ha1 ha2 b hb1 hb2
  intro d
  induction d using Nat.strong_induction_on with
  | h d ih =>
    intro a hd ha_lo ha_le b hb1 hb2
    rcases eq_or_lt_of_le ha_le with rfl | ha_lt
    · rw [(value_source a).top hb1 hb2]
      simp [tblLookup]
    · have hrow := allRange_spec hok ha_lo ha_lt
      unfold checkRow at hrow
      simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hrow
      rcases hrow with ⟨⟨⟨⟨⟨hlen_pos, hlen_le⟩, hfirst⟩, hlast⟩, hbounds⟩, hstep⟩
      set entry := tbl.get (0, .leaf) a
      set len := entry.1
      set row := entry.2
      have hlookup_a : ∀ c, tblLookup M tbl a c = row.get 0 ((c - 1) % len + 1) := by
        intro c
        simp only [tblLookup, beq_iff_eq, Nat.ne_of_lt ha_lt, ↓reduceIte]
        rfl
      rw [hlookup_a b]
      induction b with
      | zero => omega
      | succ k ihb =>
        rcases Nat.eq_zero_or_pos k with rfl | hk_pos
        · rw [(value_source M).first (by omega) ha_lt]
          simpa using hfirst.symm
        · rw [(value_source M).next (by omega) ha_lt hk_pos (by omega)]
          rw [ihb hk_pos (by omega)]
          set r := (k - 1) % len + 1
          have hr1 : 1 ≤ r := by omega
          have hr_le : r ≤ len := by
            have := Nat.mod_lt (k - 1) hlen_pos; omega
          have hrb := allRange_spec hbounds hr1 (by omega : r < len + 1)
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hrb
          have hv_gt : a < row.get 0 r := hrb.1
          have hv_le : row.get 0 r ≤ M := hrb.2
          rw [ih (M - row.get 0 r) (by omega) (row.get 0 r) rfl (by omega) hv_le
              (a + 1) (by omega) (by omega)]
          rcases eq_or_lt_of_le hr_le with hr_eq | hr_lt
          · have hmod : k % len = 0 := by
              have hdiv := Nat.div_add_mod (k - 1) len
              have hkl : k = len * ((k - 1) / len + 1) := by
                have : (k - 1) % len = len - 1 := by omega
                rw [Nat.mul_add, Nat.mul_one]; omega
              rw [hkl, Nat.mul_mod_right]
            simp only [Nat.add_sub_cancel, hmod, zero_add]
            rw [hr_eq, hlast]
            simp [tblLookup, hfirst]
          · have hmod : k % len = (k - 1) % len + 1 := by
              have hdiv := Nat.div_add_mod (k - 1) len
              have hk_eq : k = ((k - 1) % len + 1) + len * ((k - 1) / len) := by omega
              conv_lhs => rw [hk_eq, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
            simp only [Nat.add_sub_cancel, hmod]
            have hst := allRange_spec hstep hr1 hr_lt
            simp only [beq_iff_eq] at hst
            exact hst.symm

private def a7Tbl : BTree (ℕ × BTree ℕ) :=
  (N (0, L) (N (0, L) (N (0, L) (N (0, L) (N (0, L) (N (0, L) (N (0, L) L (N (64, (N 0 (N 0 (N 0 (N 0
  (N 0 (N 0 (N 0 L (N 128 L L)) (N 96 L L)) (N 80 L (N 112 L L))) (N 72 (N 0 L (N 104 L L)) (N 88 L (N
  120 L L)))) (N 68 (N 0 (N 0 L (N 100 L L)) (N 84 L (N 116 L L))) (N 76 (N 0 L (N 108 L L)) (N 92 L
  (N 124 L L))))) (N 66 (N 0 (N 0 (N 0 L (N 98 L L)) (N 82 L (N 114 L L))) (N 74 (N 0 L (N 106 L L))
  (N 90 L (N 122 L L)))) (N 70 (N 0 (N 0 L (N 102 L L)) (N 86 L (N 118 L L))) (N 78 (N 0 L (N 110 L
  L)) (N 94 L (N 126 L L)))))) (N 65 (N 0 (N 0 (N 0 (N 0 L (N 97 L L)) (N 81 L (N 113 L L))) (N 73 (N
  0 L (N 105 L L)) (N 89 L (N 121 L L)))) (N 69 (N 0 (N 0 L (N 101 L L)) (N 85 L (N 117 L L))) (N 77
  (N 0 L (N 109 L L)) (N 93 L (N 125 L L))))) (N 67 (N 0 (N 0 (N 0 L (N 99 L L)) (N 83 L (N 115 L L)))
  (N 75 (N 0 L (N 107 L L)) (N 91 L (N 123 L L)))) (N 71 (N 0 (N 0 L (N 103 L L)) (N 87 L (N 119 L
  L))) (N 79 (N 0 L (N 111 L L)) (N 95 L (N 127 L L)))))))) L L)) (N (64, (N 0 (N 0 (N 0 (N 0 (N 0 (N
  0 (N 0 L (N 128 L L)) (N 64 L L)) (N 48 L (N 112 L L))) (N 40 (N 0 L (N 104 L L)) (N 56 L (N 120 L
  L)))) (N 36 (N 0 (N 0 L (N 100 L L)) (N 52 L (N 116 L L))) (N 44 (N 0 L (N 108 L L)) (N 60 L (N 124
  L L))))) (N 34 (N 0 (N 0 (N 0 L (N 98 L L)) (N 50 L (N 114 L L))) (N 42 (N 0 L (N 106 L L)) (N 58 L
  (N 122 L L)))) (N 38 (N 0 (N 0 L (N 102 L L)) (N 54 L (N 118 L L))) (N 46 (N 0 L (N 110 L L)) (N 62
  L (N 126 L L)))))) (N 33 (N 0 (N 0 (N 0 (N 0 L (N 97 L L)) (N 49 L (N 113 L L))) (N 41 (N 0 L (N 105
  L L)) (N 57 L (N 121 L L)))) (N 37 (N 0 (N 0 L (N 101 L L)) (N 53 L (N 117 L L))) (N 45 (N 0 L (N
  109 L L)) (N 61 L (N 125 L L))))) (N 35 (N 0 (N 0 (N 0 L (N 99 L L)) (N 51 L (N 115 L L))) (N 43 (N
  0 L (N 107 L L)) (N 59 L (N 123 L L)))) (N 39 (N 0 (N 0 L (N 103 L L)) (N 55 L (N 119 L L))) (N 47
  (N 0 L (N 111 L L)) (N 63 L (N 127 L L)))))))) L (N (32, (N 0 (N 0 (N 0 (N 0 (N 0 (N 0 L (N 128 L
  L)) (N 112 L L)) (N 104 L (N 120 L L))) (N 100 (N 0 L (N 116 L L)) (N 108 L (N 124 L L)))) (N 98 (N
  0 (N 0 L (N 114 L L)) (N 106 L (N 122 L L))) (N 102 (N 0 L (N 118 L L)) (N 110 L (N 126 L L))))) (N
  97 (N 0 (N 0 (N 0 L (N 113 L L)) (N 105 L (N 121 L L))) (N 101 (N 0 L (N 117 L L)) (N 109 L (N 125 L
  L)))) (N 99 (N 0 (N 0 L (N 115 L L)) (N 107 L (N 123 L L))) (N 103 (N 0 L (N 119 L L)) (N 111 L (N
  127 L L))))))) L L))) (N (64, (N 0 (N 0 (N 0 (N 0 (N 0 (N 0 (N 0 L (N 128 L L)) (N 64 L L)) (N 32 L
  (N 96 L L))) (N 24 (N 0 L (N 88 L L)) (N 56 L (N 120 L L)))) (N 20 (N 0 (N 0 L (N 84 L L)) (N 52 L
  (N 116 L L))) (N 28 (N 0 L (N 92 L L)) (N 60 L (N 124 L L))))) (N 18 (N 0 (N 0 (N 0 L (N 82 L L)) (N
  50 L (N 114 L L))) (N 26 (N 0 L (N 90 L L)) (N 58 L (N 122 L L)))) (N 22 (N 0 (N 0 L (N 86 L L)) (N
  54 L (N 118 L L))) (N 30 (N 0 L (N 94 L L)) (N 62 L (N 126 L L)))))) (N 17 (N 0 (N 0 (N 0 (N 0 L (N
  81 L L)) (N 49 L (N 113 L L))) (N 25 (N 0 L (N 89 L L)) (N 57 L (N 121 L L)))) (N 21 (N 0 (N 0 L (N
  85 L L)) (N 53 L (N 117 L L))) (N 29 (N 0 L (N 93 L L)) (N 61 L (N 125 L L))))) (N 19 (N 0 (N 0 (N 0
  L (N 83 L L)) (N 51 L (N 115 L L))) (N 27 (N 0 L (N 91 L L)) (N 59 L (N 123 L L)))) (N 23 (N 0 (N 0
  L (N 87 L L)) (N 55 L (N 119 L L))) (N 31 (N 0 L (N 95 L L)) (N 63 L (N 127 L L)))))))) (N (0, L) L
  (N (32, (N 0 (N 0 (N 0 (N 0 (N 0 (N 0 L (N 128 L L)) (N 96 L L)) (N 88 L (N 120 L L))) (N 84 (N 0 L
  (N 116 L L)) (N 92 L (N 124 L L)))) (N 82 (N 0 (N 0 L (N 114 L L)) (N 90 L (N 122 L L))) (N 86 (N 0
  L (N 118 L L)) (N 94 L (N 126 L L))))) (N 81 (N 0 (N 0 (N 0 L (N 113 L L)) (N 89 L (N 121 L L))) (N
  85 (N 0 L (N 117 L L)) (N 93 L (N 125 L L)))) (N 83 (N 0 (N 0 L (N 115 L L)) (N 91 L (N 123 L L)))
  (N 87 (N 0 L (N 119 L L)) (N 95 L (N 127 L L))))))) L L)) (N (32, (N 0 (N 0 (N 0 (N 0 (N 0 (N 0 L (N
  128 L L)) (N 64 L L)) (N 56 L (N 120 L L))) (N 52 (N 0 L (N 116 L L)) (N 60 L (N 124 L L)))) (N 50
  (N 0 (N 0 L (N 114 L L)) (N 58 L (N 122 L L))) (N 54 (N 0 L (N 118 L L)) (N 62 L (N 126 L L))))) (N
  49 (N 0 (N 0 (N 0 L (N 113 L L)) (N 57 L (N 121 L L))) (N 53 (N 0 L (N 117 L L)) (N 61 L (N 125 L
  L)))) (N 51 (N 0 (N 0 L (N 115 L L)) (N 59 L (N 123 L L))) (N 55 (N 0 L (N 119 L L)) (N 63 L (N 127
  L L))))))) L (N (16, (N 0 (N 0 (N 0 (N 0 (N 0 L (N 128 L L)) (N 120 L L)) (N 116 L (N 124 L L))) (N
  114 (N 0 L (N 122 L L)) (N 118 L (N 126 L L)))) (N 113 (N 0 (N 0 L (N 121 L L)) (N 117 L (N 125 L
  L))) (N 115 (N 0 L (N 123 L L)) (N 119 L (N 127 L L)))))) L L)))) (N (16, (N 0 (N 0 (N 0 (N 0 (N 0 L
  (N 128 L L)) (N 112 L L)) (N 12 L (N 124 L L))) (N 10 (N 0 L (N 122 L L)) (N 110 L (N 126 L L)))) (N
  9 (N 0 (N 0 L (N 121 L L)) (N 109 L (N 125 L L))) (N 11 (N 0 L (N 123 L L)) (N 111 L (N 127 L
  L)))))) (N (0, L) (N (0, L) L (N (16, (N 0 (N 0 (N 0 (N 0 (N 0 L (N 128 L L)) (N 112 L L)) (N 76 L
  (N 124 L L))) (N 74 (N 0 L (N 122 L L)) (N 110 L (N 126 L L)))) (N 73 (N 0 (N 0 L (N 121 L L)) (N
  109 L (N 125 L L))) (N 75 (N 0 L (N 123 L L)) (N 111 L (N 127 L L)))))) L L)) (N (16, (N 0 (N 0 (N 0
  (N 0 (N 0 L (N 128 L L)) (N 112 L L)) (N 44 L (N 124 L L))) (N 42 (N 0 L (N 122 L L)) (N 110 L (N
  126 L L)))) (N 41 (N 0 (N 0 L (N 121 L L)) (N 109 L (N 125 L L))) (N 43 (N 0 L (N 123 L L)) (N 111 L
  (N 127 L L)))))) L (N (16, (N 0 (N 0 (N 0 (N 0 (N 0 L (N 128 L L)) (N 112 L L)) (N 108 L (N 124 L
  L))) (N 106 (N 0 L (N 122 L L)) (N 110 L (N 126 L L)))) (N 105 (N 0 (N 0 L (N 121 L L)) (N 109 L (N
  125 L L))) (N 107 (N 0 L (N 123 L L)) (N 111 L (N 127 L L)))))) L L))) (N (16, (N 0 (N 0 (N 0 (N 0
  (N 0 L (N 128 L L)) (N 96 L L)) (N 28 L (N 124 L L))) (N 26 (N 0 L (N 122 L L)) (N 94 L (N 126 L
  L)))) (N 25 (N 0 (N 0 L (N 121 L L)) (N 93 L (N 125 L L))) (N 27 (N 0 L (N 123 L L)) (N 95 L (N 127
  L L)))))) (N (0, L) L (N (16, (N 0 (N 0 (N 0 (N 0 (N 0 L (N 128 L L)) (N 96 L L)) (N 92 L (N 124 L
  L))) (N 90 (N 0 L (N 122 L L)) (N 94 L (N 126 L L)))) (N 89 (N 0 (N 0 L (N 121 L L)) (N 93 L (N 125
  L L))) (N 91 (N 0 L (N 123 L L)) (N 95 L (N 127 L L)))))) L L)) (N (16, (N 0 (N 0 (N 0 (N 0 (N 0 L
  (N 128 L L)) (N 64 L L)) (N 60 L (N 124 L L))) (N 58 (N 0 L (N 122 L L)) (N 62 L (N 126 L L)))) (N
  57 (N 0 (N 0 L (N 121 L L)) (N 61 L (N 125 L L))) (N 59 (N 0 L (N 123 L L)) (N 63 L (N 127 L L))))))
  L (N (8, (N 0 (N 0 (N 0 (N 0 L (N 128 L L)) (N 124 L L)) (N 122 L (N 126 L L))) (N 121 (N 0 L (N 125
  L L)) (N 123 L (N 127 L L))))) L L))))) (N (16, (N 0 (N 0 (N 0 (N 0 (N 0 L (N 128 L L)) (N 112 L L))
  (N 8 L (N 120 L L))) (N 6 (N 0 L (N 118 L L)) (N 110 L (N 126 L L)))) (N 5 (N 0 (N 0 L (N 117 L L))
  (N 109 L (N 125 L L))) (N 7 (N 0 L (N 119 L L)) (N 111 L (N 127 L L)))))) (N (0, L) (N (0, L) (N (0,
  L) L (N (16, (N 0 (N 0 (N 0 (N 0 (N 0 L (N 128 L L)) (N 112 L L)) (N 72 L (N 120 L L))) (N 70 (N 0 L
  (N 118 L L)) (N 110 L (N 126 L L)))) (N 69 (N 0 (N 0 L (N 117 L L)) (N 109 L (N 125 L L))) (N 71 (N
  0 L (N 119 L L)) (N 111 L (N 127 L L)))))) L L)) (N (16, (N 0 (N 0 (N 0 (N 0 (N 0 L (N 128 L L)) (N
  112 L L)) (N 40 L (N 120 L L))) (N 38 (N 0 L (N 118 L L)) (N 110 L (N 126 L L)))) (N 37 (N 0 (N 0 L
  (N 117 L L)) (N 109 L (N 125 L L))) (N 39 (N 0 L (N 119 L L)) (N 111 L (N 127 L L)))))) L (N (16, (N
  0 (N 0 (N 0 (N 0 (N 0 L (N 128 L L)) (N 112 L L)) (N 104 L (N 120 L L))) (N 102 (N 0 L (N 118 L L))
  (N 110 L (N 126 L L)))) (N 101 (N 0 (N 0 L (N 117 L L)) (N 109 L (N 125 L L))) (N 103 (N 0 L (N 119
  L L)) (N 111 L (N 127 L L)))))) L L))) (N (16, (N 0 (N 0 (N 0 (N 0 (N 0 L (N 128 L L)) (N 96 L L))
  (N 24 L (N 120 L L))) (N 22 (N 0 L (N 118 L L)) (N 94 L (N 126 L L)))) (N 21 (N 0 (N 0 L (N 117 L
  L)) (N 93 L (N 125 L L))) (N 23 (N 0 L (N 119 L L)) (N 95 L (N 127 L L)))))) (N (0, L) L (N (16, (N
  0 (N 0 (N 0 (N 0 (N 0 L (N 128 L L)) (N 96 L L)) (N 88 L (N 120 L L))) (N 86 (N 0 L (N 118 L L)) (N
  94 L (N 126 L L)))) (N 85 (N 0 (N 0 L (N 117 L L)) (N 93 L (N 125 L L))) (N 87 (N 0 L (N 119 L L))
  (N 95 L (N 127 L L)))))) L L)) (N (16, (N 0 (N 0 (N 0 (N 0 (N 0 L (N 128 L L)) (N 64 L L)) (N 56 L
  (N 120 L L))) (N 54 (N 0 L (N 118 L L)) (N 62 L (N 126 L L)))) (N 53 (N 0 (N 0 L (N 117 L L)) (N 61
  L (N 125 L L))) (N 55 (N 0 L (N 119 L L)) (N 63 L (N 127 L L)))))) L (N (8, (N 0 (N 0 (N 0 (N 0 L (N
  128 L L)) (N 120 L L)) (N 118 L (N 126 L L))) (N 117 (N 0 L (N 125 L L)) (N 119 L (N 127 L L))))) L
  L)))) (N (16, (N 0 (N 0 (N 0 (N 0 (N 0 L (N 128 L L)) (N 96 L L)) (N 80 L (N 112 L L))) (N 14 (N 0 L
  (N 110 L L)) (N 94 L (N 126 L L)))) (N 13 (N 0 (N 0 L (N 109 L L)) (N 93 L (N 125 L L))) (N 15 (N 0
  L (N 111 L L)) (N 95 L (N 127 L L)))))) (N (0, L) (N (0, L) L (N (16, (N 0 (N 0 (N 0 (N 0 (N 0 L (N
  128 L L)) (N 96 L L)) (N 80 L (N 112 L L))) (N 78 (N 0 L (N 110 L L)) (N 94 L (N 126 L L)))) (N 77
  (N 0 (N 0 L (N 109 L L)) (N 93 L (N 125 L L))) (N 79 (N 0 L (N 111 L L)) (N 95 L (N 127 L L)))))) L
  L)) (N (16, (N 0 (N 0 (N 0 (N 0 (N 0 L (N 128 L L)) (N 64 L L)) (N 48 L (N 112 L L))) (N 46 (N 0 L
  (N 110 L L)) (N 62 L (N 126 L L)))) (N 45 (N 0 (N 0 L (N 109 L L)) (N 61 L (N 125 L L))) (N 47 (N 0
  L (N 111 L L)) (N 63 L (N 127 L L)))))) L (N (8, (N 0 (N 0 (N 0 (N 0 L (N 128 L L)) (N 112 L L)) (N
  110 L (N 126 L L))) (N 109 (N 0 L (N 125 L L)) (N 111 L (N 127 L L))))) L L))) (N (16, (N 0 (N 0 (N
  0 (N 0 (N 0 L (N 128 L L)) (N 64 L L)) (N 32 L (N 96 L L))) (N 30 (N 0 L (N 94 L L)) (N 62 L (N 126
  L L)))) (N 29 (N 0 (N 0 L (N 93 L L)) (N 61 L (N 125 L L))) (N 31 (N 0 L (N 95 L L)) (N 63 L (N 127
  L L)))))) (N (0, L) L (N (8, (N 0 (N 0 (N 0 (N 0 L (N 128 L L)) (N 96 L L)) (N 94 L (N 126 L L))) (N
  93 (N 0 L (N 125 L L)) (N 95 L (N 127 L L))))) L L)) (N (8, (N 0 (N 0 (N 0 (N 0 L (N 128 L L)) (N 64
  L L)) (N 62 L (N 126 L L))) (N 61 (N 0 L (N 125 L L)) (N 63 L (N 127 L L))))) L (N (4, (N 0 (N 0 (N
  0 L (N 128 L L)) (N 126 L L)) (N 125 L (N 127 L L)))) L L)))))) (N (16, (N 0 (N 0 (N 0 (N 0 (N 0 L
  (N 128 L L)) (N 64 L L)) (N 48 L (N 112 L L))) (N 12 (N 0 L (N 76 L L)) (N 60 L (N 124 L L)))) (N 3
  (N 0 (N 0 L (N 67 L L)) (N 51 L (N 115 L L))) (N 15 (N 0 L (N 79 L L)) (N 63 L (N 127 L L)))))) (N
  (0, L) (N (0, L) (N (0, L) (N (0, L) L (N (8, (N 0 (N 0 (N 0 (N 0 L (N 128 L L)) (N 112 L L)) (N 76
  L (N 124 L L))) (N 67 (N 0 L (N 115 L L)) (N 79 L (N 127 L L))))) L L)) (N (8, (N 0 (N 0 (N 0 (N 0 L
  (N 128 L L)) (N 112 L L)) (N 44 L (N 124 L L))) (N 35 (N 0 L (N 115 L L)) (N 47 L (N 127 L L))))) L
  (N (8, (N 0 (N 0 (N 0 (N 0 L (N 128 L L)) (N 112 L L)) (N 108 L (N 124 L L))) (N 99 (N 0 L (N 115 L
  L)) (N 111 L (N 127 L L))))) L L))) (N (8, (N 0 (N 0 (N 0 (N 0 L (N 128 L L)) (N 96 L L)) (N 28 L (N
  124 L L))) (N 19 (N 0 L (N 115 L L)) (N 31 L (N 127 L L))))) (N (0, L) L (N (8, (N 0 (N 0 (N 0 (N 0
  L (N 128 L L)) (N 96 L L)) (N 92 L (N 124 L L))) (N 83 (N 0 L (N 115 L L)) (N 95 L (N 127 L L))))) L
  L)) (N (8, (N 0 (N 0 (N 0 (N 0 L (N 128 L L)) (N 64 L L)) (N 60 L (N 124 L L))) (N 51 (N 0 L (N 115
  L L)) (N 63 L (N 127 L L))))) L (N (4, (N 0 (N 0 (N 0 L (N 128 L L)) (N 124 L L)) (N 115 L (N 127 L
  L)))) L L)))) (N (4, (N 0 (N 0 (N 0 L (N 128 L L)) (N 124 L L)) (N 11 L (N 127 L L)))) (N (0, L) (N
  (0, L) L (N (4, (N 0 (N 0 (N 0 L (N 128 L L)) (N 124 L L)) (N 75 L (N 127 L L)))) L L)) (N (4, (N 0
  (N 0 (N 0 L (N 128 L L)) (N 124 L L)) (N 43 L (N 127 L L)))) L (N (4, (N 0 (N 0 (N 0 L (N 128 L L))
  (N 124 L L)) (N 107 L (N 127 L L)))) L L))) (N (4, (N 0 (N 0 (N 0 L (N 128 L L)) (N 124 L L)) (N 27
  L (N 127 L L)))) (N (0, L) L (N (4, (N 0 (N 0 (N 0 L (N 128 L L)) (N 124 L L)) (N 91 L (N 127 L
  L)))) L L)) (N (4, (N 0 (N 0 (N 0 L (N 128 L L)) (N 124 L L)) (N 59 L (N 127 L L)))) L (N (4, (N 0
  (N 0 (N 0 L (N 128 L L)) (N 124 L L)) (N 123 L (N 127 L L)))) L L))))) (N (4, (N 0 (N 0 (N 0 L (N
  128 L L)) (N 120 L L)) (N 7 L (N 127 L L)))) (N (0, L) (N (0, L) (N (0, L) L (N (4, (N 0 (N 0 (N 0 L
  (N 128 L L)) (N 120 L L)) (N 71 L (N 127 L L)))) L L)) (N (4, (N 0 (N 0 (N 0 L (N 128 L L)) (N 120 L
  L)) (N 39 L (N 127 L L)))) L (N (4, (N 0 (N 0 (N 0 L (N 128 L L)) (N 120 L L)) (N 103 L (N 127 L
  L)))) L L))) (N (4, (N 0 (N 0 (N 0 L (N 128 L L)) (N 120 L L)) (N 23 L (N 127 L L)))) (N (0, L) L (N
  (4, (N 0 (N 0 (N 0 L (N 128 L L)) (N 120 L L)) (N 87 L (N 127 L L)))) L L)) (N (4, (N 0 (N 0 (N 0 L
  (N 128 L L)) (N 120 L L)) (N 55 L (N 127 L L)))) L (N (4, (N 0 (N 0 (N 0 L (N 128 L L)) (N 120 L L))
  (N 119 L (N 127 L L)))) L L)))) (N (4, (N 0 (N 0 (N 0 L (N 128 L L)) (N 112 L L)) (N 15 L (N 127 L
  L)))) (N (0, L) (N (0, L) L (N (4, (N 0 (N 0 (N 0 L (N 128 L L)) (N 112 L L)) (N 79 L (N 127 L L))))
  L L)) (N (4, (N 0 (N 0 (N 0 L (N 128 L L)) (N 112 L L)) (N 47 L (N 127 L L)))) L (N (4, (N 0 (N 0 (N
  0 L (N 128 L L)) (N 112 L L)) (N 111 L (N 127 L L)))) L L))) (N (4, (N 0 (N 0 (N 0 L (N 128 L L)) (N
  96 L L)) (N 31 L (N 127 L L)))) (N (0, L) L (N (4, (N 0 (N 0 (N 0 L (N 128 L L)) (N 96 L L)) (N 95 L
  (N 127 L L)))) L L)) (N (4, (N 0 (N 0 (N 0 L (N 128 L L)) (N 64 L L)) (N 63 L (N 127 L L)))) L (N
  (2, (N 0 (N 0 L (N 128 L L)) (N 127 L L))) L L))))))) (N (8, (N 0 (N 0 (N 0 (N 0 L (N 128 L L)) (N
  112 L L)) (N 12 L (N 124 L L))) (N 2 (N 0 L (N 114 L L)) (N 14 L (N 126 L L))))) (N (0, L) (N (0, L)
  (N (0, L) (N (0, L) (N (0, L) L (N (8, (N 0 (N 0 (N 0 (N 0 L (N 128 L L)) (N 112 L L)) (N 76 L (N
  124 L L))) (N 66 (N 0 L (N 114 L L)) (N 78 L (N 126 L L))))) L L)) (N (8, (N 0 (N 0 (N 0 (N 0 L (N
  128 L L)) (N 112 L L)) (N 44 L (N 124 L L))) (N 34 (N 0 L (N 114 L L)) (N 46 L (N 126 L L))))) L (N
  (8, (N 0 (N 0 (N 0 (N 0 L (N 128 L L)) (N 112 L L)) (N 108 L (N 124 L L))) (N 98 (N 0 L (N 114 L L))
  (N 110 L (N 126 L L))))) L L))) (N (8, (N 0 (N 0 (N 0 (N 0 L (N 128 L L)) (N 96 L L)) (N 28 L (N 124
  L L))) (N 18 (N 0 L (N 114 L L)) (N 30 L (N 126 L L))))) (N (0, L) L (N (8, (N 0 (N 0 (N 0 (N 0 L (N
  128 L L)) (N 96 L L)) (N 92 L (N 124 L L))) (N 82 (N 0 L (N 114 L L)) (N 94 L (N 126 L L))))) L L))
  (N (8, (N 0 (N 0 (N 0 (N 0 L (N 128 L L)) (N 64 L L)) (N 60 L (N 124 L L))) (N 50 (N 0 L (N 114 L
  L)) (N 62 L (N 126 L L))))) L (N (4, (N 0 (N 0 (N 0 L (N 128 L L)) (N 124 L L)) (N 114 L (N 126 L
  L)))) L L)))) (N (4, (N 0 (N 0 (N 0 L (N 128 L L)) (N 124 L L)) (N 10 L (N 126 L L)))) (N (0, L) (N
  (0, L) L (N (4, (N 0 (N 0 (N 0 L (N 128 L L)) (N 124 L L)) (N 74 L (N 126 L L)))) L L)) (N (4, (N 0
  (N 0 (N 0 L (N 128 L L)) (N 124 L L)) (N 42 L (N 126 L L)))) L (N (4, (N 0 (N 0 (N 0 L (N 128 L L))
  (N 124 L L)) (N 106 L (N 126 L L)))) L L))) (N (4, (N 0 (N 0 (N 0 L (N 128 L L)) (N 124 L L)) (N 26
  L (N 126 L L)))) (N (0, L) L (N (4, (N 0 (N 0 (N 0 L (N 128 L L)) (N 124 L L)) (N 90 L (N 126 L
  L)))) L L)) (N (4, (N 0 (N 0 (N 0 L (N 128 L L)) (N 124 L L)) (N 58 L (N 126 L L)))) L (N (4, (N 0
  (N 0 (N 0 L (N 128 L L)) (N 124 L L)) (N 122 L (N 126 L L)))) L L))))) (N (4, (N 0 (N 0 (N 0 L (N
  128 L L)) (N 120 L L)) (N 6 L (N 126 L L)))) (N (0, L) (N (0, L) (N (0, L) L (N (4, (N 0 (N 0 (N 0 L
  (N 128 L L)) (N 120 L L)) (N 70 L (N 126 L L)))) L L)) (N (4, (N 0 (N 0 (N 0 L (N 128 L L)) (N 120 L
  L)) (N 38 L (N 126 L L)))) L (N (4, (N 0 (N 0 (N 0 L (N 128 L L)) (N 120 L L)) (N 102 L (N 126 L
  L)))) L L))) (N (4, (N 0 (N 0 (N 0 L (N 128 L L)) (N 120 L L)) (N 22 L (N 126 L L)))) (N (0, L) L (N
  (4, (N 0 (N 0 (N 0 L (N 128 L L)) (N 120 L L)) (N 86 L (N 126 L L)))) L L)) (N (4, (N 0 (N 0 (N 0 L
  (N 128 L L)) (N 120 L L)) (N 54 L (N 126 L L)))) L (N (4, (N 0 (N 0 (N 0 L (N 128 L L)) (N 120 L L))
  (N 118 L (N 126 L L)))) L L)))) (N (4, (N 0 (N 0 (N 0 L (N 128 L L)) (N 112 L L)) (N 14 L (N 126 L
  L)))) (N (0, L) (N (0, L) L (N (4, (N 0 (N 0 (N 0 L (N 128 L L)) (N 112 L L)) (N 78 L (N 126 L L))))
  L L)) (N (4, (N 0 (N 0 (N 0 L (N 128 L L)) (N 112 L L)) (N 46 L (N 126 L L)))) L (N (4, (N 0 (N 0 (N
  0 L (N 128 L L)) (N 112 L L)) (N 110 L (N 126 L L)))) L L))) (N (4, (N 0 (N 0 (N 0 L (N 128 L L)) (N
  96 L L)) (N 30 L (N 126 L L)))) (N (0, L) L (N (4, (N 0 (N 0 (N 0 L (N 128 L L)) (N 96 L L)) (N 94 L
  (N 126 L L)))) L L)) (N (4, (N 0 (N 0 (N 0 L (N 128 L L)) (N 64 L L)) (N 62 L (N 126 L L)))) L (N
  (2, (N 0 (N 0 L (N 128 L L)) (N 126 L L))) L L)))))) (N (16, (N 0 (N 0 (N 0 (N 0 (N 0 L (N 128 L L))
  (N 96 L L)) (N 80 L (N 112 L L))) (N 8 (N 0 L (N 104 L L)) (N 88 L (N 120 L L)))) (N 4 (N 0 (N 0 L
  (N 100 L L)) (N 84 L (N 116 L L))) (N 12 (N 0 L (N 108 L L)) (N 92 L (N 124 L L)))))) (N (0, L) (N
  (0, L) (N (0, L) (N (0, L) L (N (16, (N 0 (N 0 (N 0 (N 0 (N 0 L (N 128 L L)) (N 96 L L)) (N 80 L (N
  112 L L))) (N 72 (N 0 L (N 104 L L)) (N 88 L (N 120 L L)))) (N 68 (N 0 (N 0 L (N 100 L L)) (N 84 L
  (N 116 L L))) (N 76 (N 0 L (N 108 L L)) (N 92 L (N 124 L L)))))) L L)) (N (16, (N 0 (N 0 (N 0 (N 0
  (N 0 L (N 128 L L)) (N 64 L L)) (N 48 L (N 112 L L))) (N 40 (N 0 L (N 104 L L)) (N 56 L (N 120 L
  L)))) (N 36 (N 0 (N 0 L (N 100 L L)) (N 52 L (N 116 L L))) (N 44 (N 0 L (N 108 L L)) (N 60 L (N 124
  L L)))))) L (N (8, (N 0 (N 0 (N 0 (N 0 L (N 128 L L)) (N 112 L L)) (N 104 L (N 120 L L))) (N 100 (N
  0 L (N 116 L L)) (N 108 L (N 124 L L))))) L L))) (N (16, (N 0 (N 0 (N 0 (N 0 (N 0 L (N 128 L L)) (N
  64 L L)) (N 32 L (N 96 L L))) (N 24 (N 0 L (N 88 L L)) (N 56 L (N 120 L L)))) (N 20 (N 0 (N 0 L (N
  84 L L)) (N 52 L (N 116 L L))) (N 28 (N 0 L (N 92 L L)) (N 60 L (N 124 L L)))))) (N (0, L) L (N (8,
  (N 0 (N 0 (N 0 (N 0 L (N 128 L L)) (N 96 L L)) (N 88 L (N 120 L L))) (N 84 (N 0 L (N 116 L L)) (N 92
  L (N 124 L L))))) L L)) (N (8, (N 0 (N 0 (N 0 (N 0 L (N 128 L L)) (N 64 L L)) (N 56 L (N 120 L L)))
  (N 52 (N 0 L (N 116 L L)) (N 60 L (N 124 L L))))) L (N (4, (N 0 (N 0 (N 0 L (N 128 L L)) (N 120 L
  L)) (N 116 L (N 124 L L)))) L L)))) (N (4, (N 0 (N 0 (N 0 L (N 128 L L)) (N 112 L L)) (N 12 L (N 124
  L L)))) (N (0, L) (N (0, L) L (N (4, (N 0 (N 0 (N 0 L (N 128 L L)) (N 112 L L)) (N 76 L (N 124 L
  L)))) L L)) (N (4, (N 0 (N 0 (N 0 L (N 128 L L)) (N 112 L L)) (N 44 L (N 124 L L)))) L (N (4, (N 0
  (N 0 (N 0 L (N 128 L L)) (N 112 L L)) (N 108 L (N 124 L L)))) L L))) (N (4, (N 0 (N 0 (N 0 L (N 128
  L L)) (N 96 L L)) (N 28 L (N 124 L L)))) (N (0, L) L (N (4, (N 0 (N 0 (N 0 L (N 128 L L)) (N 96 L
  L)) (N 92 L (N 124 L L)))) L L)) (N (4, (N 0 (N 0 (N 0 L (N 128 L L)) (N 64 L L)) (N 60 L (N 124 L
  L)))) L (N (2, (N 0 (N 0 L (N 128 L L)) (N 124 L L))) L L))))) (N (4, (N 0 (N 0 (N 0 L (N 128 L L))
  (N 112 L L)) (N 8 L (N 120 L L)))) (N (0, L) (N (0, L) (N (0, L) L (N (4, (N 0 (N 0 (N 0 L (N 128 L
  L)) (N 112 L L)) (N 72 L (N 120 L L)))) L L)) (N (4, (N 0 (N 0 (N 0 L (N 128 L L)) (N 112 L L)) (N
  40 L (N 120 L L)))) L (N (4, (N 0 (N 0 (N 0 L (N 128 L L)) (N 112 L L)) (N 104 L (N 120 L L)))) L
  L))) (N (4, (N 0 (N 0 (N 0 L (N 128 L L)) (N 96 L L)) (N 24 L (N 120 L L)))) (N (0, L) L (N (4, (N 0
  (N 0 (N 0 L (N 128 L L)) (N 96 L L)) (N 88 L (N 120 L L)))) L L)) (N (4, (N 0 (N 0 (N 0 L (N 128 L
  L)) (N 64 L L)) (N 56 L (N 120 L L)))) L (N (2, (N 0 (N 0 L (N 128 L L)) (N 120 L L))) L L)))) (N
  (8, (N 0 (N 0 (N 0 (N 0 L (N 128 L L)) (N 64 L L)) (N 32 L (N 96 L L))) (N 16 (N 0 L (N 80 L L)) (N
  48 L (N 112 L L))))) (N (0, L) (N (0, L) L (N (4, (N 0 (N 0 (N 0 L (N 128 L L)) (N 96 L L)) (N 80 L
  (N 112 L L)))) L L)) (N (4, (N 0 (N 0 (N 0 L (N 128 L L)) (N 64 L L)) (N 48 L (N 112 L L)))) L (N
  (2, (N 0 (N 0 L (N 128 L L)) (N 112 L L))) L L))) (N (4, (N 0 (N 0 (N 0 L (N 128 L L)) (N 64 L L))
  (N 32 L (N 96 L L)))) (N (0, L) L (N (2, (N 0 (N 0 L (N 128 L L)) (N 96 L L))) L L)) (N (2, (N 0 (N
  0 L (N 128 L L)) (N 64 L L))) L (N (1, (N 0 L (N 128 L L))) L L))))))))

private def a8Tbl : BTree (ℕ × BTree ℕ) :=
  (N (0, L) (N (0, L) (N (0, L) (N (0, L) (N (0, L) (N (0, L) (N (0, L) (N (0, L) L (N (128, (N 0 (N
  0 (N 0 (N 0 (N 0 (N 0 (N 0 (N 0 L (N 256 L L)) (N 192 L L)) (N 160 L (N 224 L L))) (N 144 (N 0 L (N
  208 L L)) (N 176 L (N 240 L L)))) (N 136 (N 0 (N 0 L (N 200 L L)) (N 168 L (N 232 L L))) (N 152 (N 0
  L (N 216 L L)) (N 184 L (N 248 L L))))) (N 132 (N 0 (N 0 (N 0 L (N 196 L L)) (N 164 L (N 228 L L)))
  (N 148 (N 0 L (N 212 L L)) (N 180 L (N 244 L L)))) (N 140 (N 0 (N 0 L (N 204 L L)) (N 172 L (N 236 L
  L))) (N 156 (N 0 L (N 220 L L)) (N 188 L (N 252 L L)))))) (N 130 (N 0 (N 0 (N 0 (N 0 L (N 194 L L))
  (N 162 L (N 226 L L))) (N 146 (N 0 L (N 210 L L)) (N 178 L (N 242 L L)))) (N 138 (N 0 (N 0 L (N 202
  L L)) (N 170 L (N 234 L L))) (N 154 (N 0 L (N 218 L L)) (N 186 L (N 250 L L))))) (N 134 (N 0 (N 0 (N
  0 L (N 198 L L)) (N 166 L (N 230 L L))) (N 150 (N 0 L (N 214 L L)) (N 182 L (N 246 L L)))) (N 142 (N
  0 (N 0 L (N 206 L L)) (N 174 L (N 238 L L))) (N 158 (N 0 L (N 222 L L)) (N 190 L (N 254 L L)))))))
  (N 129 (N 0 (N 0 (N 0 (N 0 (N 0 L (N 193 L L)) (N 161 L (N 225 L L))) (N 145 (N 0 L (N 209 L L)) (N
  177 L (N 241 L L)))) (N 137 (N 0 (N 0 L (N 201 L L)) (N 169 L (N 233 L L))) (N 153 (N 0 L (N 217 L
  L)) (N 185 L (N 249 L L))))) (N 133 (N 0 (N 0 (N 0 L (N 197 L L)) (N 165 L (N 229 L L))) (N 149 (N 0
  L (N 213 L L)) (N 181 L (N 245 L L)))) (N 141 (N 0 (N 0 L (N 205 L L)) (N 173 L (N 237 L L))) (N 157
  (N 0 L (N 221 L L)) (N 189 L (N 253 L L)))))) (N 131 (N 0 (N 0 (N 0 (N 0 L (N 195 L L)) (N 163 L (N
  227 L L))) (N 147 (N 0 L (N 211 L L)) (N 179 L (N 243 L L)))) (N 139 (N 0 (N 0 L (N 203 L L)) (N 171
  L (N 235 L L))) (N 155 (N 0 L (N 219 L L)) (N 187 L (N 251 L L))))) (N 135 (N 0 (N 0 (N 0 L (N 199 L
  L)) (N 167 L (N 231 L L))) (N 151 (N 0 L (N 215 L L)) (N 183 L (N 247 L L)))) (N 143 (N 0 (N 0 L (N
  207 L L)) (N 175 L (N 239 L L))) (N 159 (N 0 L (N 223 L L)) (N 191 L (N 255 L L))))))))) L L)) (N
  (128, (N 0 (N 0 (N 0 (N 0 (N 0 (N 0 (N 0 (N 0 L (N 256 L L)) (N 128 L L)) (N 96 L (N 224 L L))) (N
  80 (N 0 L (N 208 L L)) (N 112 L (N 240 L L)))) (N 72 (N 0 (N 0 L (N 200 L L)) (N 104 L (N 232 L L)))
  (N 88 (N 0 L (N 216 L L)) (N 120 L (N 248 L L))))) (N 68 (N 0 (N 0 (N 0 L (N 196 L L)) (N 100 L (N
  228 L L))) (N 84 (N 0 L (N 212 L L)) (N 116 L (N 244 L L)))) (N 76 (N 0 (N 0 L (N 204 L L)) (N 108 L
  (N 236 L L))) (N 92 (N 0 L (N 220 L L)) (N 124 L (N 252 L L)))))) (N 66 (N 0 (N 0 (N 0 (N 0 L (N 194
  L L)) (N 98 L (N 226 L L))) (N 82 (N 0 L (N 210 L L)) (N 114 L (N 242 L L)))) (N 74 (N 0 (N 0 L (N
  202 L L)) (N 106 L (N 234 L L))) (N 90 (N 0 L (N 218 L L)) (N 122 L (N 250 L L))))) (N 70 (N 0 (N 0
  (N 0 L (N 198 L L)) (N 102 L (N 230 L L))) (N 86 (N 0 L (N 214 L L)) (N 118 L (N 246 L L)))) (N 78
  (N 0 (N 0 L (N 206 L L)) (N 110 L (N 238 L L))) (N 94 (N 0 L (N 222 L L)) (N 126 L (N 254 L L)))))))
  (N 65 (N 0 (N 0 (N 0 (N 0 (N 0 L (N 193 L L)) (N 97 L (N 225 L L))) (N 81 (N 0 L (N 209 L L)) (N 113
  L (N 241 L L)))) (N 73 (N 0 (N 0 L (N 201 L L)) (N 105 L (N 233 L L))) (N 89 (N 0 L (N 217 L L)) (N
  121 L (N 249 L L))))) (N 69 (N 0 (N 0 (N 0 L (N 197 L L)) (N 101 L (N 229 L L))) (N 85 (N 0 L (N 213
  L L)) (N 117 L (N 245 L L)))) (N 77 (N 0 (N 0 L (N 205 L L)) (N 109 L (N 237 L L))) (N 93 (N 0 L (N
  221 L L)) (N 125 L (N 253 L L)))))) (N 67 (N 0 (N 0 (N 0 (N 0 L (N 195 L L)) (N 99 L (N 227 L L)))
  (N 83 (N 0 L (N 211 L L)) (N 115 L (N 243 L L)))) (N 75 (N 0 (N 0 L (N 203 L L)) (N 107 L (N 235 L
  L))) (N 91 (N 0 L (N 219 L L)) (N 123 L (N 251 L L))))) (N 71 (N 0 (N 0 (N 0 L (N 199 L L)) (N 103 L
  (N 231 L L))) (N 87 (N 0 L (N 215 L L)) (N 119 L (N 247 L L)))) (N 79 (N 0 (N 0 L (N 207 L L)) (N
  111 L (N 239 L L))) (N 95 (N 0 L (N 223 L L)) (N 127 L (N 255 L L))))))))) L (N (64, (N 0 (N 0 (N 0
  (N 0 (N 0 (N 0 (N 0 L (N 256 L L)) (N 224 L L)) (N 208 L (N 240 L L))) (N 200 (N 0 L (N 232 L L)) (N
  216 L (N 248 L L)))) (N 196 (N 0 (N 0 L (N 228 L L)) (N 212 L (N 244 L L))) (N 204 (N 0 L (N 236 L
  L)) (N 220 L (N 252 L L))))) (N 194 (N 0 (N 0 (N 0 L (N 226 L L)) (N 210 L (N 242 L L))) (N 202 (N 0
  L (N 234 L L)) (N 218 L (N 250 L L)))) (N 198 (N 0 (N 0 L (N 230 L L)) (N 214 L (N 246 L L))) (N 206
  (N 0 L (N 238 L L)) (N 222 L (N 254 L L)))))) (N 193 (N 0 (N 0 (N 0 (N 0 L (N 225 L L)) (N 209 L (N
  241 L L))) (N 201 (N 0 L (N 233 L L)) (N 217 L (N 249 L L)))) (N 197 (N 0 (N 0 L (N 229 L L)) (N 213
  L (N 245 L L))) (N 205 (N 0 L (N 237 L L)) (N 221 L (N 253 L L))))) (N 195 (N 0 (N 0 (N 0 L (N 227 L
  L)) (N 211 L (N 243 L L))) (N 203 (N 0 L (N 235 L L)) (N 219 L (N 251 L L)))) (N 199 (N 0 (N 0 L (N
  231 L L)) (N 215 L (N 247 L L))) (N 207 (N 0 L (N 239 L L)) (N 223 L (N 255 L L)))))))) L L))) (N
  (64, (N 0 (N 0 (N 0 (N 0 (N 0 (N 0 (N 0 L (N 256 L L)) (N 192 L L)) (N 48 L (N 240 L L))) (N 40 (N 0
  L (N 232 L L)) (N 184 L (N 248 L L)))) (N 36 (N 0 (N 0 L (N 228 L L)) (N 180 L (N 244 L L))) (N 44
  (N 0 L (N 236 L L)) (N 188 L (N 252 L L))))) (N 34 (N 0 (N 0 (N 0 L (N 226 L L)) (N 178 L (N 242 L
  L))) (N 42 (N 0 L (N 234 L L)) (N 186 L (N 250 L L)))) (N 38 (N 0 (N 0 L (N 230 L L)) (N 182 L (N
  246 L L))) (N 46 (N 0 L (N 238 L L)) (N 190 L (N 254 L L)))))) (N 33 (N 0 (N 0 (N 0 (N 0 L (N 225 L
  L)) (N 177 L (N 241 L L))) (N 41 (N 0 L (N 233 L L)) (N 185 L (N 249 L L)))) (N 37 (N 0 (N 0 L (N
  229 L L)) (N 181 L (N 245 L L))) (N 45 (N 0 L (N 237 L L)) (N 189 L (N 253 L L))))) (N 35 (N 0 (N 0
  (N 0 L (N 227 L L)) (N 179 L (N 243 L L))) (N 43 (N 0 L (N 235 L L)) (N 187 L (N 251 L L)))) (N 39
  (N 0 (N 0 L (N 231 L L)) (N 183 L (N 247 L L))) (N 47 (N 0 L (N 239 L L)) (N 191 L (N 255 L
  L)))))))) (N (0, L) L (N (64, (N 0 (N 0 (N 0 (N 0 (N 0 (N 0 (N 0 L (N 256 L L)) (N 192 L L)) (N 176
  L (N 240 L L))) (N 168 (N 0 L (N 232 L L)) (N 184 L (N 248 L L)))) (N 164 (N 0 (N 0 L (N 228 L L))
  (N 180 L (N 244 L L))) (N 172 (N 0 L (N 236 L L)) (N 188 L (N 252 L L))))) (N 162 (N 0 (N 0 (N 0 L
  (N 226 L L)) (N 178 L (N 242 L L))) (N 170 (N 0 L (N 234 L L)) (N 186 L (N 250 L L)))) (N 166 (N 0
  (N 0 L (N 230 L L)) (N 182 L (N 246 L L))) (N 174 (N 0 L (N 238 L L)) (N 190 L (N 254 L L)))))) (N
  161 (N 0 (N 0 (N 0 (N 0 L (N 225 L L)) (N 177 L (N 241 L L))) (N 169 (N 0 L (N 233 L L)) (N 185 L (N
  249 L L)))) (N 165 (N 0 (N 0 L (N 229 L L)) (N 181 L (N 245 L L))) (N 173 (N 0 L (N 237 L L)) (N 189
  L (N 253 L L))))) (N 163 (N 0 (N 0 (N 0 L (N 227 L L)) (N 179 L (N 243 L L))) (N 171 (N 0 L (N 235 L
  L)) (N 187 L (N 251 L L)))) (N 167 (N 0 (N 0 L (N 231 L L)) (N 183 L (N 247 L L))) (N 175 (N 0 L (N
  239 L L)) (N 191 L (N 255 L L)))))))) L L)) (N (64, (N 0 (N 0 (N 0 (N 0 (N 0 (N 0 (N 0 L (N 256 L
  L)) (N 128 L L)) (N 112 L (N 240 L L))) (N 104 (N 0 L (N 232 L L)) (N 120 L (N 248 L L)))) (N 100 (N
  0 (N 0 L (N 228 L L)) (N 116 L (N 244 L L))) (N 108 (N 0 L (N 236 L L)) (N 124 L (N 252 L L))))) (N
  98 (N 0 (N 0 (N 0 L (N 226 L L)) (N 114 L (N 242 L L))) (N 106 (N 0 L (N 234 L L)) (N 122 L (N 250 L
  L)))) (N 102 (N 0 (N 0 L (N 230 L L)) (N 118 L (N 246 L L))) (N 110 (N 0 L (N 238 L L)) (N 126 L (N
  254 L L)))))) (N 97 (N 0 (N 0 (N 0 (N 0 L (N 225 L L)) (N 113 L (N 241 L L))) (N 105 (N 0 L (N 233 L
  L)) (N 121 L (N 249 L L)))) (N 101 (N 0 (N 0 L (N 229 L L)) (N 117 L (N 245 L L))) (N 109 (N 0 L (N
  237 L L)) (N 125 L (N 253 L L))))) (N 99 (N 0 (N 0 (N 0 L (N 227 L L)) (N 115 L (N 243 L L))) (N 107
  (N 0 L (N 235 L L)) (N 123 L (N 251 L L)))) (N 103 (N 0 (N 0 L (N 231 L L)) (N 119 L (N 247 L L)))
  (N 111 (N 0 L (N 239 L L)) (N 127 L (N 255 L L)))))))) L (N (32, (N 0 (N 0 (N 0 (N 0 (N 0 (N 0 L (N
  256 L L)) (N 240 L L)) (N 232 L (N 248 L L))) (N 228 (N 0 L (N 244 L L)) (N 236 L (N 252 L L)))) (N
  226 (N 0 (N 0 L (N 242 L L)) (N 234 L (N 250 L L))) (N 230 (N 0 L (N 246 L L)) (N 238 L (N 254 L
  L))))) (N 225 (N 0 (N 0 (N 0 L (N 241 L L)) (N 233 L (N 249 L L))) (N 229 (N 0 L (N 245 L L)) (N 237
  L (N 253 L L)))) (N 227 (N 0 (N 0 L (N 243 L L)) (N 235 L (N 251 L L))) (N 231 (N 0 L (N 247 L L))
  (N 239 L (N 255 L L))))))) L L)))) (N (64, (N 0 (N 0 (N 0 (N 0 (N 0 (N 0 (N 0 L (N 256 L L)) (N 192
  L L)) (N 32 L (N 224 L L))) (N 24 (N 0 L (N 216 L L)) (N 184 L (N 248 L L)))) (N 20 (N 0 (N 0 L (N
  212 L L)) (N 180 L (N 244 L L))) (N 28 (N 0 L (N 220 L L)) (N 188 L (N 252 L L))))) (N 18 (N 0 (N 0
  (N 0 L (N 210 L L)) (N 178 L (N 242 L L))) (N 26 (N 0 L (N 218 L L)) (N 186 L (N 250 L L)))) (N 22
  (N 0 (N 0 L (N 214 L L)) (N 182 L (N 246 L L))) (N 30 (N 0 L (N 222 L L)) (N 190 L (N 254 L L))))))
  (N 17 (N 0 (N 0 (N 0 (N 0 L (N 209 L L)) (N 177 L (N 241 L L))) (N 25 (N 0 L (N 217 L L)) (N 185 L
  (N 249 L L)))) (N 21 (N 0 (N 0 L (N 213 L L)) (N 181 L (N 245 L L))) (N 29 (N 0 L (N 221 L L)) (N
  189 L (N 253 L L))))) (N 19 (N 0 (N 0 (N 0 L (N 211 L L)) (N 179 L (N 243 L L))) (N 27 (N 0 L (N 219
  L L)) (N 187 L (N 251 L L)))) (N 23 (N 0 (N 0 L (N 215 L L)) (N 183 L (N 247 L L))) (N 31 (N 0 L (N
  223 L L)) (N 191 L (N 255 L L)))))))) (N (0, L) (N (0, L) L (N (64, (N 0 (N 0 (N 0 (N 0 (N 0 (N 0 (N
  0 L (N 256 L L)) (N 192 L L)) (N 160 L (N 224 L L))) (N 152 (N 0 L (N 216 L L)) (N 184 L (N 248 L
  L)))) (N 148 (N 0 (N 0 L (N 212 L L)) (N 180 L (N 244 L L))) (N 156 (N 0 L (N 220 L L)) (N 188 L (N
  252 L L))))) (N 146 (N 0 (N 0 (N 0 L (N 210 L L)) (N 178 L (N 242 L L))) (N 154 (N 0 L (N 218 L L))
  (N 186 L (N 250 L L)))) (N 150 (N 0 (N 0 L (N 214 L L)) (N 182 L (N 246 L L))) (N 158 (N 0 L (N 222
  L L)) (N 190 L (N 254 L L)))))) (N 145 (N 0 (N 0 (N 0 (N 0 L (N 209 L L)) (N 177 L (N 241 L L))) (N
  153 (N 0 L (N 217 L L)) (N 185 L (N 249 L L)))) (N 149 (N 0 (N 0 L (N 213 L L)) (N 181 L (N 245 L
  L))) (N 157 (N 0 L (N 221 L L)) (N 189 L (N 253 L L))))) (N 147 (N 0 (N 0 (N 0 L (N 211 L L)) (N 179
  L (N 243 L L))) (N 155 (N 0 L (N 219 L L)) (N 187 L (N 251 L L)))) (N 151 (N 0 (N 0 L (N 215 L L))
  (N 183 L (N 247 L L))) (N 159 (N 0 L (N 223 L L)) (N 191 L (N 255 L L)))))))) L L)) (N (64, (N 0 (N
  0 (N 0 (N 0 (N 0 (N 0 (N 0 L (N 256 L L)) (N 128 L L)) (N 96 L (N 224 L L))) (N 88 (N 0 L (N 216 L
  L)) (N 120 L (N 248 L L)))) (N 84 (N 0 (N 0 L (N 212 L L)) (N 116 L (N 244 L L))) (N 92 (N 0 L (N
  220 L L)) (N 124 L (N 252 L L))))) (N 82 (N 0 (N 0 (N 0 L (N 210 L L)) (N 114 L (N 242 L L))) (N 90
  (N 0 L (N 218 L L)) (N 122 L (N 250 L L)))) (N 86 (N 0 (N 0 L (N 214 L L)) (N 118 L (N 246 L L))) (N
  94 (N 0 L (N 222 L L)) (N 126 L (N 254 L L)))))) (N 81 (N 0 (N 0 (N 0 (N 0 L (N 209 L L)) (N 113 L
  (N 241 L L))) (N 89 (N 0 L (N 217 L L)) (N 121 L (N 249 L L)))) (N 85 (N 0 (N 0 L (N 213 L L)) (N
  117 L (N 245 L L))) (N 93 (N 0 L (N 221 L L)) (N 125 L (N 253 L L))))) (N 83 (N 0 (N 0 (N 0 L (N 211
  L L)) (N 115 L (N 243 L L))) (N 91 (N 0 L (N 219 L L)) (N 123 L (N 251 L L)))) (N 87 (N 0 (N 0 L (N
  215 L L)) (N 119 L (N 247 L L))) (N 95 (N 0 L (N 223 L L)) (N 127 L (N 255 L L)))))))) L (N (32, (N
  0 (N 0 (N 0 (N 0 (N 0 (N 0 L (N 256 L L)) (N 224 L L)) (N 216 L (N 248 L L))) (N 212 (N 0 L (N 244 L
  L)) (N 220 L (N 252 L L)))) (N 210 (N 0 (N 0 L (N 242 L L)) (N 218 L (N 250 L L))) (N 214 (N 0 L (N
  246 L L)) (N 222 L (N 254 L L))))) (N 209 (N 0 (N 0 (N 0 L (N 241 L L)) (N 217 L (N 249 L L))) (N
  213 (N 0 L (N 245 L L)) (N 221 L (N 253 L L)))) (N 211 (N 0 (N 0 L (N 243 L L)) (N 219 L (N 251 L
  L))) (N 215 (N 0 L (N 247 L L)) (N 223 L (N 255 L L))))))) L L))) (N (64, (N 0 (N 0 (N 0 (N 0 (N 0
  (N 0 (N 0 L (N 256 L L)) (N 128 L L)) (N 64 L (N 192 L L))) (N 56 (N 0 L (N 184 L L)) (N 120 L (N
  248 L L)))) (N 52 (N 0 (N 0 L (N 180 L L)) (N 116 L (N 244 L L))) (N 60 (N 0 L (N 188 L L)) (N 124 L
  (N 252 L L))))) (N 50 (N 0 (N 0 (N 0 L (N 178 L L)) (N 114 L (N 242 L L))) (N 58 (N 0 L (N 186 L L))
  (N 122 L (N 250 L L)))) (N 54 (N 0 (N 0 L (N 182 L L)) (N 118 L (N 246 L L))) (N 62 (N 0 L (N 190 L
  L)) (N 126 L (N 254 L L)))))) (N 49 (N 0 (N 0 (N 0 (N 0 L (N 177 L L)) (N 113 L (N 241 L L))) (N 57
  (N 0 L (N 185 L L)) (N 121 L (N 249 L L)))) (N 53 (N 0 (N 0 L (N 181 L L)) (N 117 L (N 245 L L))) (N
  61 (N 0 L (N 189 L L)) (N 125 L (N 253 L L))))) (N 51 (N 0 (N 0 (N 0 L (N 179 L L)) (N 115 L (N 243
  L L))) (N 59 (N 0 L (N 187 L L)) (N 123 L (N 251 L L)))) (N 55 (N 0 (N 0 L (N 183 L L)) (N 119 L (N
  247 L L))) (N 63 (N 0 L (N 191 L L)) (N 127 L (N 255 L L)))))))) (N (0, L) L (N (32, (N 0 (N 0 (N 0
  (N 0 (N 0 (N 0 L (N 256 L L)) (N 192 L L)) (N 184 L (N 248 L L))) (N 180 (N 0 L (N 244 L L)) (N 188
  L (N 252 L L)))) (N 178 (N 0 (N 0 L (N 242 L L)) (N 186 L (N 250 L L))) (N 182 (N 0 L (N 246 L L))
  (N 190 L (N 254 L L))))) (N 177 (N 0 (N 0 (N 0 L (N 241 L L)) (N 185 L (N 249 L L))) (N 181 (N 0 L
  (N 245 L L)) (N 189 L (N 253 L L)))) (N 179 (N 0 (N 0 L (N 243 L L)) (N 187 L (N 251 L L))) (N 183
  (N 0 L (N 247 L L)) (N 191 L (N 255 L L))))))) L L)) (N (32, (N 0 (N 0 (N 0 (N 0 (N 0 (N 0 L (N 256
  L L)) (N 128 L L)) (N 120 L (N 248 L L))) (N 116 (N 0 L (N 244 L L)) (N 124 L (N 252 L L)))) (N 114
  (N 0 (N 0 L (N 242 L L)) (N 122 L (N 250 L L))) (N 118 (N 0 L (N 246 L L)) (N 126 L (N 254 L L)))))
  (N 113 (N 0 (N 0 (N 0 L (N 241 L L)) (N 121 L (N 249 L L))) (N 117 (N 0 L (N 245 L L)) (N 125 L (N
  253 L L)))) (N 115 (N 0 (N 0 L (N 243 L L)) (N 123 L (N 251 L L))) (N 119 (N 0 L (N 247 L L)) (N 127
  L (N 255 L L))))))) L (N (16, (N 0 (N 0 (N 0 (N 0 (N 0 L (N 256 L L)) (N 248 L L)) (N 244 L (N 252 L
  L))) (N 242 (N 0 L (N 250 L L)) (N 246 L (N 254 L L)))) (N 241 (N 0 (N 0 L (N 249 L L)) (N 245 L (N
  253 L L))) (N 243 (N 0 L (N 251 L L)) (N 247 L (N 255 L L)))))) L L))))) (N (0, L) (N (0, L) (N (0,
  L) (N (0, L) L (N (16, (N 0 (N 0 (N 0 (N 0 (N 0 L (N 256 L L)) (N 240 L L)) (N 140 L (N 252 L L)))
  (N 138 (N 0 L (N 250 L L)) (N 238 L (N 254 L L)))) (N 137 (N 0 (N 0 L (N 249 L L)) (N 237 L (N 253 L
  L))) (N 139 (N 0 L (N 251 L L)) (N 239 L (N 255 L L)))))) L L)) (N (16, (N 0 (N 0 (N 0 (N 0 (N 0 L
  (N 256 L L)) (N 240 L L)) (N 76 L (N 252 L L))) (N 74 (N 0 L (N 250 L L)) (N 238 L (N 254 L L)))) (N
  73 (N 0 (N 0 L (N 249 L L)) (N 237 L (N 253 L L))) (N 75 (N 0 L (N 251 L L)) (N 239 L (N 255 L
  L)))))) L (N (16, (N 0 (N 0 (N 0 (N 0 (N 0 L (N 256 L L)) (N 240 L L)) (N 204 L (N 252 L L))) (N 202
  (N 0 L (N 250 L L)) (N 238 L (N 254 L L)))) (N 201 (N 0 (N 0 L (N 249 L L)) (N 237 L (N 253 L L)))
  (N 203 (N 0 L (N 251 L L)) (N 239 L (N 255 L L)))))) L L))) (N (16, (N 0 (N 0 (N 0 (N 0 (N 0 L (N
  256 L L)) (N 240 L L)) (N 44 L (N 252 L L))) (N 42 (N 0 L (N 250 L L)) (N 238 L (N 254 L L)))) (N 41
  (N 0 (N 0 L (N 249 L L)) (N 237 L (N 253 L L))) (N 43 (N 0 L (N 251 L L)) (N 239 L (N 255 L L))))))
  (N (0, L) L (N (16, (N 0 (N 0 (N 0 (N 0 (N 0 L (N 256 L L)) (N 240 L L)) (N 172 L (N 252 L L))) (N
  170 (N 0 L (N 250 L L)) (N 238 L (N 254 L L)))) (N 169 (N 0 (N 0 L (N 249 L L)) (N 237 L (N 253 L
  L))) (N 171 (N 0 L (N 251 L L)) (N 239 L (N 255 L L)))))) L L)) (N (16, (N 0 (N 0 (N 0 (N 0 (N 0 L
  (N 256 L L)) (N 240 L L)) (N 108 L (N 252 L L))) (N 106 (N 0 L (N 250 L L)) (N 238 L (N 254 L L))))
  (N 105 (N 0 (N 0 L (N 249 L L)) (N 237 L (N 253 L L))) (N 107 (N 0 L (N 251 L L)) (N 239 L (N 255 L
  L)))))) L (N (16, (N 0 (N 0 (N 0 (N 0 (N 0 L (N 256 L L)) (N 240 L L)) (N 236 L (N 252 L L))) (N 234
  (N 0 L (N 250 L L)) (N 238 L (N 254 L L)))) (N 233 (N 0 (N 0 L (N 249 L L)) (N 237 L (N 253 L L)))
  (N 235 (N 0 L (N 251 L L)) (N 239 L (N 255 L L)))))) L L)))) (N (16, (N 0 (N 0 (N 0 (N 0 (N 0 L (N
  256 L L)) (N 224 L L)) (N 28 L (N 252 L L))) (N 26 (N 0 L (N 250 L L)) (N 222 L (N 254 L L)))) (N 25
  (N 0 (N 0 L (N 249 L L)) (N 221 L (N 253 L L))) (N 27 (N 0 L (N 251 L L)) (N 223 L (N 255 L L))))))
  (N (0, L) (N (0, L) L (N (16, (N 0 (N 0 (N 0 (N 0 (N 0 L (N 256 L L)) (N 224 L L)) (N 156 L (N 252 L
  L))) (N 154 (N 0 L (N 250 L L)) (N 222 L (N 254 L L)))) (N 153 (N 0 (N 0 L (N 249 L L)) (N 221 L (N
  253 L L))) (N 155 (N 0 L (N 251 L L)) (N 223 L (N 255 L L)))))) L L)) (N (16, (N 0 (N 0 (N 0 (N 0 (N
  0 L (N 256 L L)) (N 224 L L)) (N 92 L (N 252 L L))) (N 90 (N 0 L (N 250 L L)) (N 222 L (N 254 L
  L)))) (N 89 (N 0 (N 0 L (N 249 L L)) (N 221 L (N 253 L L))) (N 91 (N 0 L (N 251 L L)) (N 223 L (N
  255 L L)))))) L (N (16, (N 0 (N 0 (N 0 (N 0 (N 0 L (N 256 L L)) (N 224 L L)) (N 220 L (N 252 L L)))
  (N 218 (N 0 L (N 250 L L)) (N 222 L (N 254 L L)))) (N 217 (N 0 (N 0 L (N 249 L L)) (N 221 L (N 253 L
  L))) (N 219 (N 0 L (N 251 L L)) (N 223 L (N 255 L L)))))) L L))) (N (16, (N 0 (N 0 (N 0 (N 0 (N 0 L
  (N 256 L L)) (N 192 L L)) (N 60 L (N 252 L L))) (N 58 (N 0 L (N 250 L L)) (N 190 L (N 254 L L)))) (N
  57 (N 0 (N 0 L (N 249 L L)) (N 189 L (N 253 L L))) (N 59 (N 0 L (N 251 L L)) (N 191 L (N 255 L
  L)))))) (N (0, L) L (N (16, (N 0 (N 0 (N 0 (N 0 (N 0 L (N 256 L L)) (N 192 L L)) (N 188 L (N 252 L
  L))) (N 186 (N 0 L (N 250 L L)) (N 190 L (N 254 L L)))) (N 185 (N 0 (N 0 L (N 249 L L)) (N 189 L (N
  253 L L))) (N 187 (N 0 L (N 251 L L)) (N 191 L (N 255 L L)))))) L L)) (N (16, (N 0 (N 0 (N 0 (N 0 (N
  0 L (N 256 L L)) (N 128 L L)) (N 124 L (N 252 L L))) (N 122 (N 0 L (N 250 L L)) (N 126 L (N 254 L
  L)))) (N 121 (N 0 (N 0 L (N 249 L L)) (N 125 L (N 253 L L))) (N 123 (N 0 L (N 251 L L)) (N 127 L (N
  255 L L)))))) L (N (8, (N 0 (N 0 (N 0 (N 0 L (N 256 L L)) (N 252 L L)) (N 250 L (N 254 L L))) (N 249
  (N 0 L (N 253 L L)) (N 251 L (N 255 L L))))) L L)))))) (N (0, L) (N (0, L) (N (0, L) (N (0, L) (N
  (0, L) L (N (16, (N 0 (N 0 (N 0 (N 0 (N 0 L (N 256 L L)) (N 240 L L)) (N 136 L (N 248 L L))) (N 134
  (N 0 L (N 246 L L)) (N 238 L (N 254 L L)))) (N 133 (N 0 (N 0 L (N 245 L L)) (N 237 L (N 253 L L)))
  (N 135 (N 0 L (N 247 L L)) (N 239 L (N 255 L L)))))) L L)) (N (16, (N 0 (N 0 (N 0 (N 0 (N 0 L (N 256
  L L)) (N 240 L L)) (N 72 L (N 248 L L))) (N 70 (N 0 L (N 246 L L)) (N 238 L (N 254 L L)))) (N 69 (N
  0 (N 0 L (N 245 L L)) (N 237 L (N 253 L L))) (N 71 (N 0 L (N 247 L L)) (N 239 L (N 255 L L)))))) L
  (N (16, (N 0 (N 0 (N 0 (N 0 (N 0 L (N 256 L L)) (N 240 L L)) (N 200 L (N 248 L L))) (N 198 (N 0 L (N
  246 L L)) (N 238 L (N 254 L L)))) (N 197 (N 0 (N 0 L (N 245 L L)) (N 237 L (N 253 L L))) (N 199 (N 0
  L (N 247 L L)) (N 239 L (N 255 L L)))))) L L))) (N (16, (N 0 (N 0 (N 0 (N 0 (N 0 L (N 256 L L)) (N
  240 L L)) (N 40 L (N 248 L L))) (N 38 (N 0 L (N 246 L L)) (N 238 L (N 254 L L)))) (N 37 (N 0 (N 0 L
  (N 245 L L)) (N 237 L (N 253 L L))) (N 39 (N 0 L (N 247 L L)) (N 239 L (N 255 L L)))))) (N (0, L) L
  (N (16, (N 0 (N 0 (N 0 (N 0 (N 0 L (N 256 L L)) (N 240 L L)) (N 168 L (N 248 L L))) (N 166 (N 0 L (N
  246 L L)) (N 238 L (N 254 L L)))) (N 165 (N 0 (N 0 L (N 245 L L)) (N 237 L (N 253 L L))) (N 167 (N 0
  L (N 247 L L)) (N 239 L (N 255 L L)))))) L L)) (N (16, (N 0 (N 0 (N 0 (N 0 (N 0 L (N 256 L L)) (N
  240 L L)) (N 104 L (N 248 L L))) (N 102 (N 0 L (N 246 L L)) (N 238 L (N 254 L L)))) (N 101 (N 0 (N 0
  L (N 245 L L)) (N 237 L (N 253 L L))) (N 103 (N 0 L (N 247 L L)) (N 239 L (N 255 L L)))))) L (N (16,
  (N 0 (N 0 (N 0 (N 0 (N 0 L (N 256 L L)) (N 240 L L)) (N 232 L (N 248 L L))) (N 230 (N 0 L (N 246 L
  L)) (N 238 L (N 254 L L)))) (N 229 (N 0 (N 0 L (N 245 L L)) (N 237 L (N 253 L L))) (N 231 (N 0 L (N
  247 L L)) (N 239 L (N 255 L L)))))) L L)))) (N (16, (N 0 (N 0 (N 0 (N 0 (N 0 L (N 256 L L)) (N 224 L
  L)) (N 24 L (N 248 L L))) (N 22 (N 0 L (N 246 L L)) (N 222 L (N 254 L L)))) (N 21 (N 0 (N 0 L (N 245
  L L)) (N 221 L (N 253 L L))) (N 23 (N 0 L (N 247 L L)) (N 223 L (N 255 L L)))))) (N (0, L) (N (0, L)
  L (N (16, (N 0 (N 0 (N 0 (N 0 (N 0 L (N 256 L L)) (N 224 L L)) (N 152 L (N 248 L L))) (N 150 (N 0 L
  (N 246 L L)) (N 222 L (N 254 L L)))) (N 149 (N 0 (N 0 L (N 245 L L)) (N 221 L (N 253 L L))) (N 151
  (N 0 L (N 247 L L)) (N 223 L (N 255 L L)))))) L L)) (N (16, (N 0 (N 0 (N 0 (N 0 (N 0 L (N 256 L L))
  (N 224 L L)) (N 88 L (N 248 L L))) (N 86 (N 0 L (N 246 L L)) (N 222 L (N 254 L L)))) (N 85 (N 0 (N 0
  L (N 245 L L)) (N 221 L (N 253 L L))) (N 87 (N 0 L (N 247 L L)) (N 223 L (N 255 L L)))))) L (N (16,
  (N 0 (N 0 (N 0 (N 0 (N 0 L (N 256 L L)) (N 224 L L)) (N 216 L (N 248 L L))) (N 214 (N 0 L (N 246 L
  L)) (N 222 L (N 254 L L)))) (N 213 (N 0 (N 0 L (N 245 L L)) (N 221 L (N 253 L L))) (N 215 (N 0 L (N
  247 L L)) (N 223 L (N 255 L L)))))) L L))) (N (16, (N 0 (N 0 (N 0 (N 0 (N 0 L (N 256 L L)) (N 192 L
  L)) (N 56 L (N 248 L L))) (N 54 (N 0 L (N 246 L L)) (N 190 L (N 254 L L)))) (N 53 (N 0 (N 0 L (N 245
  L L)) (N 189 L (N 253 L L))) (N 55 (N 0 L (N 247 L L)) (N 191 L (N 255 L L)))))) (N (0, L) L (N (16,
  (N 0 (N 0 (N 0 (N 0 (N 0 L (N 256 L L)) (N 192 L L)) (N 184 L (N 248 L L))) (N 182 (N 0 L (N 246 L
  L)) (N 190 L (N 254 L L)))) (N 181 (N 0 (N 0 L (N 245 L L)) (N 189 L (N 253 L L))) (N 183 (N 0 L (N
  247 L L)) (N 191 L (N 255 L L)))))) L L)) (N (16, (N 0 (N 0 (N 0 (N 0 (N 0 L (N 256 L L)) (N 128 L
  L)) (N 120 L (N 248 L L))) (N 118 (N 0 L (N 246 L L)) (N 126 L (N 254 L L)))) (N 117 (N 0 (N 0 L (N
  245 L L)) (N 125 L (N 253 L L))) (N 119 (N 0 L (N 247 L L)) (N 127 L (N 255 L L)))))) L (N (8, (N 0
  (N 0 (N 0 (N 0 L (N 256 L L)) (N 248 L L)) (N 246 L (N 254 L L))) (N 245 (N 0 L (N 253 L L)) (N 247
  L (N 255 L L))))) L L))))) (N (0, L) (N (0, L) (N (0, L) (N (0, L) L (N (16, (N 0 (N 0 (N 0 (N 0 (N
  0 L (N 256 L L)) (N 224 L L)) (N 208 L (N 240 L L))) (N 142 (N 0 L (N 238 L L)) (N 222 L (N 254 L
  L)))) (N 141 (N 0 (N 0 L (N 237 L L)) (N 221 L (N 253 L L))) (N 143 (N 0 L (N 239 L L)) (N 223 L (N
  255 L L)))))) L L)) (N (16, (N 0 (N 0 (N 0 (N 0 (N 0 L (N 256 L L)) (N 224 L L)) (N 208 L (N 240 L
  L))) (N 78 (N 0 L (N 238 L L)) (N 222 L (N 254 L L)))) (N 77 (N 0 (N 0 L (N 237 L L)) (N 221 L (N
  253 L L))) (N 79 (N 0 L (N 239 L L)) (N 223 L (N 255 L L)))))) L (N (16, (N 0 (N 0 (N 0 (N 0 (N 0 L
  (N 256 L L)) (N 224 L L)) (N 208 L (N 240 L L))) (N 206 (N 0 L (N 238 L L)) (N 222 L (N 254 L L))))
  (N 205 (N 0 (N 0 L (N 237 L L)) (N 221 L (N 253 L L))) (N 207 (N 0 L (N 239 L L)) (N 223 L (N 255 L
  L)))))) L L))) (N (16, (N 0 (N 0 (N 0 (N 0 (N 0 L (N 256 L L)) (N 192 L L)) (N 48 L (N 240 L L))) (N
  46 (N 0 L (N 238 L L)) (N 190 L (N 254 L L)))) (N 45 (N 0 (N 0 L (N 237 L L)) (N 189 L (N 253 L L)))
  (N 47 (N 0 L (N 239 L L)) (N 191 L (N 255 L L)))))) (N (0, L) L (N (16, (N 0 (N 0 (N 0 (N 0 (N 0 L
  (N 256 L L)) (N 192 L L)) (N 176 L (N 240 L L))) (N 174 (N 0 L (N 238 L L)) (N 190 L (N 254 L L))))
  (N 173 (N 0 (N 0 L (N 237 L L)) (N 189 L (N 253 L L))) (N 175 (N 0 L (N 239 L L)) (N 191 L (N 255 L
  L)))))) L L)) (N (16, (N 0 (N 0 (N 0 (N 0 (N 0 L (N 256 L L)) (N 128 L L)) (N 112 L (N 240 L L))) (N
  110 (N 0 L (N 238 L L)) (N 126 L (N 254 L L)))) (N 109 (N 0 (N 0 L (N 237 L L)) (N 125 L (N 253 L
  L))) (N 111 (N 0 L (N 239 L L)) (N 127 L (N 255 L L)))))) L (N (8, (N 0 (N 0 (N 0 (N 0 L (N 256 L
  L)) (N 240 L L)) (N 238 L (N 254 L L))) (N 237 (N 0 L (N 253 L L)) (N 239 L (N 255 L L))))) L L))))
  (N (16, (N 0 (N 0 (N 0 (N 0 (N 0 L (N 256 L L)) (N 192 L L)) (N 32 L (N 224 L L))) (N 30 (N 0 L (N
  222 L L)) (N 190 L (N 254 L L)))) (N 29 (N 0 (N 0 L (N 221 L L)) (N 189 L (N 253 L L))) (N 31 (N 0 L
  (N 223 L L)) (N 191 L (N 255 L L)))))) (N (0, L) (N (0, L) L (N (16, (N 0 (N 0 (N 0 (N 0 (N 0 L (N
  256 L L)) (N 192 L L)) (N 160 L (N 224 L L))) (N 158 (N 0 L (N 222 L L)) (N 190 L (N 254 L L)))) (N
  157 (N 0 (N 0 L (N 221 L L)) (N 189 L (N 253 L L))) (N 159 (N 0 L (N 223 L L)) (N 191 L (N 255 L
  L)))))) L L)) (N (16, (N 0 (N 0 (N 0 (N 0 (N 0 L (N 256 L L)) (N 128 L L)) (N 96 L (N 224 L L))) (N
  94 (N 0 L (N 222 L L)) (N 126 L (N 254 L L)))) (N 93 (N 0 (N 0 L (N 221 L L)) (N 125 L (N 253 L L)))
  (N 95 (N 0 L (N 223 L L)) (N 127 L (N 255 L L)))))) L (N (8, (N 0 (N 0 (N 0 (N 0 L (N 256 L L)) (N
  224 L L)) (N 222 L (N 254 L L))) (N 221 (N 0 L (N 253 L L)) (N 223 L (N 255 L L))))) L L))) (N (16,
  (N 0 (N 0 (N 0 (N 0 (N 0 L (N 256 L L)) (N 128 L L)) (N 64 L (N 192 L L))) (N 62 (N 0 L (N 190 L L))
  (N 126 L (N 254 L L)))) (N 61 (N 0 (N 0 L (N 189 L L)) (N 125 L (N 253 L L))) (N 63 (N 0 L (N 191 L
  L)) (N 127 L (N 255 L L)))))) (N (0, L) L (N (8, (N 0 (N 0 (N 0 (N 0 L (N 256 L L)) (N 192 L L)) (N
  190 L (N 254 L L))) (N 189 (N 0 L (N 253 L L)) (N 191 L (N 255 L L))))) L L)) (N (8, (N 0 (N 0 (N 0
  (N 0 L (N 256 L L)) (N 128 L L)) (N 126 L (N 254 L L))) (N 125 (N 0 L (N 253 L L)) (N 127 L (N 255 L
  L))))) L (N (4, (N 0 (N 0 (N 0 L (N 256 L L)) (N 254 L L)) (N 253 L (N 255 L L)))) L L))))))) (N (0,
  L) (N (0, L) (N (0, L) (N (0, L) (N (0, L) (N (0, L) L (N (16, (N 0 (N 0 (N 0 (N 0 (N 0 L (N 256 L
  L)) (N 192 L L)) (N 176 L (N 240 L L))) (N 140 (N 0 L (N 204 L L)) (N 188 L (N 252 L L)))) (N 131 (N
  0 (N 0 L (N 195 L L)) (N 179 L (N 243 L L))) (N 143 (N 0 L (N 207 L L)) (N 191 L (N 255 L L)))))) L
  L)) (N (16, (N 0 (N 0 (N 0 (N 0 (N 0 L (N 256 L L)) (N 128 L L)) (N 112 L (N 240 L L))) (N 76 (N 0 L
  (N 204 L L)) (N 124 L (N 252 L L)))) (N 67 (N 0 (N 0 L (N 195 L L)) (N 115 L (N 243 L L))) (N 79 (N
  0 L (N 207 L L)) (N 127 L (N 255 L L)))))) L (N (8, (N 0 (N 0 (N 0 (N 0 L (N 256 L L)) (N 240 L L))
  (N 204 L (N 252 L L))) (N 195 (N 0 L (N 243 L L)) (N 207 L (N 255 L L))))) L L))) (N (8, (N 0 (N 0
  (N 0 (N 0 L (N 256 L L)) (N 240 L L)) (N 44 L (N 252 L L))) (N 35 (N 0 L (N 243 L L)) (N 47 L (N 255
  L L))))) (N (0, L) L (N (8, (N 0 (N 0 (N 0 (N 0 L (N 256 L L)) (N 240 L L)) (N 172 L (N 252 L L)))
  (N 163 (N 0 L (N 243 L L)) (N 175 L (N 255 L L))))) L L)) (N (8, (N 0 (N 0 (N 0 (N 0 L (N 256 L L))
  (N 240 L L)) (N 108 L (N 252 L L))) (N 99 (N 0 L (N 243 L L)) (N 111 L (N 255 L L))))) L (N (8, (N 0
  (N 0 (N 0 (N 0 L (N 256 L L)) (N 240 L L)) (N 236 L (N 252 L L))) (N 227 (N 0 L (N 243 L L)) (N 239
  L (N 255 L L))))) L L)))) (N (8, (N 0 (N 0 (N 0 (N 0 L (N 256 L L)) (N 224 L L)) (N 28 L (N 252 L
  L))) (N 19 (N 0 L (N 243 L L)) (N 31 L (N 255 L L))))) (N (0, L) (N (0, L) L (N (8, (N 0 (N 0 (N 0
  (N 0 L (N 256 L L)) (N 224 L L)) (N 156 L (N 252 L L))) (N 147 (N 0 L (N 243 L L)) (N 159 L (N 255 L
  L))))) L L)) (N (8, (N 0 (N 0 (N 0 (N 0 L (N 256 L L)) (N 224 L L)) (N 92 L (N 252 L L))) (N 83 (N 0
  L (N 243 L L)) (N 95 L (N 255 L L))))) L (N (8, (N 0 (N 0 (N 0 (N 0 L (N 256 L L)) (N 224 L L)) (N
  220 L (N 252 L L))) (N 211 (N 0 L (N 243 L L)) (N 223 L (N 255 L L))))) L L))) (N (8, (N 0 (N 0 (N 0
  (N 0 L (N 256 L L)) (N 192 L L)) (N 60 L (N 252 L L))) (N 51 (N 0 L (N 243 L L)) (N 63 L (N 255 L
  L))))) (N (0, L) L (N (8, (N 0 (N 0 (N 0 (N 0 L (N 256 L L)) (N 192 L L)) (N 188 L (N 252 L L))) (N
  179 (N 0 L (N 243 L L)) (N 191 L (N 255 L L))))) L L)) (N (8, (N 0 (N 0 (N 0 (N 0 L (N 256 L L)) (N
  128 L L)) (N 124 L (N 252 L L))) (N 115 (N 0 L (N 243 L L)) (N 127 L (N 255 L L))))) L (N (4, (N 0
  (N 0 (N 0 L (N 256 L L)) (N 252 L L)) (N 243 L (N 255 L L)))) L L))))) (N (0, L) (N (0, L) (N (0, L)
  (N (0, L) L (N (4, (N 0 (N 0 (N 0 L (N 256 L L)) (N 252 L L)) (N 139 L (N 255 L L)))) L L)) (N (4,
  (N 0 (N 0 (N 0 L (N 256 L L)) (N 252 L L)) (N 75 L (N 255 L L)))) L (N (4, (N 0 (N 0 (N 0 L (N 256 L
  L)) (N 252 L L)) (N 203 L (N 255 L L)))) L L))) (N (4, (N 0 (N 0 (N 0 L (N 256 L L)) (N 252 L L)) (N
  43 L (N 255 L L)))) (N (0, L) L (N (4, (N 0 (N 0 (N 0 L (N 256 L L)) (N 252 L L)) (N 171 L (N 255 L
  L)))) L L)) (N (4, (N 0 (N 0 (N 0 L (N 256 L L)) (N 252 L L)) (N 107 L (N 255 L L)))) L (N (4, (N 0
  (N 0 (N 0 L (N 256 L L)) (N 252 L L)) (N 235 L (N 255 L L)))) L L)))) (N (4, (N 0 (N 0 (N 0 L (N 256
  L L)) (N 252 L L)) (N 27 L (N 255 L L)))) (N (0, L) (N (0, L) L (N (4, (N 0 (N 0 (N 0 L (N 256 L L))
  (N 252 L L)) (N 155 L (N 255 L L)))) L L)) (N (4, (N 0 (N 0 (N 0 L (N 256 L L)) (N 252 L L)) (N 91 L
  (N 255 L L)))) L (N (4, (N 0 (N 0 (N 0 L (N 256 L L)) (N 252 L L)) (N 219 L (N 255 L L)))) L L))) (N
  (4, (N 0 (N 0 (N 0 L (N 256 L L)) (N 252 L L)) (N 59 L (N 255 L L)))) (N (0, L) L (N (4, (N 0 (N 0
  (N 0 L (N 256 L L)) (N 252 L L)) (N 187 L (N 255 L L)))) L L)) (N (4, (N 0 (N 0 (N 0 L (N 256 L L))
  (N 252 L L)) (N 123 L (N 255 L L)))) L (N (4, (N 0 (N 0 (N 0 L (N 256 L L)) (N 252 L L)) (N 251 L (N
  255 L L)))) L L)))))) (N (0, L) (N (0, L) (N (0, L) (N (0, L) (N (0, L) L (N (4, (N 0 (N 0 (N 0 L (N
  256 L L)) (N 248 L L)) (N 135 L (N 255 L L)))) L L)) (N (4, (N 0 (N 0 (N 0 L (N 256 L L)) (N 248 L
  L)) (N 71 L (N 255 L L)))) L (N (4, (N 0 (N 0 (N 0 L (N 256 L L)) (N 248 L L)) (N 199 L (N 255 L
  L)))) L L))) (N (4, (N 0 (N 0 (N 0 L (N 256 L L)) (N 248 L L)) (N 39 L (N 255 L L)))) (N (0, L) L (N
  (4, (N 0 (N 0 (N 0 L (N 256 L L)) (N 248 L L)) (N 167 L (N 255 L L)))) L L)) (N (4, (N 0 (N 0 (N 0 L
  (N 256 L L)) (N 248 L L)) (N 103 L (N 255 L L)))) L (N (4, (N 0 (N 0 (N 0 L (N 256 L L)) (N 248 L
  L)) (N 231 L (N 255 L L)))) L L)))) (N (4, (N 0 (N 0 (N 0 L (N 256 L L)) (N 248 L L)) (N 23 L (N 255
  L L)))) (N (0, L) (N (0, L) L (N (4, (N 0 (N 0 (N 0 L (N 256 L L)) (N 248 L L)) (N 151 L (N 255 L
  L)))) L L)) (N (4, (N 0 (N 0 (N 0 L (N 256 L L)) (N 248 L L)) (N 87 L (N 255 L L)))) L (N (4, (N 0
  (N 0 (N 0 L (N 256 L L)) (N 248 L L)) (N 215 L (N 255 L L)))) L L))) (N (4, (N 0 (N 0 (N 0 L (N 256
  L L)) (N 248 L L)) (N 55 L (N 255 L L)))) (N (0, L) L (N (4, (N 0 (N 0 (N 0 L (N 256 L L)) (N 248 L
  L)) (N 183 L (N 255 L L)))) L L)) (N (4, (N 0 (N 0 (N 0 L (N 256 L L)) (N 248 L L)) (N 119 L (N 255
  L L)))) L (N (4, (N 0 (N 0 (N 0 L (N 256 L L)) (N 248 L L)) (N 247 L (N 255 L L)))) L L))))) (N (0,
  L) (N (0, L) (N (0, L) (N (0, L) L (N (4, (N 0 (N 0 (N 0 L (N 256 L L)) (N 240 L L)) (N 143 L (N 255
  L L)))) L L)) (N (4, (N 0 (N 0 (N 0 L (N 256 L L)) (N 240 L L)) (N 79 L (N 255 L L)))) L (N (4, (N 0
  (N 0 (N 0 L (N 256 L L)) (N 240 L L)) (N 207 L (N 255 L L)))) L L))) (N (4, (N 0 (N 0 (N 0 L (N 256
  L L)) (N 240 L L)) (N 47 L (N 255 L L)))) (N (0, L) L (N (4, (N 0 (N 0 (N 0 L (N 256 L L)) (N 240 L
  L)) (N 175 L (N 255 L L)))) L L)) (N (4, (N 0 (N 0 (N 0 L (N 256 L L)) (N 240 L L)) (N 111 L (N 255
  L L)))) L (N (4, (N 0 (N 0 (N 0 L (N 256 L L)) (N 240 L L)) (N 239 L (N 255 L L)))) L L)))) (N (4,
  (N 0 (N 0 (N 0 L (N 256 L L)) (N 224 L L)) (N 31 L (N 255 L L)))) (N (0, L) (N (0, L) L (N (4, (N 0
  (N 0 (N 0 L (N 256 L L)) (N 224 L L)) (N 159 L (N 255 L L)))) L L)) (N (4, (N 0 (N 0 (N 0 L (N 256 L
  L)) (N 224 L L)) (N 95 L (N 255 L L)))) L (N (4, (N 0 (N 0 (N 0 L (N 256 L L)) (N 224 L L)) (N 223 L
  (N 255 L L)))) L L))) (N (4, (N 0 (N 0 (N 0 L (N 256 L L)) (N 192 L L)) (N 63 L (N 255 L L)))) (N
  (0, L) L (N (4, (N 0 (N 0 (N 0 L (N 256 L L)) (N 192 L L)) (N 191 L (N 255 L L)))) L L)) (N (4, (N 0
  (N 0 (N 0 L (N 256 L L)) (N 128 L L)) (N 127 L (N 255 L L)))) L (N (2, (N 0 (N 0 L (N 256 L L)) (N
  255 L L))) L L)))))))) (N (0, L) (N (0, L) (N (0, L) (N (0, L) (N (0, L) (N (0, L) (N (0, L) L (N
  (8, (N 0 (N 0 (N 0 (N 0 L (N 256 L L)) (N 240 L L)) (N 140 L (N 252 L L))) (N 130 (N 0 L (N 242 L
  L)) (N 142 L (N 254 L L))))) L L)) (N (8, (N 0 (N 0 (N 0 (N 0 L (N 256 L L)) (N 240 L L)) (N 76 L (N
  252 L L))) (N 66 (N 0 L (N 242 L L)) (N 78 L (N 254 L L))))) L (N (8, (N 0 (N 0 (N 0 (N 0 L (N 256 L
  L)) (N 240 L L)) (N 204 L (N 252 L L))) (N 194 (N 0 L (N 242 L L)) (N 206 L (N 254 L L))))) L L)))
  (N (8, (N 0 (N 0 (N 0 (N 0 L (N 256 L L)) (N 240 L L)) (N 44 L (N 252 L L))) (N 34 (N 0 L (N 242 L
  L)) (N 46 L (N 254 L L))))) (N (0, L) L (N (8, (N 0 (N 0 (N 0 (N 0 L (N 256 L L)) (N 240 L L)) (N
  172 L (N 252 L L))) (N 162 (N 0 L (N 242 L L)) (N 174 L (N 254 L L))))) L L)) (N (8, (N 0 (N 0 (N 0
  (N 0 L (N 256 L L)) (N 240 L L)) (N 108 L (N 252 L L))) (N 98 (N 0 L (N 242 L L)) (N 110 L (N 254 L
  L))))) L (N (8, (N 0 (N 0 (N 0 (N 0 L (N 256 L L)) (N 240 L L)) (N 236 L (N 252 L L))) (N 226 (N 0 L
  (N 242 L L)) (N 238 L (N 254 L L))))) L L)))) (N (8, (N 0 (N 0 (N 0 (N 0 L (N 256 L L)) (N 224 L L))
  (N 28 L (N 252 L L))) (N 18 (N 0 L (N 242 L L)) (N 30 L (N 254 L L))))) (N (0, L) (N (0, L) L (N (8,
  (N 0 (N 0 (N 0 (N 0 L (N 256 L L)) (N 224 L L)) (N 156 L (N 252 L L))) (N 146 (N 0 L (N 242 L L)) (N
  158 L (N 254 L L))))) L L)) (N (8, (N 0 (N 0 (N 0 (N 0 L (N 256 L L)) (N 224 L L)) (N 92 L (N 252 L
  L))) (N 82 (N 0 L (N 242 L L)) (N 94 L (N 254 L L))))) L (N (8, (N 0 (N 0 (N 0 (N 0 L (N 256 L L))
  (N 224 L L)) (N 220 L (N 252 L L))) (N 210 (N 0 L (N 242 L L)) (N 222 L (N 254 L L))))) L L))) (N
  (8, (N 0 (N 0 (N 0 (N 0 L (N 256 L L)) (N 192 L L)) (N 60 L (N 252 L L))) (N 50 (N 0 L (N 242 L L))
  (N 62 L (N 254 L L))))) (N (0, L) L (N (8, (N 0 (N 0 (N 0 (N 0 L (N 256 L L)) (N 192 L L)) (N 188 L
  (N 252 L L))) (N 178 (N 0 L (N 242 L L)) (N 190 L (N 254 L L))))) L L)) (N (8, (N 0 (N 0 (N 0 (N 0 L
  (N 256 L L)) (N 128 L L)) (N 124 L (N 252 L L))) (N 114 (N 0 L (N 242 L L)) (N 126 L (N 254 L L)))))
  L (N (4, (N 0 (N 0 (N 0 L (N 256 L L)) (N 252 L L)) (N 242 L (N 254 L L)))) L L))))) (N (0, L) (N
  (0, L) (N (0, L) (N (0, L) L (N (4, (N 0 (N 0 (N 0 L (N 256 L L)) (N 252 L L)) (N 138 L (N 254 L
  L)))) L L)) (N (4, (N 0 (N 0 (N 0 L (N 256 L L)) (N 252 L L)) (N 74 L (N 254 L L)))) L (N (4, (N 0
  (N 0 (N 0 L (N 256 L L)) (N 252 L L)) (N 202 L (N 254 L L)))) L L))) (N (4, (N 0 (N 0 (N 0 L (N 256
  L L)) (N 252 L L)) (N 42 L (N 254 L L)))) (N (0, L) L (N (4, (N 0 (N 0 (N 0 L (N 256 L L)) (N 252 L
  L)) (N 170 L (N 254 L L)))) L L)) (N (4, (N 0 (N 0 (N 0 L (N 256 L L)) (N 252 L L)) (N 106 L (N 254
  L L)))) L (N (4, (N 0 (N 0 (N 0 L (N 256 L L)) (N 252 L L)) (N 234 L (N 254 L L)))) L L)))) (N (4,
  (N 0 (N 0 (N 0 L (N 256 L L)) (N 252 L L)) (N 26 L (N 254 L L)))) (N (0, L) (N (0, L) L (N (4, (N 0
  (N 0 (N 0 L (N 256 L L)) (N 252 L L)) (N 154 L (N 254 L L)))) L L)) (N (4, (N 0 (N 0 (N 0 L (N 256 L
  L)) (N 252 L L)) (N 90 L (N 254 L L)))) L (N (4, (N 0 (N 0 (N 0 L (N 256 L L)) (N 252 L L)) (N 218 L
  (N 254 L L)))) L L))) (N (4, (N 0 (N 0 (N 0 L (N 256 L L)) (N 252 L L)) (N 58 L (N 254 L L)))) (N
  (0, L) L (N (4, (N 0 (N 0 (N 0 L (N 256 L L)) (N 252 L L)) (N 186 L (N 254 L L)))) L L)) (N (4, (N 0
  (N 0 (N 0 L (N 256 L L)) (N 252 L L)) (N 122 L (N 254 L L)))) L (N (4, (N 0 (N 0 (N 0 L (N 256 L L))
  (N 252 L L)) (N 250 L (N 254 L L)))) L L)))))) (N (0, L) (N (0, L) (N (0, L) (N (0, L) (N (0, L) L
  (N (4, (N 0 (N 0 (N 0 L (N 256 L L)) (N 248 L L)) (N 134 L (N 254 L L)))) L L)) (N (4, (N 0 (N 0 (N
  0 L (N 256 L L)) (N 248 L L)) (N 70 L (N 254 L L)))) L (N (4, (N 0 (N 0 (N 0 L (N 256 L L)) (N 248 L
  L)) (N 198 L (N 254 L L)))) L L))) (N (4, (N 0 (N 0 (N 0 L (N 256 L L)) (N 248 L L)) (N 38 L (N 254
  L L)))) (N (0, L) L (N (4, (N 0 (N 0 (N 0 L (N 256 L L)) (N 248 L L)) (N 166 L (N 254 L L)))) L L))
  (N (4, (N 0 (N 0 (N 0 L (N 256 L L)) (N 248 L L)) (N 102 L (N 254 L L)))) L (N (4, (N 0 (N 0 (N 0 L
  (N 256 L L)) (N 248 L L)) (N 230 L (N 254 L L)))) L L)))) (N (4, (N 0 (N 0 (N 0 L (N 256 L L)) (N
  248 L L)) (N 22 L (N 254 L L)))) (N (0, L) (N (0, L) L (N (4, (N 0 (N 0 (N 0 L (N 256 L L)) (N 248 L
  L)) (N 150 L (N 254 L L)))) L L)) (N (4, (N 0 (N 0 (N 0 L (N 256 L L)) (N 248 L L)) (N 86 L (N 254 L
  L)))) L (N (4, (N 0 (N 0 (N 0 L (N 256 L L)) (N 248 L L)) (N 214 L (N 254 L L)))) L L))) (N (4, (N 0
  (N 0 (N 0 L (N 256 L L)) (N 248 L L)) (N 54 L (N 254 L L)))) (N (0, L) L (N (4, (N 0 (N 0 (N 0 L (N
  256 L L)) (N 248 L L)) (N 182 L (N 254 L L)))) L L)) (N (4, (N 0 (N 0 (N 0 L (N 256 L L)) (N 248 L
  L)) (N 118 L (N 254 L L)))) L (N (4, (N 0 (N 0 (N 0 L (N 256 L L)) (N 248 L L)) (N 246 L (N 254 L
  L)))) L L))))) (N (0, L) (N (0, L) (N (0, L) (N (0, L) L (N (4, (N 0 (N 0 (N 0 L (N 256 L L)) (N 240
  L L)) (N 142 L (N 254 L L)))) L L)) (N (4, (N 0 (N 0 (N 0 L (N 256 L L)) (N 240 L L)) (N 78 L (N 254
  L L)))) L (N (4, (N 0 (N 0 (N 0 L (N 256 L L)) (N 240 L L)) (N 206 L (N 254 L L)))) L L))) (N (4, (N
  0 (N 0 (N 0 L (N 256 L L)) (N 240 L L)) (N 46 L (N 254 L L)))) (N (0, L) L (N (4, (N 0 (N 0 (N 0 L
  (N 256 L L)) (N 240 L L)) (N 174 L (N 254 L L)))) L L)) (N (4, (N 0 (N 0 (N 0 L (N 256 L L)) (N 240
  L L)) (N 110 L (N 254 L L)))) L (N (4, (N 0 (N 0 (N 0 L (N 256 L L)) (N 240 L L)) (N 238 L (N 254 L
  L)))) L L)))) (N (4, (N 0 (N 0 (N 0 L (N 256 L L)) (N 224 L L)) (N 30 L (N 254 L L)))) (N (0, L) (N
  (0, L) L (N (4, (N 0 (N 0 (N 0 L (N 256 L L)) (N 224 L L)) (N 158 L (N 254 L L)))) L L)) (N (4, (N 0
  (N 0 (N 0 L (N 256 L L)) (N 224 L L)) (N 94 L (N 254 L L)))) L (N (4, (N 0 (N 0 (N 0 L (N 256 L L))
  (N 224 L L)) (N 222 L (N 254 L L)))) L L))) (N (4, (N 0 (N 0 (N 0 L (N 256 L L)) (N 192 L L)) (N 62
  L (N 254 L L)))) (N (0, L) L (N (4, (N 0 (N 0 (N 0 L (N 256 L L)) (N 192 L L)) (N 190 L (N 254 L
  L)))) L L)) (N (4, (N 0 (N 0 (N 0 L (N 256 L L)) (N 128 L L)) (N 126 L (N 254 L L)))) L (N (2, (N 0
  (N 0 L (N 256 L L)) (N 254 L L))) L L))))))) (N (0, L) (N (0, L) (N (0, L) (N (0, L) (N (0, L) (N
  (0, L) L (N (16, (N 0 (N 0 (N 0 (N 0 (N 0 L (N 256 L L)) (N 224 L L)) (N 208 L (N 240 L L))) (N 136
  (N 0 L (N 232 L L)) (N 216 L (N 248 L L)))) (N 132 (N 0 (N 0 L (N 228 L L)) (N 212 L (N 244 L L)))
  (N 140 (N 0 L (N 236 L L)) (N 220 L (N 252 L L)))))) L L)) (N (16, (N 0 (N 0 (N 0 (N 0 (N 0 L (N 256
  L L)) (N 224 L L)) (N 208 L (N 240 L L))) (N 72 (N 0 L (N 232 L L)) (N 216 L (N 248 L L)))) (N 68 (N
  0 (N 0 L (N 228 L L)) (N 212 L (N 244 L L))) (N 76 (N 0 L (N 236 L L)) (N 220 L (N 252 L L)))))) L
  (N (16, (N 0 (N 0 (N 0 (N 0 (N 0 L (N 256 L L)) (N 224 L L)) (N 208 L (N 240 L L))) (N 200 (N 0 L (N
  232 L L)) (N 216 L (N 248 L L)))) (N 196 (N 0 (N 0 L (N 228 L L)) (N 212 L (N 244 L L))) (N 204 (N 0
  L (N 236 L L)) (N 220 L (N 252 L L)))))) L L))) (N (16, (N 0 (N 0 (N 0 (N 0 (N 0 L (N 256 L L)) (N
  192 L L)) (N 48 L (N 240 L L))) (N 40 (N 0 L (N 232 L L)) (N 184 L (N 248 L L)))) (N 36 (N 0 (N 0 L
  (N 228 L L)) (N 180 L (N 244 L L))) (N 44 (N 0 L (N 236 L L)) (N 188 L (N 252 L L)))))) (N (0, L) L
  (N (16, (N 0 (N 0 (N 0 (N 0 (N 0 L (N 256 L L)) (N 192 L L)) (N 176 L (N 240 L L))) (N 168 (N 0 L (N
  232 L L)) (N 184 L (N 248 L L)))) (N 164 (N 0 (N 0 L (N 228 L L)) (N 180 L (N 244 L L))) (N 172 (N 0
  L (N 236 L L)) (N 188 L (N 252 L L)))))) L L)) (N (16, (N 0 (N 0 (N 0 (N 0 (N 0 L (N 256 L L)) (N
  128 L L)) (N 112 L (N 240 L L))) (N 104 (N 0 L (N 232 L L)) (N 120 L (N 248 L L)))) (N 100 (N 0 (N 0
  L (N 228 L L)) (N 116 L (N 244 L L))) (N 108 (N 0 L (N 236 L L)) (N 124 L (N 252 L L)))))) L (N (8,
  (N 0 (N 0 (N 0 (N 0 L (N 256 L L)) (N 240 L L)) (N 232 L (N 248 L L))) (N 228 (N 0 L (N 244 L L)) (N
  236 L (N 252 L L))))) L L)))) (N (16, (N 0 (N 0 (N 0 (N 0 (N 0 L (N 256 L L)) (N 192 L L)) (N 32 L
  (N 224 L L))) (N 24 (N 0 L (N 216 L L)) (N 184 L (N 248 L L)))) (N 20 (N 0 (N 0 L (N 212 L L)) (N
  180 L (N 244 L L))) (N 28 (N 0 L (N 220 L L)) (N 188 L (N 252 L L)))))) (N (0, L) (N (0, L) L (N
  (16, (N 0 (N 0 (N 0 (N 0 (N 0 L (N 256 L L)) (N 192 L L)) (N 160 L (N 224 L L))) (N 152 (N 0 L (N
  216 L L)) (N 184 L (N 248 L L)))) (N 148 (N 0 (N 0 L (N 212 L L)) (N 180 L (N 244 L L))) (N 156 (N 0
  L (N 220 L L)) (N 188 L (N 252 L L)))))) L L)) (N (16, (N 0 (N 0 (N 0 (N 0 (N 0 L (N 256 L L)) (N
  128 L L)) (N 96 L (N 224 L L))) (N 88 (N 0 L (N 216 L L)) (N 120 L (N 248 L L)))) (N 84 (N 0 (N 0 L
  (N 212 L L)) (N 116 L (N 244 L L))) (N 92 (N 0 L (N 220 L L)) (N 124 L (N 252 L L)))))) L (N (8, (N
  0 (N 0 (N 0 (N 0 L (N 256 L L)) (N 224 L L)) (N 216 L (N 248 L L))) (N 212 (N 0 L (N 244 L L)) (N
  220 L (N 252 L L))))) L L))) (N (16, (N 0 (N 0 (N 0 (N 0 (N 0 L (N 256 L L)) (N 128 L L)) (N 64 L (N
  192 L L))) (N 56 (N 0 L (N 184 L L)) (N 120 L (N 248 L L)))) (N 52 (N 0 (N 0 L (N 180 L L)) (N 116 L
  (N 244 L L))) (N 60 (N 0 L (N 188 L L)) (N 124 L (N 252 L L)))))) (N (0, L) L (N (8, (N 0 (N 0 (N 0
  (N 0 L (N 256 L L)) (N 192 L L)) (N 184 L (N 248 L L))) (N 180 (N 0 L (N 244 L L)) (N 188 L (N 252 L
  L))))) L L)) (N (8, (N 0 (N 0 (N 0 (N 0 L (N 256 L L)) (N 128 L L)) (N 120 L (N 248 L L))) (N 116 (N
  0 L (N 244 L L)) (N 124 L (N 252 L L))))) L (N (4, (N 0 (N 0 (N 0 L (N 256 L L)) (N 248 L L)) (N 244
  L (N 252 L L)))) L L))))) (N (0, L) (N (0, L) (N (0, L) (N (0, L) L (N (4, (N 0 (N 0 (N 0 L (N 256 L
  L)) (N 240 L L)) (N 140 L (N 252 L L)))) L L)) (N (4, (N 0 (N 0 (N 0 L (N 256 L L)) (N 240 L L)) (N
  76 L (N 252 L L)))) L (N (4, (N 0 (N 0 (N 0 L (N 256 L L)) (N 240 L L)) (N 204 L (N 252 L L)))) L
  L))) (N (4, (N 0 (N 0 (N 0 L (N 256 L L)) (N 240 L L)) (N 44 L (N 252 L L)))) (N (0, L) L (N (4, (N
  0 (N 0 (N 0 L (N 256 L L)) (N 240 L L)) (N 172 L (N 252 L L)))) L L)) (N (4, (N 0 (N 0 (N 0 L (N 256
  L L)) (N 240 L L)) (N 108 L (N 252 L L)))) L (N (4, (N 0 (N 0 (N 0 L (N 256 L L)) (N 240 L L)) (N
  236 L (N 252 L L)))) L L)))) (N (4, (N 0 (N 0 (N 0 L (N 256 L L)) (N 224 L L)) (N 28 L (N 252 L
  L)))) (N (0, L) (N (0, L) L (N (4, (N 0 (N 0 (N 0 L (N 256 L L)) (N 224 L L)) (N 156 L (N 252 L
  L)))) L L)) (N (4, (N 0 (N 0 (N 0 L (N 256 L L)) (N 224 L L)) (N 92 L (N 252 L L)))) L (N (4, (N 0
  (N 0 (N 0 L (N 256 L L)) (N 224 L L)) (N 220 L (N 252 L L)))) L L))) (N (4, (N 0 (N 0 (N 0 L (N 256
  L L)) (N 192 L L)) (N 60 L (N 252 L L)))) (N (0, L) L (N (4, (N 0 (N 0 (N 0 L (N 256 L L)) (N 192 L
  L)) (N 188 L (N 252 L L)))) L L)) (N (4, (N 0 (N 0 (N 0 L (N 256 L L)) (N 128 L L)) (N 124 L (N 252
  L L)))) L (N (2, (N 0 (N 0 L (N 256 L L)) (N 252 L L))) L L)))))) (N (0, L) (N (0, L) (N (0, L) (N
  (0, L) (N (0, L) L (N (4, (N 0 (N 0 (N 0 L (N 256 L L)) (N 240 L L)) (N 136 L (N 248 L L)))) L L))
  (N (4, (N 0 (N 0 (N 0 L (N 256 L L)) (N 240 L L)) (N 72 L (N 248 L L)))) L (N (4, (N 0 (N 0 (N 0 L
  (N 256 L L)) (N 240 L L)) (N 200 L (N 248 L L)))) L L))) (N (4, (N 0 (N 0 (N 0 L (N 256 L L)) (N 240
  L L)) (N 40 L (N 248 L L)))) (N (0, L) L (N (4, (N 0 (N 0 (N 0 L (N 256 L L)) (N 240 L L)) (N 168 L
  (N 248 L L)))) L L)) (N (4, (N 0 (N 0 (N 0 L (N 256 L L)) (N 240 L L)) (N 104 L (N 248 L L)))) L (N
  (4, (N 0 (N 0 (N 0 L (N 256 L L)) (N 240 L L)) (N 232 L (N 248 L L)))) L L)))) (N (4, (N 0 (N 0 (N 0
  L (N 256 L L)) (N 224 L L)) (N 24 L (N 248 L L)))) (N (0, L) (N (0, L) L (N (4, (N 0 (N 0 (N 0 L (N
  256 L L)) (N 224 L L)) (N 152 L (N 248 L L)))) L L)) (N (4, (N 0 (N 0 (N 0 L (N 256 L L)) (N 224 L
  L)) (N 88 L (N 248 L L)))) L (N (4, (N 0 (N 0 (N 0 L (N 256 L L)) (N 224 L L)) (N 216 L (N 248 L
  L)))) L L))) (N (4, (N 0 (N 0 (N 0 L (N 256 L L)) (N 192 L L)) (N 56 L (N 248 L L)))) (N (0, L) L (N
  (4, (N 0 (N 0 (N 0 L (N 256 L L)) (N 192 L L)) (N 184 L (N 248 L L)))) L L)) (N (4, (N 0 (N 0 (N 0 L
  (N 256 L L)) (N 128 L L)) (N 120 L (N 248 L L)))) L (N (2, (N 0 (N 0 L (N 256 L L)) (N 248 L L))) L
  L))))) (N (0, L) (N (0, L) (N (0, L) (N (0, L) L (N (8, (N 0 (N 0 (N 0 (N 0 L (N 256 L L)) (N 192 L
  L)) (N 160 L (N 224 L L))) (N 144 (N 0 L (N 208 L L)) (N 176 L (N 240 L L))))) L L)) (N (8, (N 0 (N
  0 (N 0 (N 0 L (N 256 L L)) (N 128 L L)) (N 96 L (N 224 L L))) (N 80 (N 0 L (N 208 L L)) (N 112 L (N
  240 L L))))) L (N (4, (N 0 (N 0 (N 0 L (N 256 L L)) (N 224 L L)) (N 208 L (N 240 L L)))) L L))) (N
  (4, (N 0 (N 0 (N 0 L (N 256 L L)) (N 192 L L)) (N 48 L (N 240 L L)))) (N (0, L) L (N (4, (N 0 (N 0
  (N 0 L (N 256 L L)) (N 192 L L)) (N 176 L (N 240 L L)))) L L)) (N (4, (N 0 (N 0 (N 0 L (N 256 L L))
  (N 128 L L)) (N 112 L (N 240 L L)))) L (N (2, (N 0 (N 0 L (N 256 L L)) (N 240 L L))) L L)))) (N (4,
  (N 0 (N 0 (N 0 L (N 256 L L)) (N 192 L L)) (N 32 L (N 224 L L)))) (N (0, L) (N (0, L) L (N (4, (N 0
  (N 0 (N 0 L (N 256 L L)) (N 192 L L)) (N 160 L (N 224 L L)))) L L)) (N (4, (N 0 (N 0 (N 0 L (N 256 L
  L)) (N 128 L L)) (N 96 L (N 224 L L)))) L (N (2, (N 0 (N 0 L (N 256 L L)) (N 224 L L))) L L))) (N
  (4, (N 0 (N 0 (N 0 L (N 256 L L)) (N 128 L L)) (N 64 L (N 192 L L)))) (N (0, L) L (N (2, (N 0 (N 0 L
  (N 256 L L)) (N 192 L L))) L L)) (N (2, (N 0 (N 0 L (N 256 L L)) (N 128 L L))) L (N (1, (N 0 L (N
  256 L L))) L L)))))))))

private theorem a7_table_ok : checkTable 128 1 a7Tbl = true := by decide

private theorem a8_table_ok : checkTable 256 16 a8Tbl = true := by decide

private theorem a7_val {a b : ℕ} (ha1 : 1 ≤ a) (ha2 : a ≤ 128) (hb1 : 1 ≤ b) (hb2 : b ≤ 128) :
    value 128 a b = tblLookup 128 a7Tbl a b :=
  checkTable_spec (by omega) (by omega) a7_table_ok a b ha1 ha2 hb1 hb2

private theorem a8_val {a b : ℕ} (ha1 : 16 ≤ a) (ha2 : a ≤ 256) (hb1 : 1 ≤ b) (hb2 : b ≤ 256) :
    value 256 a b = tblLookup 256 a8Tbl a b :=
  checkTable_spec (by omega) (by omega) a8_table_ok a b ha1 ha2 hb1 hb2

/-- Verified stage-7 eighth-row period: `p_7(16) = 64 = 2^(7 - 1)`. -/
theorem firstHit_128_16_64 : FirstHit (2 ^ 7) (2 ^ (7 - 3)) (2 ^ (7 - 1)) := by
  change FirstHit 128 16 64
  refine ⟨by omega, by omega, ?_, ?_⟩
  · rw [a7_val (by omega) (by omega) (by omega) (by omega)]
    decide
  · intro j hj1 hj2
    rw [a7_val (by omega) (by omega) (by omega) (by omega)]
    have hchk : allRange 1 64 (fun k => decide (tblLookup 128 a7Tbl 16 k < 128)) = true := by decide
    have := allRange_spec hchk (by omega : 1 ≤ j) hj2
    simpa using this

/-- Verified stage-8 self-application of `16`: `16 *_8 16 = 32 = 2^(7 - 2)`. -/
theorem value_256_16_16 : value (2 ^ (7 + 1)) (2 ^ (7 - 3)) (2 ^ (7 - 3)) = 2 ^ (7 - 2) := by
  change value 256 16 16 = 32
  rw [a8_val (by omega) (by omega) (by omega) (by omega)]
  decide

/-- Verified stage-7 low-row death: every `1 ≤ a < 16` hits `128` by column `16` in `A_7`. -/
theorem dead_below_16_stage_7 :
    ∀ a, 0 < a → a < 2 ^ (7 - 3) → value (2 ^ 7) a (2 ^ (7 - 3)) = 2 ^ 7 := by
  intro a ha1 ha2
  change value 128 a 16 = 128
  rw [a7_val (by omega) (by omega) (by omega) (by omega)]
  have hchk : allRange 1 16 (fun k => tblLookup 128 a7Tbl k 16 == 128) = true := by decide
  have := allRange_spec hchk (by omega : 1 ≤ a) (by omega : a < 16)
  simpa using this

/-- **Unconditional Stage-7 Third-Band Atlas Invariance**: for any two limit ordinals `o, o'`
    (across arbitrary universes `u, v`) and any two strong movers `z : Self ho`, `z' : Self ho'`,
    the stage-7 signature atlas on `[γ(4), o)` is invariant:
    `ThirdBandAtlas z 7 = ThirdBandAtlas z' 7`. -/
theorem thirdBandAtlas_seven_eq {o : Ordinal.{u}} {ho : Order.IsSuccPrelimit o}
    {o' : Ordinal.{v}} {ho' : Order.IsSuccPrelimit o'}
    (z : Self ho) (z' : Self ho') :
    ThirdBandAtlas z 7 = ThirdBandAtlas z' 7 :=
  thirdBandAtlas_eq z z' (by omega) firstHit_128_16_64 value_256_16_16 dead_below_16_stage_7

/-- **Unconditional Stage-7 Separation Bound**: any point `x` separating `sig z 7 x` from
    `Atlas z' 7` must lie strictly below `γ_z(4)`. -/
theorem separating_lt_gamma_four_stage_seven {o : Ordinal.{u}} {ho : Order.IsSuccPrelimit o}
    {o' : Ordinal.{v}} {ho' : Order.IsSuccPrelimit o'}
    (z : Self ho) (z' : Self ho') {x : Set.Iio o}
    (hx : sig z 7 x ∉ Atlas z' 7) :
    x < gamma (universeAlgebra ho) z 4 :=
  separating_lt_gamma_sub_three z z' (by omega)
    firstHit_128_16_64 value_256_16_16 dead_below_16_stage_7 hx

end StageSevenUnconditional

#print axioms firstHit_upper_half
#print axioms live_at_sub_three_ge_eighth
#print axioms iterApp_sub_three_all
#print axioms thirdBandAtlas_eq
#print axioms separating_lt_gamma_sub_three
#print axioms thirdBandAtlas_seven_eq
#print axioms separating_lt_gamma_four_stage_seven

end LogicUnity.CrossRepo.GeminiRecoverThirdBand
