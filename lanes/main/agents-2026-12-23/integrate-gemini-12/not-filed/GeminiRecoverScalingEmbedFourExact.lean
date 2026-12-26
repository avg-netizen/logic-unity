import LogicUnity.CrossRepo.GeminiRecoverScalingEmbedLift
import LogicUnity.CrossRepo.GeminiRecoverFifthBandNine
import LogicUnity.CrossRepo.GeminiRecoverAtlasSix

/-!
# RECOVER (Row 12): Exact Characterization `ScalingEmbed m 4 ↔ m ≤ 8`, `ScalingEmbed 5 8`,
  `value (2^13) 240 16 = 4352`, and Unconditional Stage-10 `[γ 6, o)` Fourth-Band Invariance

Proves:
1. **Universal Forbidden-Band Law** (`forbidden_band_universal`, `forbidden_band_hit`,
   `blockShift_of_forbidden_band_sixteen`):
   If a barrier row `B < 2^(n-1)` satisfies `value (2^n) B u > 2^(n-1)` for all `lo < u ≤ B`,
   then no row `c ∈ [lo, B)` can have `value (2^n) c b = 2^(n-1)` for any `b`; in particular,
   every `c ∈ [lo, B)` that hits `2^(n-1)` at `2^k` in `A_{n-1}` automatically hits `2^n` at `2^k`
   in `A_n` without period doubling.
2. **Stage 11 & Stage 12 Scaling Embeddings** (`scalingEmbed_seven_four`, `scalingEmbed_eight_four`):
   Using `scalingEmbed_succ_iff_eighth`, `scalingEmbed_succ_iff_sixteenth_of_even`, the forbidden
   bands `[192, 240)` and `[48, 192)`, and explicit verification of the 7 special rows in each of
   the three boundary blocks `a = 15, 2, 1`, proves `ScalingEmbed 7 4` (`16 · A_7 ↪ A_11`) and
   `ScalingEmbed 8 4` (`16 · A_8 ↪ A_12`), hence `ScalingEmbed m 4` for all `1 ≤ m ≤ 8`.
3. **Stage 13 Sharp Breakdown & Exact Characterization** (`scalingEmbed_four_eight`,
   `scalingEmbed_five_eight`, `value_thirteen_240_16`, `not_scalingEmbed_four_of_nine_le`,
   `scalingEmbed_four_right_iff`):
   Proves `ScalingEmbed 4 8` (by composition of `ScalingEmbed 4 4` and `ScalingEmbed 8 4`),
   lifts it to `ScalingEmbed 5 8` (`256 · A_5 ↪ A_13`), deduces `value (2^13) 255 b = 256 * b`
   (`1 ≤ b ≤ 32`), applies the forbidden-band law at `B = 255` on `[240, 255)` to obtain
   `value (2^13) 240 16 = 4352 ≠ 256`, and concludes the exact equivalence
   `∀ m ≥ 1, ScalingEmbed m 4 ↔ m ≤ 8`.
4. **Strong-Mover Alignment & Unconditional Stage-10 `[γ 6, o)` Fourth-Band `RECOVER` Invariance**
   (`num_mul_agree_eight_four`, `fourthBandAtlas_ten_eq`, `separating_lt_gamma_six_stage_ten`,
   `eqBandSig_ten_mem_of_ge_gamma_six`, `fourthBandAtlas_eleven_eq_of_atlas_seven`):
   Combines `blockShift_seven_four` (`A_11`) with `GeminiRecoverAtlasSix.atlas_six_eq` to prove
   unconditionally for any two limit ordinals `o, o'` and any two unrelated strong movers
   `z : Self ho`, `z' : Self ho'` that `BandAtlas z 10 6 = BandAtlas z' 10 6`, every stage-10
   separating point satisfies `x < γ_z(6)`, and every stage-10 two-point equality-and-band
   signature at `x ≥ γ_z(6)` transfers into `EqBandAtlas z' 10`, together with the conditional
   stage-11 `[γ 7, o)` reduction from `blockShift_eight_four`.
-/

set_option maxHeartbeats 4000000
set_option maxRecDepth 4096

namespace LogicUnity.CrossRepo.GeminiRecoverScalingEmbedFourExact

open LogicUnity.TrackA ZFSet Ordinal Order Function Proofs.III25
open LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages
open LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy
open Horizon LaverFBridge AppRibbonCopy RealizeQiSource RealizeAbstractTables AppDyadicCritical
open RealizeAbstractRestriction DotRecoverFullOrbitAtlas GeminiRecoverAtlasBridge
open GeminiRecoverTwoPoints
open GeminiRecoverScalingEmbedLift
open scoped Classical

universe u v

/-! ## Section 1. Universal Scaling-Embedding & Forbidden-Band Laws -/

section UniversalLaws

theorem scalingEmbed_comp {m r s : ℕ}
    (h1 : ScalingEmbed m r) (h2 : ScalingEmbed (m + r) s) :
    ScalingEmbed m (r + s) := by
  intro a b ha haM hb hbM
  have hpow : 2 ^ (m + (r + s)) = 2 ^ ((m + r) + s) := by ring_nf
  have hpow_rs : 2 ^ (r + s) = 2 ^ r * 2 ^ s := pow_add 2 r s
  have ha_mr : a * 2 ^ r ≤ 2 ^ (m + r) := by
    rw [pow_add]; exact Nat.mul_le_mul_right _ haM
  have hb_mr : b * 2 ^ r ≤ 2 ^ (m + r) := by
    rw [pow_add]; exact Nat.mul_le_mul_right _ hbM
  rw [hpow, hpow_rs, ← Nat.mul_assoc, ← Nat.mul_assoc]
  rw [h2 (a * 2 ^ r) (b * 2 ^ r) (Nat.mul_pos ha (Nat.two_pow_pos r)) ha_mr
    (Nat.mul_pos hb (Nat.two_pow_pos r)) hb_mr]
  rw [h1 a b ha haM hb hbM]
  ring

theorem positiveResidue_mul {M d x : ℕ} (hM : 0 < M) (hd : 0 < d) (hx : 0 < x) :
    PositiveResidue (M * d) (x * d) = PositiveResidue M x * d := by
  have hmod : (x - 1) % M * d + (d - 1) = (x * d - 1) % (M * d) := by
    set q := (x - 1) / M
    set r := (x - 1) % M
    have hr : r < M := Nat.mod_lt (x - 1) hM
    have hdiv : x - 1 = M * q + r := (Nat.div_add_mod (x - 1) M).symm
    have hxd : x * d - 1 = (M * d) * q + (r * d + (d - 1)) := by
      have hx1 : x = (x - 1) + 1 := by omega
      have h1 : x * d = (M * q + r) * d + d := by
        calc x * d = ((x - 1) + 1) * d := by rw [← hx1]
          _ = (M * q + r + 1) * d := by rw [hdiv]
          _ = (M * q + r) * d + d := by ring
      have h2 : (M * q + r) * d = (M * d) * q + r * d := by ring
      omega
    have hrem_lt : r * d + (d - 1) < M * d := by
      have h1 : (r + 1) * d ≤ M * d := Nat.mul_le_mul_right d (by omega)
      have h2 : (r + 1) * d = r * d + d := by ring
      omega
    rw [hxd, Nat.mul_add_mod, Nat.mod_eq_of_lt hrem_lt]
  unfold PositiveResidue
  have h1 : ((x - 1) % M + 1) * d = (x - 1) % M * d + (d - 1) + 1 := by
    have h2 : ((x - 1) % M + 1) * d = (x - 1) % M * d + d := by ring
    omega
  rw [h1, hmod]

theorem scalingEmbed_mono_left {m m' r : ℕ} (hle : m' ≤ m) (hE : ScalingEmbed m r) :
    ScalingEmbed m' r := by
  intro a b ha haM hb hbM
  have hle_mr : m' + r ≤ m + r := Nat.add_le_add_right hle r
  have haM' : a ≤ 2 ^ m := le_trans haM (pow_le_pow_right₀ (by decide) hle)
  have hbM' : b ≤ 2 ^ m := le_trans hbM (pow_le_pow_right₀ (by decide) hle)
  have had_le : a * 2 ^ r ≤ 2 ^ (m' + r) := by
    rw [pow_add]; exact Nat.mul_le_mul_right _ haM
  have hbd_le : b * 2 ^ r ≤ 2 ^ (m' + r) := by
    rw [pow_add]; exact Nat.mul_le_mul_right _ hbM
  have had_le_m : a * 2 ^ r ≤ 2 ^ (m + r) :=
    le_trans had_le (pow_le_pow_right₀ (by decide) hle_mr)
  have hbd_le_m : b * 2 ^ r ≤ 2 ^ (m + r) :=
    le_trans hbd_le (pow_le_pow_right₀ (by decide) hle_mr)
  have hproj := value_proj_le hle_mr (Nat.mul_pos ha (Nat.two_pow_pos r)) had_le_m
    (Nat.mul_pos hb (Nat.two_pow_pos r)) hbd_le_m
  rw [positiveResidue_identity (Nat.mul_pos ha (Nat.two_pow_pos r)) had_le,
      positiveResidue_identity (Nat.mul_pos hb (Nat.two_pow_pos r)) hbd_le] at hproj
  rw [← hproj, hE a b ha haM' hb hbM', pow_add, Nat.mul_comm (2 ^ r),
      positiveResidue_mul (Nat.two_pow_pos m') (Nat.two_pow_pos r)
        (value_range ha haM' hb hbM').1,
      Nat.mul_comm _ (2 ^ r)]
  have hproj_m := value_proj_le hle ha haM' hb hbM'
  rw [positiveResidue_identity ha haM, positiveResidue_identity hb hbM] at hproj_m
  rw [hproj_m]

theorem value_eq_of_lt_half_proj {n a b v : ℕ}
    (ha : 0 < a) (haN : a ≤ 2 ^ (n - 1)) (hb : 0 < b) (hbN : b ≤ 2 ^ (n - 1))
    (hproj : value (2 ^ (n - 1)) a b = v) (hlt : value (2 ^ n) a b ≤ 2 ^ (n - 1)) :
    value (2 ^ n) a b = v := by
  have hle : n - 1 ≤ n := Nat.sub_le n 1
  have ha_n : a ≤ 2 ^ n := le_trans haN (pow_le_pow_right₀ (by decide) hle)
  have hb_n : b ≤ 2 ^ n := le_trans hbN (pow_le_pow_right₀ (by decide) hle)
  have hp := value_proj_le hle ha ha_n hb hb_n
  rw [positiveResidue_identity ha haN, positiveResidue_identity hb hbN, hproj] at hp
  have hv_pos := (value_range ha ha_n hb hb_n).1
  rw [positiveResidue_identity hv_pos hlt] at hp
  exact hp

theorem hit_of_prev_hit_and_gt_half {n a k b : ℕ} (hn : 1 ≤ n) (hk : k ≤ n - 1)
    (ha : 0 < a) (ha_lt : a < 2 ^ (n - 1))
    (hprev : value (2 ^ (n - 1)) a (2 ^ k) = 2 ^ (n - 1))
    (hb1 : 0 < b) (hb_le : b ≤ 2 ^ k) (hgt : 2 ^ (n - 1) < value (2 ^ n) a b) :
    value (2 ^ n) a (2 ^ k) = 2 ^ n := by
  have hle : n - 1 ≤ n := Nat.sub_le n 1
  have ha_n : a < 2 ^ n := lt_of_lt_of_le ha_lt (pow_le_pow_right₀ (by decide) hle)
  have h2k_pos : 0 < 2 ^ k := Nat.two_pow_pos k
  have h2k_le1 : 2 ^ k ≤ 2 ^ (n - 1) := pow_le_pow_right₀ (by decide) hk
  have h2k_le : 2 ^ k ≤ 2 ^ n := le_trans h2k_le1 (pow_le_pow_right₀ (by decide) hle)
  obtain ⟨p, hp⟩ := firstHit_any_row (N := 2 ^ n) ha ha_n.le
  obtain ⟨t, _, rfl⟩ := firstHit_eq_two_pow ha ha_n.le hp
  have hpow : 2 ^ n = 2 ^ (n - 1) + 2 ^ (n - 1) := by
    conv_lhs => rw [show n = (n - 1) + 1 by omega, pow_succ, Nat.mul_two]
  have hproj := value_proj_le hle ha ha_n.le h2k_pos h2k_le
  rw [positiveResidue_identity ha ha_lt.le, positiveResidue_identity h2k_pos h2k_le1, hprev] at hproj
  have hv_rng := value_range ha ha_n.le h2k_pos h2k_le
  have hcases : value (2 ^ n) a (2 ^ k) = 2 ^ (n - 1) ∨ value (2 ^ n) a (2 ^ k) = 2 ^ n := by
    unfold PositiveResidue at hproj
    have hpos1 : 0 < 2 ^ (n - 1) := Nat.two_pow_pos (n - 1)
    by_cases hle1 : value (2 ^ n) a (2 ^ k) ≤ 2 ^ (n - 1)
    · left
      rw [Nat.mod_eq_of_lt (by omega)] at hproj; omega
    · right
      have hsub : value (2 ^ n) a (2 ^ k) - 1 =
          (value (2 ^ n) a (2 ^ k) - 2 ^ (n - 1) - 1) + 2 ^ (n - 1) := by omega
      rw [hsub, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at hproj; omega
  rcases hcases with hhalf | htop
  · exfalso
    have hlt_p : 2 ^ k < 2 ^ t := by
      by_contra hge
      push Not at hge
      have hdvd : 2 ^ t ∣ 2 ^ k := pow_dvd_pow 2 (by
        by_contra hgt_t; push Not at hgt_t
        have := Nat.pow_lt_pow_right (by decide : 1 < 2) hgt_t; omega)
      have hhit := (hit_iff_dvd ha ha_n.le hp h2k_pos h2k_le).mpr hdvd
      omega
    rcases eq_or_lt_of_le hb_le with rfl | hb_lt
    · omega
    · have hmono := value_strictMono_of_firstHit ha ha_n hp hb1 hb_lt (le_of_lt hlt_p)
      omega
  · exact htop

theorem hit_pow_of_le {n a k k' : ℕ} (hk : k ≤ k') (hk' : k' ≤ n)
    (ha : 0 < a) (haN : a ≤ 2 ^ n)
    (hhit : value (2 ^ n) a (2 ^ k) = 2 ^ n) :
    value (2 ^ n) a (2 ^ k') = 2 ^ n := by
  obtain ⟨p, hp⟩ := firstHit_any_row (N := 2 ^ n) ha haN
  have hdvd : p ∣ 2 ^ k :=
    (hit_iff_dvd ha haN hp (Nat.two_pow_pos k)
      (pow_le_pow_right₀ (by decide) (le_trans hk hk'))).mp hhit
  exact (hit_iff_dvd ha haN hp (Nat.two_pow_pos k')
    (pow_le_pow_right₀ (by decide) hk')).mpr (dvd_trans hdvd (pow_dvd_pow 2 hk))

theorem value_mod_of_hit {n a k b : ℕ} (hk : k ≤ n)
    (ha : 0 < a) (haN : a < 2 ^ n) (hb : 0 < b) (hbN : b ≤ 2 ^ n)
    (hhit : value (2 ^ n) a (2 ^ k) = 2 ^ n) :
    value (2 ^ n) a b = value (2 ^ n) a ((b - 1) % 2 ^ k + 1) := by
  have h2k_pos : 0 < 2 ^ k := Nat.two_pow_pos k
  have h2k_le : 2 ^ k ≤ 2 ^ n := pow_le_pow_right₀ (by decide) hk
  have hr_pos : 0 < (b - 1) % 2 ^ k + 1 := Nat.succ_pos _
  have hr_le : (b - 1) % 2 ^ k + 1 ≤ 2 ^ n := by
    have := Nat.mod_lt (b - 1) h2k_pos; omega
  have hmod : b % 2 ^ k = ((b - 1) % 2 ^ k + 1) % 2 ^ k := by
    have hb1 : b = (b - 1) + 1 := by omega
    conv_lhs => rw [hb1]
    rw [Nat.add_mod, Nat.mod_mod]
    conv_rhs => rw [Nat.add_mod]
  exact value_eq_of_mod_hit ha haN hk hhit hb hbN hr_pos hr_le hmod

theorem linear_prefix_of_interval_dvd {n A L : ℕ}
    (hA : 0 < A) (hL : 0 < L) (hAL : A + L ≤ 2 ^ n)
    (hstep : ∀ c, A < c → c < A + L →
      ∃ p, 0 < p ∧ p ≤ 2 ^ n ∧ p ∣ A ∧ value (2 ^ n) c p = 2 ^ n) :
    ∀ k, 1 ≤ k → k ≤ L → value (2 ^ n) A k = A + k := by
  intro k hk1 hkL
  induction k with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero =>
      rw [(value_source (2 ^ n)).first hA (by omega)]
    | succ k =>
      have hk_pos : 0 < k + 1 := Nat.succ_pos k
      have hk_lt_N : k + 1 < 2 ^ n := by omega
      rw [(value_source (2 ^ n)).next hA (by omega) hk_pos hk_lt_N]
      rw [ih (by omega) (by omega)]
      set c := A + (k + 1)
      have hc1 : A < c := by omega
      have hc2 : c < A + L := by omega
      obtain ⟨p, hp_pos, hp_le, ⟨q, hAq⟩, hhit⟩ := hstep c hc1 hc2
      obtain ⟨p₀, hp₀⟩ := firstHit_any_row (N := 2 ^ n) (by omega : 0 < c) (by omega)
      have hp₀_dvd_p : p₀ ∣ p := (hit_iff_dvd (by omega) (by omega) hp₀ hp_pos hp_le).mp hhit
      obtain ⟨m, hm⟩ := hp₀_dvd_p
      have hA_eq : A + 1 = 1 + (m * q) * p₀ := by rw [hAq, hm]; ring
      have hval := value_add_mul_period (n := n) (a := c) (p := p₀) (k := m * q) (b := 1)
        (by omega) (by omega) hp₀ Nat.one_pos (by omega)
      rw [← hA_eq] at hval
      rw [hval, (value_source (2 ^ n)).first (by omega) (by omega)]
      omega

/-- **Universal Forbidden-Band Law**:
    If a barrier row `B < 2^(n-1)` satisfies `value (2^n) B u > 2^(n-1)` for every `lo < u ≤ B`,
    then no row `c ∈ [lo, B)` ever takes any value in `(B, 2^(n-1)]` in `A_n`:
    `B < value (2^n) c u → 2^(n-1) < value (2^n) c u`. -/
theorem forbidden_band_universal {n lo B : ℕ} (hn : 1 ≤ n)
    (hlo : 0 < lo) (hloB : lo < B) (hB_half : B < 2 ^ (n - 1))
    (hB : ∀ u, lo < u → u ≤ B → 2 ^ (n - 1) < value (2 ^ n) B u) :
    ∀ c, lo ≤ c → c < B → ∀ u, 0 < u → u ≤ 2 ^ n →
      B < value (2 ^ n) c u → 2 ^ (n - 1) < value (2 ^ n) c u := by
  have hpow : 2 ^ n = 2 * 2 ^ (n - 1) := by
    conv_lhs => rw [show n = (n - 1) + 1 by omega, pow_succ, Nat.mul_comm]
  have hmain : ∀ d c, B - c = d → lo ≤ c → c < B →
      ∀ u, 0 < u → u ≤ 2 ^ n → B < value (2 ^ n) c u → 2 ^ (n - 1) < value (2 ^ n) c u := by
    intro d
    induction d using Nat.strong_induction_on with
    | h d ih =>
      intro c hd hlo_c hc_B u hu hu_le hgtB
      obtain ⟨p, hfh⟩ := firstHit_any_row (N := 2 ^ n) (by omega : 0 < c) (by omega)
      have hp_pos : 0 < p := hfh.1
      have hp_le : p ≤ 2 ^ n := hfh.2.1
      set u' := PositiveResidue p u
      have hu'_pos : 0 < u' := positiveResidue_pos p u
      have hu'_le : u' ≤ p := positiveResidue_le hp_pos u
      have hval_u' : value (2 ^ n) c u = value (2 ^ n) c u' := by
        have harg : u = u' + ((u - 1) / p) * p := by
          dsimp only [u']; unfold PositiveResidue
          have hdiv := Nat.div_add_mod (u - 1) p
          have hmul : (u - 1) / p * p = p * ((u - 1) / p) := Nat.mul_comm _ _
          omega
        conv_lhs => rw [harg]
        exact value_add_mul_period (by omega) (by omega) hfh hu'_pos (by omega)
      rw [hval_u'] at hgtB ⊢
      rcases eq_or_lt_of_le hu'_le with heq | hu'_lt
      · rw [heq, hfh.2.2.1]; omega
      · have hex : ∃ j, 0 < j ∧ j < u' ∧ value (2 ^ n) c j ≤ B ∧ B < value (2 ^ n) c (j + 1) := by
          have hstep : ∀ k, 0 < k → k ≤ u' → B < value (2 ^ n) c k →
              ∃ j, 0 < j ∧ j < k ∧ value (2 ^ n) c j ≤ B ∧ B < value (2 ^ n) c (j + 1) := by
            intro k
            induction k with
            | zero => omega
            | succ k ihk =>
              intro _ hk_le hk_gt
              cases k with
              | zero =>
                rw [(value_source (2 ^ n)).first (by omega) (by omega)] at hk_gt
                omega
              | succ k =>
                by_cases hprev : B < value (2 ^ n) c (k + 1)
                · obtain ⟨j, hj1, hj2, hj3, hj4⟩ := ihk (by omega) (by omega) hprev
                  exact ⟨j, hj1, by omega, hj3, hj4⟩
                · exact ⟨k + 1, by omega, by omega, by omega, hk_gt⟩
          exact hstep u' hu'_pos le_rfl hgtB
        obtain ⟨j, hj_pos, hj_lt, hv_leB, hv_next_gt⟩ := hex
        set v := value (2 ^ n) c j
        have hv_ge : c + 1 ≤ v := by
          rcases eq_or_lt_of_le hj_pos with rfl | hj1
          · simp only [v]; rw [(value_source (2 ^ n)).first (by omega) (by omega)]
          · have h1 := value_strictMono_of_firstHit (by omega) (by omega) hfh
              (by omega : 0 < 1) hj1 (by omega)
            rw [(value_source (2 ^ n)).first (by omega) (by omega)] at h1
            omega
        have hnext_eq : value (2 ^ n) c (j + 1) = value (2 ^ n) v (c + 1) :=
          (value_source (2 ^ n)).next (by omega) (by omega) hj_pos (by omega)
        rw [hnext_eq] at hv_next_gt
        have hgt_half : 2 ^ (n - 1) < value (2 ^ n) c (j + 1) := by
          rw [hnext_eq]
          rcases eq_or_lt_of_le hv_leB with rfl | hv_ltB
          · exact hB (c + 1) (by omega) (by omega)
          · exact ih (B - v) (by omega) v rfl (by omega) hv_ltB (c + 1) (by omega) (by omega) hv_next_gt
        rcases eq_or_lt_of_le (show j + 1 ≤ u' by omega) with hEq | hLt
        · rw [← hEq]; exact hgt_half
        · exact lt_trans hgt_half
            (value_strictMono_of_firstHit (by omega) (by omega) hfh (by omega) hLt hu'_lt)
  intro c h1 h2 u hu1 hu2 hgt
  exact hmain (B - c) c rfl h1 h2 u hu1 hu2 hgt

theorem forbidden_band_hit {n lo B c k : ℕ} (hn : 1 ≤ n) (hk : k ≤ n - 1)
    (hlo : 0 < lo) (hloB : lo < B) (hB_half : B < 2 ^ (n - 1))
    (hB : ∀ u, lo < u → u ≤ B → 2 ^ (n - 1) < value (2 ^ n) B u)
    (hlo_c : lo ≤ c) (hc_B : c < B)
    (hprev : value (2 ^ (n - 1)) c (2 ^ k) = 2 ^ (n - 1)) :
    value (2 ^ n) c (2 ^ k) = 2 ^ n := by
  have hpow : 2 ^ n = 2 * 2 ^ (n - 1) := by
    conv_lhs => rw [show n = (n - 1) + 1 by omega, pow_succ, Nat.mul_comm]
  have h2k_pos : 0 < 2 ^ k := Nat.two_pow_pos k
  have h2k_le_prev : 2 ^ k ≤ 2 ^ (n - 1) := pow_le_pow_right₀ (by decide) hk
  have h2k_le : 2 ^ k ≤ 2 ^ n := by omega
  obtain ⟨hv_pos, hv_le, _⟩ := value_range (by omega : 0 < c) (by omega) h2k_pos h2k_le
  have hc_pos : 0 < c := by omega
  have hc_le_prev : c ≤ 2 ^ (n - 1) := by omega
  have hproj := value_proj_le (show n - 1 ≤ n by omega) hc_pos (by omega) h2k_pos h2k_le
  rw [positiveResidue_identity hc_pos hc_le_prev,
      positiveResidue_identity h2k_pos h2k_le_prev, hprev] at hproj
  have hv_ge : 2 ^ (n - 1) ≤ value (2 ^ n) c (2 ^ k) := by
    by_contra hlt
    have hlt' : value (2 ^ n) c (2 ^ k) < 2 ^ (n - 1) := by omega
    rw [positiveResidue_identity hv_pos hlt'.le] at hproj
    omega
  have hv_gt : 2 ^ (n - 1) < value (2 ^ n) c (2 ^ k) :=
    forbidden_band_universal hn hlo hloB hB_half hB c hlo_c hc_B (2 ^ k) h2k_pos h2k_le (by omega)
  have hmod_eq : PositiveResidue (2 ^ (n - 1)) (value (2 ^ n) c (2 ^ k)) =
      value (2 ^ n) c (2 ^ k) - 2 ^ (n - 1) := by
    unfold PositiveResidue
    have hsub : value (2 ^ n) c (2 ^ k) - 1 =
        (value (2 ^ n) c (2 ^ k) - 2 ^ (n - 1) - 1) + 2 ^ (n - 1) := by omega
    rw [hsub, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    omega
  rw [hmod_eq] at hproj
  omega

/-- From a forbidden band `[16 * b_lo, 16 * b_hi)` and `value (2^(n-1)) c 16 = 2^(n-1)`
    on non-multiples of 16, every `a ∈ [b_lo, b_hi)` satisfies `value (2^n) (a * 16) 16 = (a + 1) * 16`. -/
theorem blockShift_of_forbidden_band_sixteen {n b_lo b_hi : ℕ} (hn : 5 ≤ n)
    (hlo : 0 < b_lo) (hlohi : b_lo < b_hi) (hhi_half : b_hi * 16 < 2 ^ (n - 1))
    (hB : ∀ u, b_lo * 16 < u → u ≤ b_hi * 16 → 2 ^ (n - 1) < value (2 ^ n) (b_hi * 16) u)
    (hprev : ∀ c, b_lo * 16 ≤ c → c < b_hi * 16 → ¬ 16 ∣ c →
      value (2 ^ (n - 1)) c 16 = 2 ^ (n - 1)) :
    (∀ c, b_lo * 16 ≤ c → c < b_hi * 16 → ¬ 16 ∣ c → value (2 ^ n) c 16 = 2 ^ n) ∧
    (∀ a, b_lo ≤ a → a < b_hi → value (2 ^ n) (a * 16) 16 = (a + 1) * 16) := by
  have hhit : ∀ c, b_lo * 16 ≤ c → c < b_hi * 16 → ¬ 16 ∣ c → value (2 ^ n) c 16 = 2 ^ n := by
    intro c hc1 hc2 hnd
    exact forbidden_band_hit (n := n) (lo := b_lo * 16) (B := b_hi * 16) (c := c) (k := 4)
      (by omega) (by omega) (by omega) (by omega) hhi_half hB hc1 hc2 (hprev c hc1 hc2 hnd)
  refine ⟨hhit, ?_⟩
  intro a ha1 ha2
  have hpow : 2 ^ n = 2 * 2 ^ (n - 1) := by
    conv_lhs => rw [show n = (n - 1) + 1 by omega, pow_succ, Nat.mul_comm]
  have hlin := linear_prefix_of_interval_dvd (n := n) (A := a * 16) (L := 16)
    (by omega) (by omega) (by omega) (fun c hc1 hc2 => by
      refine ⟨16, by omega, by omega, ⟨a, by omega⟩, hhit c (by omega) (by omega) (by omega)⟩)
  have h16 := hlin 16 (by omega) le_rfl
  omega

end UniversalLaws

/-! ## Section 2. Lightweight Pure-Kernel Verification of `a10Lookup` on `[16, 1024]` -/

section A10Bridge

open GeminiRecoverFifthBandNine (a10Lookup allRange allRange_spec)

private def findPer10 (a : ℕ) : ℕ :=
  if a10Lookup a 1 == 1024 then 1
  else if a10Lookup a 2 == 1024 then 2
  else if a10Lookup a 4 == 1024 then 4
  else if a10Lookup a 8 == 1024 then 8
  else if a10Lookup a 16 == 1024 then 16
  else if a10Lookup a 32 == 1024 then 32
  else if a10Lookup a 64 == 1024 then 64
  else if a10Lookup a 128 == 1024 then 128
  else if a10Lookup a 256 == 1024 then 256
  else if a10Lookup a 512 == 1024 then 512
  else 1024

private def a10Wrap (a b : ℕ) : ℕ :=
  if a == 1024 then b
  else a10Lookup a ((b - 1) % findPer10 a + 1)

private def checkA10Row (a : ℕ) : Bool :=
  let p := findPer10 a
  decide (0 < p ∧ p ≤ 1024) &&
  (a10Lookup a 1 == a + 1) &&
  (a10Lookup a p == 1024) &&
  allRange 1 (p - 1) (fun b =>
    let v := a10Lookup a b
    decide (a < v ∧ v < 1024) && (a10Lookup a (b + 1) == a10Wrap v (a + 1)))

private theorem checkA10Row_spec {a : ℕ} (ha : 0 < a) (haN : a < 1024)
    (hchk : checkA10Row a = true)
    (hgt : ∀ a', a < a' → a' ≤ 1024 → ∀ b, 0 < b → b ≤ 1024 → a10Wrap a' b = value 1024 a' b) :
    ∀ b, 0 < b → b ≤ 1024 → a10Wrap a b = value 1024 a b := by
  simp only [checkA10Row, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hchk
  rcases hchk with ⟨⟨⟨⟨hp_pos, hp_le⟩, h1⟩, hp_top⟩, hstep⟩
  set p := findPer10 a
  have hprefix : ∀ b, 1 ≤ b → b ≤ p → a10Lookup a b = value 1024 a b := by
    intro b hb1 hbp
    induction b with
    | zero => omega
    | succ b ih =>
      cases b with
      | zero =>
        rw [h1, (value_source 1024).first ha haN]
      | succ b =>
        have hst := allRange_spec hstep (b + 1) (by omega) (by omega)
        simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hst
        have hih := ih (by omega) (by omega)
        rw [hst.2, hgt _ hst.1.1 hst.1.2.le (a + 1) (by omega) (by omega), hih]
        exact ((value_source 1024).next ha haN (by omega) (by omega)).symm
  have hval_p : value 1024 a p = 1024 := by
    rw [← hprefix p hp_pos le_rfl]; exact hp_top
  have hlt_p : ∀ b, 0 < b → b < p → value 1024 a b < 1024 := by
    intro b hb1 hbp
    rw [← hprefix b hb1 (le_of_lt hbp)]
    have hst := allRange_spec hstep b hb1 (by omega)
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hst
    exact hst.1.2
  have hfh : FirstHit 1024 a p := ⟨hp_pos, hp_le, hval_p, hlt_p⟩
  intro b hb1 hbN
  have hne : (a == 1024) = false := beq_false_of_ne (by omega)
  simp only [a10Wrap, hne, Bool.false_eq_true, ↓reduceIte]
  have hr_pos : 0 < (b - 1) % p + 1 := Nat.succ_pos _
  have hr_le : (b - 1) % p + 1 ≤ p := by have := Nat.mod_lt (b - 1) hp_pos; omega
  rw [hprefix _ hr_pos hr_le]
  have hdiv : b = ((b - 1) % p + 1) + ((b - 1) / p) * p := by
    have h1 := Nat.div_add_mod (b - 1) p
    have h2 : p * ((b - 1) / p) = ((b - 1) / p) * p := Nat.mul_comm _ _
    omega
  conv_rhs => rw [hdiv]
  exact (value_add_mul_period (n := 10) ha haN hfh hr_pos (by omega)).symm

private theorem a10_chk_1  : allRange 16  64 checkA10Row = true := by decide
private theorem a10_chk_2  : allRange 80  64 checkA10Row = true := by decide
private theorem a10_chk_3  : allRange 144 64 checkA10Row = true := by decide
private theorem a10_chk_4  : allRange 208 64 checkA10Row = true := by decide
private theorem a10_chk_5  : allRange 272 64 checkA10Row = true := by decide
private theorem a10_chk_6  : allRange 336 64 checkA10Row = true := by decide
private theorem a10_chk_7  : allRange 400 64 checkA10Row = true := by decide
private theorem a10_chk_8  : allRange 464 64 checkA10Row = true := by decide
private theorem a10_chk_9  : allRange 528 64 checkA10Row = true := by decide
private theorem a10_chk_10 : allRange 592 64 checkA10Row = true := by decide
private theorem a10_chk_11 : allRange 656 64 checkA10Row = true := by decide
private theorem a10_chk_12 : allRange 720 64 checkA10Row = true := by decide
private theorem a10_chk_13 : allRange 784 64 checkA10Row = true := by decide
private theorem a10_chk_14 : allRange 848 64 checkA10Row = true := by decide
private theorem a10_chk_15 : allRange 912 64 checkA10Row = true := by decide
private theorem a10_chk_16 : allRange 976 48 checkA10Row = true := by decide

private theorem checkA10Row_all {a : ℕ} (ha1 : 16 ≤ a) (ha2 : a < 1024) :
    checkA10Row a = true := by
  by_cases h1 : a < 80
  · exact allRange_spec a10_chk_1 a ha1 h1
  · by_cases h2 : a < 144
    · exact allRange_spec a10_chk_2 a (by omega) h2
    · by_cases h3 : a < 208
      · exact allRange_spec a10_chk_3 a (by omega) h3
      · by_cases h4 : a < 272
        · exact allRange_spec a10_chk_4 a (by omega) h4
        · by_cases h5 : a < 336
          · exact allRange_spec a10_chk_5 a (by omega) h5
          · by_cases h6 : a < 400
            · exact allRange_spec a10_chk_6 a (by omega) h6
            · by_cases h7 : a < 464
              · exact allRange_spec a10_chk_7 a (by omega) h7
              · by_cases h8 : a < 528
                · exact allRange_spec a10_chk_8 a (by omega) h8
                · by_cases h9 : a < 592
                  · exact allRange_spec a10_chk_9 a (by omega) h9
                  · by_cases h10 : a < 656
                    · exact allRange_spec a10_chk_10 a (by omega) h10
                    · by_cases h11 : a < 720
                      · exact allRange_spec a10_chk_11 a (by omega) h11
                      · by_cases h12 : a < 784
                        · exact allRange_spec a10_chk_12 a (by omega) h12
                        · by_cases h13 : a < 848
                          · exact allRange_spec a10_chk_13 a (by omega) h13
                          · by_cases h14 : a < 912
                            · exact allRange_spec a10_chk_14 a (by omega) h14
                            · by_cases h15 : a < 976
                              · exact allRange_spec a10_chk_15 a (by omega) h15
                              · exact allRange_spec a10_chk_16 a (by omega) ha2

private theorem a10Wrap_eq_value :
    ∀ a, 16 ≤ a → a ≤ 1024 → ∀ b, 0 < b → b ≤ 1024 →
      a10Wrap a b = value (2 ^ 10) a b := by
  have hmain : ∀ d a, 1024 - a = d → 16 ≤ a → a ≤ 1024 →
      ∀ b, 0 < b → b ≤ 1024 → a10Wrap a b = value 1024 a b := by
    intro d
    induction d using Nat.strong_induction_on with
    | h d ih =>
      intro a hd ha1 ha2
      rcases eq_or_lt_of_le ha2 with rfl | ha_lt
      · intro b hb1 hbN
        simp only [a10Wrap, beq_self_eq_true, ↓reduceIte]
        exact ((value_source 1024).top hb1 hbN).symm
      · exact checkA10Row_spec (by omega) ha_lt (checkA10Row_all ha1 ha_lt)
          (fun a' ha'1 ha'2 => ih (1024 - a') (by omega) a' rfl (by omega) ha'2)
  intro a ha1 ha2 b hb1 hbN
  exact hmain (1024 - a) a rfl ha1 ha2 b hb1 hbN

private theorem a10_nonmul16_hit16_band :
    allRange 48 192 (fun c => (c % 16 == 0) || (a10Wrap c 16 == 1024)) = true := by decide

private theorem value10_nonmul16_hit16_band {c : ℕ} (hc1 : 48 ≤ c) (hc2 : c < 240) (hnd : ¬ 16 ∣ c) :
    value (2 ^ 10) c 16 = 2 ^ 10 := by
  have h := allRange_spec a10_nonmul16_hit16_band c hc1 (by omega)
  have hmod : (c % 16 == 0) = false := beq_false_of_ne (by omega)
  simp only [hmod, Bool.false_or, beq_iff_eq] at h
  rw [← a10Wrap_eq_value c (by omega) (by omega) 16 (by omega) (by omega)]
  exact h

private theorem a10_interval_hit4_240 :
    allRange 241 15 (fun c =>
      (c == 241) || (c == 242) || (c == 243) || (c == 244) ||
      (c == 248) || (c == 252) || (c == 255) || (a10Wrap c 4 == 1024)) = true := by decide

private theorem a10_interval_hit4_32 :
    allRange 33 15 (fun c =>
      (c == 33) || (c == 34) || (c == 35) || (c == 36) ||
      (c == 40) || (c == 44) || (c == 47) || (a10Wrap c 4 == 1024)) = true := by decide

private theorem a10_interval_hit4_16 :
    allRange 17 15 (fun c =>
      (c == 17) || (c == 18) || (c == 19) || (c == 20) ||
      (c == 24) || (c == 28) || (c == 31) || (a10Wrap c 4 == 1024)) = true := by decide

private theorem a10_sub_bands_hit8 :
    allRange 497 15 (fun c => (c == 500) || (c == 504) || (a10Wrap c 8 == 1024)) = true ∧
    allRange 753 15 (fun c => (c == 756) || (c == 760) || (a10Wrap c 8 == 1024)) = true ∧
    allRange 1009 15 (fun c => a10Wrap c 8 == 1024) = true ∧
    allRange 257 767 (fun c => (c % 16 == 0) || (a10Wrap c 32 == 1024)) = true := by decide

private theorem a10_upper_hit16 :
    allRange 816 192 (fun c => (c % 16 == 0) || (a10Wrap c 16 == 1024)) = true := by decide

private theorem a10_880_944_hit8 :
    allRange 881 15 (fun c => (c == 884) || (c == 888) || (c == 892) || (a10Wrap c 8 == 1024)) = true ∧
    allRange 945 15 (fun c => (c == 948) || (c == 952) || (c == 956) || (a10Wrap c 8 == 1024)) = true ∧
    allRange 817 15 (fun c => (c == 819) || (c == 820) || (c == 824) || (c == 828) || (a10Wrap c 8 == 1024)) = true := by decide

private theorem value10_of_a10Wrap {a b v : ℕ} (ha1 : 16 ≤ a) (ha2 : a ≤ 1024)
    (hb1 : 0 < b) (hb2 : b ≤ 1024) (h : a10Wrap a b = v) : value (2 ^ 10) a b = v := by
  rw [← a10Wrap_eq_value a ha1 ha2 b hb1 hb2]; exact h

private theorem hit16_of_a10_hit4 {n a : ℕ} (hn : n = 11 ∨ n = 12)
    (ha : 0 < a) (ha10 : a < 2 ^ 10) (h4 : value (2 ^ 10) a 4 = 2 ^ 10) :
    value (2 ^ n) a 16 = 2 ^ n := by
  have h11_8 : value (2 ^ 11) a 8 = 2 ^ 11 :=
    hit_next_double (n := 10) (a := a) (r := 2) ha ha10.le (by omega) h4
  rcases hn with rfl | rfl
  · exact hit_pow_of_le (k := 3) (k' := 4) (by omega) (by omega) ha (by omega) h11_8
  · exact hit_next_double (n := 11) (a := a) (r := 3) ha (by omega) (by omega) h11_8

private theorem hit4_of_a10_hit2 {a : ℕ} (ha : 0 < a) (ha10 : a < 2 ^ 10)
    (h2 : value (2 ^ 10) a 2 = 2 ^ 10) : value (2 ^ 11) a 4 = 2 ^ 11 :=
  hit_next_double (n := 10) (a := a) (r := 1) ha ha10.le (by omega) h2

end A10Bridge

/-! ## Section 3. Stage 11 (`ScalingEmbed 7 4`) -/

section StageEleven

open GeminiRecoverFifthBandNine (allRange_spec)

/-- Universal helper for `M = 2^(n - 1) - 2^j` (`4 ≤ j ≤ n - 2`, `n ≥ 6`):
    given `value (2^(n-1)) x 4 = 2^(n-1)` on `(M - 12, M) \ {M - 4, M - 8}` and
    `M - 4, M - 8, M - 12` hitting `2^(n-1)` at `8, 16, 16`, all three hit `2^n` at `16`. -/
private theorem hit16_sub_eight_twelve {n M j : ℕ} (hn : 6 ≤ n) (hj1 : 4 ≤ j) (hj2 : j ≤ n - 2)
    (hM : M = 2 ^ (n - 1) - 2 ^ j)
    (hprev_in : ∀ x, M - 12 < x → x < M → x ≠ M - 4 → x ≠ M - 8 →
      value (2 ^ (n - 1)) x 4 = 2 ^ (n - 1))
    (hprev8 : value (2 ^ (n - 1)) (M - 8) 16 = 2 ^ (n - 1))
    (hprev12 : value (2 ^ (n - 1)) (M - 12) 16 = 2 ^ (n - 1))
    (hprev4 : value (2 ^ (n - 1)) (M - 4) 8 = 2 ^ (n - 1)) :
    value (2 ^ n) (M - 4) 16 = 2 ^ n ∧
    value (2 ^ n) (M - 8) 16 = 2 ^ n ∧
    value (2 ^ n) (M - 12) 16 = 2 ^ n := by
  have hpow : 2 ^ n = 2 * 2 ^ (n - 1) := by
    conv_lhs => rw [show n = (n - 1) + 1 by omega, pow_succ, Nat.mul_comm]
  have h2j_le : 2 ^ j ≤ 2 ^ (n - 2) := pow_le_pow_right₀ (by decide) hj2
  have h2j_ge16 : 16 ≤ 2 ^ j := by
    calc 16 = 2 ^ 4 := by norm_num
      _ ≤ 2 ^ j := pow_le_pow_right₀ (by decide) hj1
  have hhalf_eq : 2 ^ (n - 1) = 2 * 2 ^ (n - 2) := by
    conv_lhs => rw [show n - 1 = (n - 2) + 1 by omega, pow_succ, Nat.mul_comm]
  have hM_ge : 16 ≤ M := by omega
  have hM_lt_half : M < 2 ^ (n - 1) := by omega
  have h16_dvd_M : 16 ∣ M := by
    have hd1 : 16 ∣ 2 ^ (n - 1) := by
      change 2 ^ 4 ∣ 2 ^ (n - 1); exact pow_dvd_pow 2 (by omega)
    have hd2 : 16 ∣ 2 ^ j := by
      change 2 ^ 4 ∣ 2 ^ j; exact pow_dvd_pow 2 hj1
    rw [hM]; exact Nat.dvd_sub hd1 hd2
  -- Helper: `value (2^n) M (M - r) = 2^(n - 1) - r` for `0 ≤ r < 2^j`
  have hM_fh : FirstHit (2 ^ n) M (2 ^ (j + 1)) := by
    rw [hM]; exact firstHit_half_sub_two_pow (m := n) (j := j) (by omega) hj2
  have hM_eval : ∀ r, r < 2 ^ j → value (2 ^ n) M (M - r) = 2 ^ (n - 1) - r := by
    intro r hr
    have h2j1 : 2 ^ (j + 1) = 2 * 2 ^ j := by rw [pow_succ, Nat.mul_comm]
    have hdvd_2j : 2 ^ (j + 1) ∣ 2 ^ (n - 1) := pow_dvd_pow 2 (by omega)
    obtain ⟨q, hq⟩ := hdvd_2j
    have hq_pos : 0 < q := by
      by_contra h0; push Not at h0
      have : q = 0 := by omega
      rw [this, Nat.mul_zero] at hq
      have := Nat.two_pow_pos (n - 1); omega
    have harg : M - r = (2 ^ j - r) + (q - 1) * 2 ^ (j + 1) := by
      rw [hM, hq]
      have : 2 ^ (j + 1) * q = (q - 1) * 2 ^ (j + 1) + 2 ^ (j + 1) := by
        have : q = (q - 1) + 1 := by omega
        conv_lhs => rw [this]; ring
      omega
    have hmod_eq : value (2 ^ n) M (M - r) = value (2 ^ n) M (2 ^ j - r) := by
      conv_lhs => rw [harg]
      exact value_add_mul_period (n := n) (a := M) (p := 2 ^ (j + 1)) (k := q - 1) (b := 2 ^ j - r)
        (by omega) (by omega) hM_fh (by omega) (by omega)
    rw [hmod_eq, hM, value_half_sub_two_pow (m := n) (j := j) (b := 2 ^ j - r)
      (by omega) hj2 (by omega) (by omega)]
    omega
  -- First show `M - 1, M - 2, M - 3` hit `2^n` at `4`.
  have hM1_2 : value (2 ^ n) (M - 1) 2 = 2 ^ (n - 1) := by
    rw [(value_source (2 ^ n)).next (by omega) (by omega) (by omega) (by omega),
        (value_source (2 ^ n)).first (by omega) (by omega),
        show M - 1 + 1 = M by omega]
    simpa using hM_eval 0 (by omega)
  have hM1_3 : 2 ^ (n - 1) < value (2 ^ n) (M - 1) 3 := by
    rw [(value_source (2 ^ n)).next (by omega) (by omega) (by omega) (by omega), hM1_2,
        show M - 1 + 1 = M by omega, value_half_row (by omega) (by omega) (by omega)]
    omega
  have hM1_hit4 : value (2 ^ n) (M - 1) 4 = 2 ^ n :=
    hit_of_prev_hit_and_gt_half (n := n) (a := M - 1) (k := 2) (b := 3)
      (by omega) (by omega) (by omega) (by omega)
      (hprev_in (M - 1) (by omega) (by omega) (by omega) (by omega))
      (by omega) (by omega) hM1_3
  have hM2_2 : 2 ^ (n - 1) < value (2 ^ n) (M - 2) 2 := by
    rw [(value_source (2 ^ n)).next (by omega) (by omega) (by omega) (by omega),
        (value_source (2 ^ n)).first (by omega) (by omega),
        show M - 2 + 1 = M - 1 by omega,
        value_mod_of_hit (k := 2) (by omega) (by omega) (by omega) (by omega) (by omega) hM1_hit4]
    have hmod : (M - 1 - 1) % 2 ^ 2 + 1 = 3 := by obtain ⟨q, hq⟩ := h16_dvd_M; omega
    rw [hmod]; exact hM1_3
  have hM2_hit4 : value (2 ^ n) (M - 2) 4 = 2 ^ n :=
    hit_of_prev_hit_and_gt_half (n := n) (a := M - 2) (k := 2) (b := 2)
      (by omega) (by omega) (by omega) (by omega)
      (hprev_in (M - 2) (by omega) (by omega) (by omega) (by omega))
      (by omega) (by omega) hM2_2
  have hM3_2 : 2 ^ (n - 1) < value (2 ^ n) (M - 3) 2 := by
    rw [(value_source (2 ^ n)).next (by omega) (by omega) (by omega) (by omega),
        (value_source (2 ^ n)).first (by omega) (by omega),
        show M - 3 + 1 = M - 2 by omega,
        value_mod_of_hit (k := 2) (by omega) (by omega) (by omega) (by omega) (by omega) hM2_hit4]
    have hmod : (M - 2 - 1) % 2 ^ 2 + 1 = 2 := by obtain ⟨q, hq⟩ := h16_dvd_M; omega
    rw [hmod]; exact hM2_2
  have hM3_hit4 : value (2 ^ n) (M - 3) 4 = 2 ^ n :=
    hit_of_prev_hit_and_gt_half (n := n) (a := M - 3) (k := 2) (b := 2)
      (by omega) (by omega) (by omega) (by omega)
      (hprev_in (M - 3) (by omega) (by omega) (by omega) (by omega))
      (by omega) (by omega) hM3_2
  -- Step 1: `M - 4` hits `2^n` at `16`, and `value (2^n) (M - 4) 8 = 2^(n - 1)` so `FirstHit (2^n) (M - 4) 16`.
  have hM4_hit16 : value (2 ^ n) (M - 4) 16 = 2 ^ n := by
    simpa [show n - 1 + 1 = n by omega] using
      hit_next_double (n := n - 1) (a := M - 4) (r := 3) (by omega) (by omega) (by omega) hprev4
  have hM4_4 : value (2 ^ n) (M - 4) 4 = M := by
    have hlin := linear_prefix_of_interval_dvd (n := n) (A := M - 4) (L := 4)
      (by omega) (by omega) (by omega) (fun c hc1 hc2 => by
        have hc_cases : c = M - 3 ∨ c = M - 2 ∨ c = M - 1 := by omega
        obtain ⟨q, hq⟩ := h16_dvd_M
        refine ⟨4, by omega, by omega, ⟨4 * q - 1, by omega⟩, ?_⟩
        rcases hc_cases with rfl | rfl | rfl
        · exact hM3_hit4
        · exact hM2_hit4
        · exact hM1_hit4)
    have := hlin 4 (by omega) le_rfl; omega
  have hM4_5 : value (2 ^ n) (M - 4) 5 = 2 ^ (n - 1) - 3 := by
    rw [(value_source (2 ^ n)).next (by omega) (by omega) (by omega) (by omega), hM4_4,
        show M - 4 + 1 = M - 3 by omega]
    exact hM_eval 3 (by omega)
  -- Walk `2^(n-1) - 3 → 2^(n-1) - 2 → 2^(n-1) - 1 → 2^(n-1)` in 3 steps!
  have htop_per : ∀ x, 2 ^ (n - 1) - 4 < x → x < 2 ^ (n - 1) → value (2 ^ n) x 4 = 2 ^ n := by
    intro x hx1 hx2
    have hprev : value (2 ^ (n - 1)) x 2 = 2 ^ (n - 1) := by
      have h1 := hit_sub_pow_of_lt (m := n - 1) (k := 2) (r := x - (2 ^ (n - 1) - 4))
        (by omega) (by omega) (by omega) (by omega)
      convert h1 using 2; omega
    simpa [show n - 1 + 1 = n by omega] using
      hit_next_double (n := n - 1) (a := x) (r := 1) (by omega) (by omega) (by omega) hprev
  have hM4_6 : value (2 ^ n) (M - 4) 6 = 2 ^ (n - 1) - 2 := by
    rw [(value_source (2 ^ n)).next (by omega) (by omega) (by omega) (by omega), hM4_5]
    rw [value_mod_of_hit (k := 2) (by omega) (by omega) (by omega) (by omega) (by omega)
        (htop_per (2 ^ (n - 1) - 3) (by omega) (by omega))]
    have hmod : (M - 4 + 1 - 1) % 2 ^ 2 + 1 = 1 := by obtain ⟨q, hq⟩ := h16_dvd_M; omega
    rw [hmod, (value_source (2 ^ n)).first (by omega) (by omega)]; omega
  have hM4_7 : value (2 ^ n) (M - 4) 7 = 2 ^ (n - 1) - 1 := by
    rw [(value_source (2 ^ n)).next (by omega) (by omega) (by omega) (by omega), hM4_6]
    rw [value_mod_of_hit (k := 2) (by omega) (by omega) (by omega) (by omega) (by omega)
        (htop_per (2 ^ (n - 1) - 2) (by omega) (by omega))]
    have hmod : (M - 4 + 1 - 1) % 2 ^ 2 + 1 = 1 := by obtain ⟨q, hq⟩ := h16_dvd_M; omega
    rw [hmod, (value_source (2 ^ n)).first (by omega) (by omega)]; omega
  have hM4_8 : value (2 ^ n) (M - 4) 8 = 2 ^ (n - 1) := by
    rw [(value_source (2 ^ n)).next (by omega) (by omega) (by omega) (by omega), hM4_7]
    rw [value_mod_of_hit (k := 2) (by omega) (by omega) (by omega) (by omega) (by omega)
        (htop_per (2 ^ (n - 1) - 1) (by omega) (by omega))]
    have hmod : (M - 4 + 1 - 1) % 2 ^ 2 + 1 = 1 := by obtain ⟨q, hq⟩ := h16_dvd_M; omega
    rw [hmod, (value_source (2 ^ n)).first (by omega) (by omega)]; omega
  have hM4_fh : FirstHit (2 ^ n) (M - 4) 16 := by
    obtain ⟨p, hp⟩ := firstHit_any_row (N := 2 ^ n) (by omega : 0 < M - 4) (by omega)
    obtain ⟨t, _, rfl⟩ := firstHit_eq_two_pow (by omega : 0 < M - 4) (by omega) hp
    have hdvd16 : 2 ^ t ∣ 16 := (hit_iff_dvd (by omega) (by omega) hp (by omega) (by omega)).mp hM4_hit16
    have hndvd8 : ¬ 2 ^ t ∣ 8 := fun h => by
      have := (hit_iff_dvd (by omega) (by omega) hp (by omega) (by omega)).mpr h
      omega
    have ht_eq : 2 ^ t = 16 := by
      have hle : t ≤ 4 := by
        by_contra hgt; push Not at hgt
        have := Nat.pow_le_pow_right (by decide : 0 < 2) hgt
        have := Nat.le_of_dvd (by omega) hdvd16; omega
      have hgt3 : 3 < t := by
        by_contra hle3; push Not at hle3
        exact hndvd8 (pow_dvd_pow 2 hle3)
      have : t = 4 := by omega
      subst this; norm_num
    rw [ht_eq] at hp; exact hp
  have hM4_gt : ∀ u, M - 8 < u → u ≤ M - 4 → 2 ^ (n - 1) < value (2 ^ n) (M - 4) u := by
    intro u hu1 hu2
    rw [value_mod_of_hit (k := 4) (by omega) (by omega) (by omega) (by omega) (by omega) hM4_hit16]
    have hmod_gt : 8 < (u - 1) % 2 ^ 4 + 1 := by obtain ⟨q, hq⟩ := h16_dvd_M; omega
    have hmod_lt : (u - 1) % 2 ^ 4 + 1 < 16 := by obtain ⟨q, hq⟩ := h16_dvd_M; omega
    have := value_strictMono_of_firstHit (by omega) (by omega) hM4_fh (by omega : 0 < 8) hmod_gt hmod_lt
    omega
  -- Step 2: `M - 8` (forbidden band `B = M - 4` on `[M - 8, M - 4)`!)
  have hM8_4 : value (2 ^ n) (M - 8) 4 = M - 4 := by
    have hlin := linear_prefix_of_interval_dvd (n := n) (A := M - 8) (L := 4)
      (by omega) (by omega) (by omega) (fun c hc1 hc2 => by
        obtain ⟨q, hq⟩ := h16_dvd_M
        exact ⟨4, by omega, by omega, ⟨4 * q - 2, by omega⟩,
          forbidden_band_hit (n := n) (lo := M - 8) (B := M - 4) (c := c) (k := 2)
            (by omega) (by omega) (by omega) (by omega) (by omega) hM4_gt (by omega) (by omega)
            (hprev_in c (by omega) (by omega) (by omega) (by omega))⟩)
    have := hlin 4 (by omega) le_rfl; omega
  have hM8_5 : 2 ^ (n - 1) < value (2 ^ n) (M - 8) 5 := by
    rw [(value_source (2 ^ n)).next (by omega) (by omega) (by omega) (by omega), hM8_4]
    exact hM4_gt (M - 8 + 1) (by omega) (by omega)
  have hM8_hit16 : value (2 ^ n) (M - 8) 16 = 2 ^ n :=
    hit_of_prev_hit_and_gt_half (n := n) (a := M - 8) (k := 4) (b := 5)
      (by omega) (by omega) (by omega) (by omega) hprev8 (by omega) (by omega) hM8_5
  have hM8_gt : ∀ u, M - 12 < u → u ≤ M - 8 → 2 ^ (n - 1) < value (2 ^ n) (M - 8) u := by
    intro u hu1 hu2
    rw [value_mod_of_hit (k := 4) (by omega) (by omega) (by omega) (by omega) (by omega) hM8_hit16]
    have hmod_ge5 : 5 ≤ (u - 1) % 2 ^ 4 + 1 := by obtain ⟨q, hq⟩ := h16_dvd_M; omega
    have hmod_le8 : (u - 1) % 2 ^ 4 + 1 ≤ 8 := by obtain ⟨q, hq⟩ := h16_dvd_M; omega
    obtain ⟨p, hp⟩ := firstHit_any_row (N := 2 ^ n) (by omega : 0 < M - 8) (by omega)
    obtain ⟨t, _, rfl⟩ := firstHit_eq_two_pow (by omega : 0 < M - 8) (by omega) hp
    have h8_le_p : 8 ≤ 2 ^ t := by
      by_contra hlt; push Not at hlt
      have ht_le2 : t ≤ 2 := by
        by_contra hgt; push Not at hgt
        have := Nat.pow_le_pow_right (by decide : 0 < 2) (show 3 ≤ t by omega); omega
      have h4 := (hit_iff_dvd (by omega) (by omega) hp (by omega) (by omega)).mpr (pow_dvd_pow 2 ht_le2)
      omega
    rcases eq_or_lt_of_le hmod_ge5 with heq5 | hgt5
    · rw [← heq5]; exact hM8_5
    · rcases eq_or_lt_of_le (show (u - 1) % 2 ^ 4 + 1 ≤ 2 ^ t by omega) with heqp | hltp
      · rw [heqp, hp.2.2.1]; omega
      · exact lt_trans hM8_5
          (value_strictMono_of_firstHit (by omega) (by omega) hp (by omega : 0 < 5) hgt5 hltp)
  -- Step 3: `M - 12` (forbidden band `B = M - 8` on `[M - 12, M - 8)`!)
  have hM12_4 : value (2 ^ n) (M - 12) 4 = M - 8 := by
    have hlin := linear_prefix_of_interval_dvd (n := n) (A := M - 12) (L := 4)
      (by omega) (by omega) (by omega) (fun c hc1 hc2 => by
        obtain ⟨q, hq⟩ := h16_dvd_M
        exact ⟨4, by omega, by omega, ⟨4 * q - 3, by omega⟩,
          forbidden_band_hit (n := n) (lo := M - 12) (B := M - 8) (c := c) (k := 2)
            (by omega) (by omega) (by omega) (by omega) (by omega) hM8_gt (by omega) (by omega)
            (hprev_in c (by omega) (by omega) (by omega) (by omega))⟩)
    have := hlin 4 (by omega) le_rfl; omega
  have hM12_5 : 2 ^ (n - 1) < value (2 ^ n) (M - 12) 5 := by
    rw [(value_source (2 ^ n)).next (by omega) (by omega) (by omega) (by omega), hM12_4]
    exact hM8_gt (M - 12 + 1) (by omega) (by omega)
  have hM12_hit16 : value (2 ^ n) (M - 12) 16 = 2 ^ n :=
    hit_of_prev_hit_and_gt_half (n := n) (a := M - 12) (k := 4) (b := 5)
      (by omega) (by omega) (by omega) (by omega) hprev12 (by omega) (by omega) hM12_5
  exact ⟨hM4_hit16, hM8_hit16, hM12_hit16⟩

/-- In `A_11`, `value 2048 256 b = 256 + b` for `1 ≤ b ≤ 256`. -/
private theorem stage11_row256 {b : ℕ} (hb1 : 0 < b) (hb2 : b ≤ 256) :
    value (2 ^ 11) 256 b = 256 + b := by
  have h12 := value_sub_four_linear_of_even (m := 12) (by omega) ⟨6, by omega⟩ b hb1 (by simpa using hb2)
  norm_num at h12
  have hproj := value_proj_le (m := 11) (n := 12) (a := 256) (b := b) (by omega)
    (by omega) (by omega) hb1 (by omega)
  have ha11 : 256 ≤ 2 ^ 11 := by omega
  have hb11 : b ≤ 2 ^ 11 := by omega
  rw [positiveResidue_identity (by omega : 0 < 256) ha11,
      positiveResidue_identity hb1 hb11, h12,
      positiveResidue_identity (by omega : 0 < 256 + b) (by omega : 256 + b ≤ 2 ^ 11)] at hproj
  exact hproj.symm

/-- Stage 11, Block `a = 15` (`[240, 256)`): all non-multiples of 16 hit `2048` at `16`,
    and `value 2048 240 16 = 256`. -/
private theorem stage11_block15 :
    (∀ c, 240 < c → c < 256 → value (2 ^ 11) c 16 = 2 ^ 11) ∧
    value (2 ^ 11) 240 16 = 256 := by
  have h255_1 : value (2 ^ 11) 255 1 = 256 := (value_source (2 ^ 11)).first (by omega) (by omega)
  have h255_2 : value (2 ^ 11) 255 2 = 512 := by
    rw [(value_source (2 ^ 11)).next (by omega) (by omega) (by omega) (by omega), h255_1,
        stage11_row256 (by omega) (by omega)]
  have h255_3 : value (2 ^ 11) 255 3 = 768 := by
    rw [(value_source (2 ^ 11)).next (by omega) (by omega) (by omega) (by omega), h255_2]
    simpa using value_quarter_row (n := 11) (b := 256) (by omega) (by omega) (by omega)
  have h255_4 : value (2 ^ 11) 255 4 = 1024 := by
    rw [(value_source (2 ^ 11)).next (by omega) (by omega) (by omega) (by omega), h255_3]
    simpa using value_half_sub_two_pow (m := 11) (j := 8) (b := 256) (by omega) (by omega) (by omega) (by omega)
  have h255_5 : value (2 ^ 11) 255 5 = 1280 := by
    rw [(value_source (2 ^ 11)).next (by omega) (by omega) (by omega) (by omega), h255_4]
    simpa using value_half_row (n := 11) (b := 256) (by omega) (by omega) (by omega)
  have h255_hit8 : value (2 ^ 11) 255 8 = 2 ^ 11 :=
    hit_next_double (n := 10) (a := 255) (r := 2) (by omega) (by omega) (by omega)
      (value10_of_a10Wrap (by omega) (by omega) (by omega) (by omega) (by decide))
  have h255_hit16 : value (2 ^ 11) 255 16 = 2 ^ 11 :=
    hit_pow_of_le (k := 3) (k' := 4) (by omega) (by omega) (by omega) (by omega) h255_hit8
  have h253_hit4 : value (2 ^ 11) 253 4 = 2 ^ 11 :=
    hit4_of_a10_hit2 (by omega) (by omega)
      (value10_of_a10Wrap (by omega) (by omega) (by omega) (by omega) (by decide))
  have h254_hit4 : value (2 ^ 11) 254 4 = 2 ^ 11 :=
    hit4_of_a10_hit2 (by omega) (by omega)
      (value10_of_a10Wrap (by omega) (by omega) (by omega) (by omega) (by decide))
  have h252_3 : value (2 ^ 11) 252 3 = 255 := by
    have hlin := linear_prefix_of_interval_dvd (n := 11) (A := 252) (L := 3)
      (by omega) (by omega) (by omega) (fun c hc1 hc2 => by
        have : c = 253 ∨ c = 254 := by omega
        rcases this with rfl | rfl
        · exact ⟨4, by omega, by omega, ⟨63, by omega⟩, h253_hit4⟩
        · exact ⟨4, by omega, by omega, ⟨63, by omega⟩, h254_hit4⟩)
    exact hlin 3 (by omega) le_rfl
  have h252_4 : value (2 ^ 11) 252 4 = 1280 := by
    rw [(value_source (2 ^ 11)).next (by omega) (by omega) (by omega) (by omega), h252_3]
    rw [value_mod_of_hit (k := 3) (by omega) (by omega) (by omega) (by omega) (by omega) h255_hit8]
    exact h255_5
  have h252_hit16 : value (2 ^ 11) 252 16 = 2 ^ 11 :=
    hit_of_prev_hit_and_gt_half (n := 11) (a := 252) (k := 4) (b := 4)
      (by omega) (by omega) (by omega) (by omega)
      (value10_of_a10Wrap (by omega) (by omega) (by omega) (by omega) (by decide))
      (by omega) (by omega) (by omega)
  have h252_fh : FirstHit (2 ^ 11) 252 16 := by
    obtain ⟨p, hp⟩ := firstHit_any_row (N := 2 ^ 11) (by omega : 0 < 252) (by omega)
    obtain ⟨t, _, rfl⟩ := firstHit_eq_two_pow (by omega : 0 < 252) (by omega) hp
    have hdvd16 := (hit_iff_dvd (by omega) (by omega) hp (by omega) (by omega)).mp h252_hit16
    have hndvd8 : ¬ 2 ^ t ∣ 8 := fun h => by
      have h8 := (hit_iff_dvd (by omega) (by omega) hp (by omega) (by omega)).mpr h
      have hproj := value_proj_le (m := 10) (n := 11) (a := 252) (b := 8) (by omega)
        (by omega) (by omega) (by omega) (by omega)
      rw [h8] at hproj
      have h10 : value (2 ^ 10) 252 8 = 512 :=
        value10_of_a10Wrap (by omega) (by omega) (by omega) (by omega) (by decide)
      have ha10 : 252 ≤ 2 ^ 10 := by omega
      have hb10 : 8 ≤ 2 ^ 10 := by omega
      rw [positiveResidue_identity (by omega : 0 < 252) ha10,
          positiveResidue_identity (by omega : 0 < 8) hb10, h10] at hproj
      have : PositiveResidue (2 ^ 10) (2 ^ 11) = 1024 := by decide
      omega
    have ht : 2 ^ t = 16 := by
      have hle : t ≤ 4 := by
        by_contra hgt; push Not at hgt
        have := Nat.pow_le_pow_right (by decide : 0 < 2) hgt
        have := Nat.le_of_dvd (by omega) hdvd16; omega
      have hgt3 : 3 < t := by by_contra hle3; push Not at hle3; exact hndvd8 (pow_dvd_pow 2 hle3)
      have : t = 4 := by omega
      subst this; norm_num
    rw [ht] at hp; exact hp
  have h248_4 : value (2 ^ 11) 248 4 = 252 := by
    have hlin := linear_prefix_of_interval_dvd (n := 11) (A := 248) (L := 4)
      (by omega) (by omega) (by omega) (fun c hc1 hc2 => by
        have h10 : value (2 ^ 10) c 4 = 2 ^ 10 := by
          have h := allRange_spec a10_interval_hit4_240 c (by omega) (by omega)
          have hne : c ≠ 241 ∧ c ≠ 242 ∧ c ≠ 243 ∧ c ≠ 244 ∧ c ≠ 248 ∧ c ≠ 252 ∧ c ≠ 255 := by omega
          simp only [beq_false_of_ne hne.1, beq_false_of_ne hne.2.1, beq_false_of_ne hne.2.2.1,
            beq_false_of_ne hne.2.2.2.1, beq_false_of_ne hne.2.2.2.2.1,
            beq_false_of_ne hne.2.2.2.2.2.1, beq_false_of_ne hne.2.2.2.2.2.2,
            Bool.false_or, beq_iff_eq] at h
          exact value10_of_a10Wrap (by omega) (by omega) (by omega) (by omega) h
        exact ⟨8, by omega, by omega, ⟨31, by omega⟩,
          hit_next_double (n := 10) (a := c) (r := 2) (by omega) (by omega) (by omega) h10⟩)
    exact hlin 4 (by omega) le_rfl
  have h248_5 : 1024 < value (2 ^ 11) 248 5 := by
    rw [(value_source (2 ^ 11)).next (by omega) (by omega) (by omega) (by omega), h248_4]
    rw [value_mod_of_hit (k := 4) (by omega) (by omega) (by omega) (by omega) (by omega) h252_hit16]
    have hmono := value_strictMono_of_firstHit (by omega) (by omega) h252_fh (by omega : 0 < 4) (by omega : 4 < 9) (by omega)
    omega
  have h248_hit16 : value (2 ^ 11) 248 16 = 2 ^ 11 :=
    hit_of_prev_hit_and_gt_half (n := 11) (a := 248) (k := 4) (b := 5)
      (by omega) (by omega) (by omega) (by omega)
      (value10_of_a10Wrap (by omega) (by omega) (by omega) (by omega) (by decide))
      (by omega) (by omega) h248_5
  have h244_4 : value (2 ^ 11) 244 4 = 248 := by
    have hlin := linear_prefix_of_interval_dvd (n := 11) (A := 244) (L := 4)
      (by omega) (by omega) (by omega) (fun c hc1 hc2 => by
        have : c = 245 ∨ c = 246 ∨ c = 247 := by omega
        rcases this with rfl | rfl | rfl <;>
          exact ⟨4, by omega, by omega, ⟨61, by omega⟩, hit4_of_a10_hit2 (by omega) (by omega)
            (value10_of_a10Wrap (by omega) (by omega) (by omega) (by omega) (by decide))⟩)
    exact hlin 4 (by omega) le_rfl
  have h244_5 : 1024 < value (2 ^ 11) 244 5 := by
    rw [(value_source (2 ^ 11)).next (by omega) (by omega) (by omega) (by omega), h244_4]
    rw [value_mod_of_hit (k := 4) (by omega) (by omega) (by omega) (by omega) (by omega) h248_hit16]
    exact h248_5
  have h244_hit16 : value (2 ^ 11) 244 16 = 2 ^ 11 :=
    hit_of_prev_hit_and_gt_half (n := 11) (a := 244) (k := 4) (b := 5)
      (by omega) (by omega) (by omega) (by omega)
      (value10_of_a10Wrap (by omega) (by omega) (by omega) (by omega) (by decide))
      (by omega) (by omega) h244_5
  have h243_1 : value (2 ^ 11) 243 1 = 244 := (value_source (2 ^ 11)).first (by omega) (by omega)
  have h243_2 : value (2 ^ 11) 243 2 = 248 := by
    rw [(value_source (2 ^ 11)).next (by omega) (by omega) (by omega) (by omega), h243_1,
        value_mod_of_hit (k := 4) (by omega) (by omega) (by omega) (by omega) (by omega) h244_hit16]
    exact h244_4
  have h243_3 : value (2 ^ 11) 243 3 = 252 := by
    rw [(value_source (2 ^ 11)).next (by omega) (by omega) (by omega) (by omega), h243_2,
        value_mod_of_hit (k := 4) (by omega) (by omega) (by omega) (by omega) (by omega) h248_hit16]
    exact h248_4
  have h243_4 : value (2 ^ 11) 243 4 = 1280 := by
    rw [(value_source (2 ^ 11)).next (by omega) (by omega) (by omega) (by omega), h243_3,
        value_mod_of_hit (k := 4) (by omega) (by omega) (by omega) (by omega) (by omega) h252_hit16]
    exact h252_4
  have h243_hit16 : value (2 ^ 11) 243 16 = 2 ^ 11 :=
    hit_of_prev_hit_and_gt_half (n := 11) (a := 243) (k := 4) (b := 4)
      (by omega) (by omega) (by omega) (by omega)
      (value10_of_a10Wrap (by omega) (by omega) (by omega) (by omega) (by decide))
      (by omega) (by omega) (by omega)
  have h242_hit16 : value (2 ^ 11) 242 16 = 2 ^ 11 :=
    hit_next_double (n := 10) (a := 242) (r := 3) (by omega) (by omega) (by omega)
      (value10_of_a10Wrap (by omega) (by omega) (by omega) (by omega) (by decide))
  have h241_hit16 : value (2 ^ 11) 241 16 = 2 ^ 11 :=
    hit_next_double (n := 10) (a := 241) (r := 3) (by omega) (by omega) (by omega)
      (value10_of_a10Wrap (by omega) (by omega) (by omega) (by omega) (by decide))
  have hall : ∀ c, 240 < c → c < 256 → value (2 ^ 11) c 16 = 2 ^ 11 := by
    intro c hc1 hc2
    by_cases h1 : c = 241; · subst h1; exact h241_hit16
    by_cases h2 : c = 242; · subst h2; exact h242_hit16
    by_cases h3 : c = 243; · subst h3; exact h243_hit16
    by_cases h4 : c = 244; · subst h4; exact h244_hit16
    by_cases h5 : c = 248; · subst h5; exact h248_hit16
    by_cases h6 : c = 252; · subst h6; exact h252_hit16
    by_cases h7 : c = 255; · subst h7; exact h255_hit16
    have h := allRange_spec a10_interval_hit4_240 c (by omega) (by omega)
    simp only [beq_false_of_ne h1, beq_false_of_ne h2, beq_false_of_ne h3,
      beq_false_of_ne h4, beq_false_of_ne h5, beq_false_of_ne h6, beq_false_of_ne h7,
      Bool.false_or, beq_iff_eq] at h
    exact hit16_of_a10_hit4 (Or.inl rfl) (by omega) (by omega)
      (value10_of_a10Wrap (by omega) (by omega) (by omega) (by omega) h)
  refine ⟨hall, ?_⟩
  have hlin := linear_prefix_of_interval_dvd (n := 11) (A := 240) (L := 16)
    (by omega) (by omega) (by omega) (fun c hc1 hc2 =>
      ⟨16, by omega, by omega, ⟨15, by omega⟩, hall c hc1 hc2⟩)
  exact hlin 16 (by omega) le_rfl

/-- Helper: walking a 16-step interval `(A, A + 16)` when `value (2^n) c 16 = 2^n` and `16 ∣ A`
    starting from `value (2^n) r k = A + 1` with `16 ∣ r`. -/
private theorem walk_sixteen_of_hit16 {n r k A : ℕ} (hn : 4 ≤ n)
    (hr : 0 < r) (hrN : r < 2 ^ n) (hr16 : 16 ∣ r)
    (hk : 0 < k) (hk15 : k + 15 ≤ 2 ^ n)
    (hA16 : 16 ∣ A) (hA_lt : A + 16 ≤ 2 ^ n)
    (hstart : value (2 ^ n) r k = A + 1)
    (hhit : ∀ c, A < c → c < A + 16 → value (2 ^ n) c 16 = 2 ^ n) :
    ∀ j, j ≤ 15 → value (2 ^ n) r (k + j) = A + 1 + j := by
  intro j hj
  induction j with
  | zero => simpa using hstart
  | succ j ih =>
    rw [show k + (j + 1) = (k + j) + 1 by omega,
        (value_source (2 ^ n)).next hr hrN (by omega) (by omega), ih (by omega)]
    set c := A + 1 + j
    rw [value_mod_of_hit (k := 4) hn (by omega) (by omega) (by omega) (by omega)
        (hhit c (by omega) (by omega))]
    have hmod : (r + 1 - 1) % 2 ^ 4 + 1 = 1 := by obtain ⟨q, hq⟩ := hr16; omega
    rw [hmod, (value_source (2 ^ n)).first (by omega) (by omega)]
    omega

/-- Helper: `value (2^11) c 16 = 2^11` on `(496, 512)`, `(752, 768)`, `(1008, 1024)`. -/
private theorem stage11_sub_bands :
    (∀ c, 496 < c → c < 512 → value (2 ^ 11) c 16 = 2 ^ 11) ∧
    (∀ c, 752 < c → c < 768 → value (2 ^ 11) c 16 = 2 ^ 11) ∧
    (∀ c, 1008 < c → c < 1024 → value (2 ^ 11) c 16 = 2 ^ 11) := by
  have h512_sub : value (2 ^ 11) 508 16 = 2 ^ 11 ∧
      value (2 ^ 11) 504 16 = 2 ^ 11 ∧ value (2 ^ 11) 500 16 = 2 ^ 11 :=
    hit16_sub_eight_twelve (n := 11) (M := 512) (j := 9) (by omega) (by omega) (by omega) (by norm_num)
      (fun x hx1 hx2 hne1 hne2 => by
        have : x = 501 ∨ x = 502 ∨ x = 503 ∨ x = 505 ∨ x = 506 ∨ x = 507 ∨ x = 509 ∨ x = 510 ∨ x = 511 := by omega
        rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          exact value10_of_a10Wrap (by omega) (by omega) (by omega) (by omega) (by decide))
      (value10_of_a10Wrap (by omega) (by omega) (by omega) (by omega) (by decide))
      (value10_of_a10Wrap (by omega) (by omega) (by omega) (by omega) (by decide))
      (value10_of_a10Wrap (by omega) (by omega) (by omega) (by omega) (by decide))
  have h768_sub : value (2 ^ 11) 764 16 = 2 ^ 11 ∧
      value (2 ^ 11) 760 16 = 2 ^ 11 ∧ value (2 ^ 11) 756 16 = 2 ^ 11 :=
    hit16_sub_eight_twelve (n := 11) (M := 768) (j := 8) (by omega) (by omega) (by omega) (by norm_num)
      (fun x hx1 hx2 hne1 hne2 => by
        have : x = 757 ∨ x = 758 ∨ x = 759 ∨ x = 761 ∨ x = 762 ∨ x = 763 ∨ x = 765 ∨ x = 766 ∨ x = 767 := by omega
        rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          exact value10_of_a10Wrap (by omega) (by omega) (by omega) (by omega) (by decide))
      (value10_of_a10Wrap (by omega) (by omega) (by omega) (by omega) (by decide))
      (value10_of_a10Wrap (by omega) (by omega) (by omega) (by omega) (by decide))
      (value10_of_a10Wrap (by omega) (by omega) (by omega) (by omega) (by decide))
  refine ⟨?_, ?_, ?_⟩
  · intro c hc1 hc2
    by_cases h1 : c = 500; · subst h1; exact h512_sub.2.2
    by_cases h2 : c = 504; · subst h2; exact h512_sub.2.1
    have h := allRange_spec a10_sub_bands_hit8.1 c (by omega) (by omega)
    simp only [beq_false_of_ne h1, beq_false_of_ne h2, Bool.false_or, beq_iff_eq] at h
    exact hit_next_double (n := 10) (a := c) (r := 3) (by omega) (by omega) (by omega)
      (value10_of_a10Wrap (by omega) (by omega) (by omega) (by omega) h)
  · intro c hc1 hc2
    by_cases h1 : c = 756; · subst h1; exact h768_sub.2.2
    by_cases h2 : c = 760; · subst h2; exact h768_sub.2.1
    have h := allRange_spec a10_sub_bands_hit8.2.1 c (by omega) (by omega)
    simp only [beq_false_of_ne h1, beq_false_of_ne h2, Bool.false_or, beq_iff_eq] at h
    exact hit_next_double (n := 10) (a := c) (r := 3) (by omega) (by omega) (by omega)
      (value10_of_a10Wrap (by omega) (by omega) (by omega) (by omega) h)
  · intro c hc1 hc2
    have h := allRange_spec a10_sub_bands_hit8.2.2.1 c (by omega) (by omega)
    simp only [beq_iff_eq] at h
    exact hit_next_double (n := 10) (a := c) (r := 3) (by omega) (by omega) (by omega)
      (value10_of_a10Wrap (by omega) (by omega) (by omega) (by omega) h)

/-- Stage 11: row `240` hits `1024` at `64`, has `FirstHit 2048 240 128`,
    and `∀ u ∈ (192, 240], 1024 < value 2048 240 u`. -/
private theorem stage11_row240_barrier :
    value (2 ^ 11) 240 32 = 512 ∧
    value (2 ^ 11) 240 48 = 768 ∧
    value (2 ^ 11) 240 64 = 1024 ∧
    (∀ u, 192 < u → u ≤ 240 → 1024 < value (2 ^ 11) 240 u) := by
  have h16 := stage11_block15.2
  have h17 : value (2 ^ 11) 240 17 = 497 := by
    rw [(value_source (2 ^ 11)).next (by omega) (by omega) (by omega) (by omega), h16,
        stage11_row256 (by omega) (by omega)]
  have h32 : value (2 ^ 11) 240 32 = 512 :=
    walk_sixteen_of_hit16 (n := 11) (r := 240) (k := 17) (A := 496) (by omega)
      (by omega) (by omega) ⟨15, by omega⟩ (by omega) (by omega) ⟨31, by omega⟩ (by omega)
      h17 stage11_sub_bands.1 15 le_rfl
  have h33 : value (2 ^ 11) 240 33 = 753 := by
    rw [(value_source (2 ^ 11)).next (by omega) (by omega) (by omega) (by omega), h32]
    simpa using value_quarter_row (n := 11) (b := 241) (by omega) (by omega) (by omega)
  have h48 : value (2 ^ 11) 240 48 = 768 :=
    walk_sixteen_of_hit16 (n := 11) (r := 240) (k := 33) (A := 752) (by omega)
      (by omega) (by omega) ⟨15, by omega⟩ (by omega) (by omega) ⟨47, by omega⟩ (by omega)
      h33 stage11_sub_bands.2.1 15 le_rfl
  have h49 : value (2 ^ 11) 240 49 = 1009 := by
    rw [(value_source (2 ^ 11)).next (by omega) (by omega) (by omega) (by omega), h48]
    simpa using value_half_sub_two_pow (m := 11) (j := 8) (b := 241) (by omega) (by omega) (by omega) (by omega)
  have h64 : value (2 ^ 11) 240 64 = 1024 :=
    walk_sixteen_of_hit16 (n := 11) (r := 240) (k := 49) (A := 1008) (by omega)
      (by omega) (by omega) ⟨15, by omega⟩ (by omega) (by omega) ⟨63, by omega⟩ (by omega)
      h49 stage11_sub_bands.2.2 15 le_rfl
  have h10_64 : value (2 ^ 10) 240 64 = 1024 :=
    value10_of_a10Wrap (by omega) (by omega) (by omega) (by omega) (by decide)
  have h128 : value (2 ^ 11) 240 128 = 2 ^ 11 :=
    hit_next_double (n := 10) (a := 240) (r := 6) (by omega) (by omega) (by omega) h10_64
  have hfh : FirstHit (2 ^ 11) 240 128 := by
    obtain ⟨p, hp⟩ := firstHit_any_row (N := 2 ^ 11) (by omega : 0 < 240) (by omega)
    obtain ⟨t, _, rfl⟩ := firstHit_eq_two_pow (by omega : 0 < 240) (by omega) hp
    have hdvd128 := (hit_iff_dvd (by omega) (by omega) hp (by omega) (by omega)).mp h128
    have hndvd64 : ¬ 2 ^ t ∣ 64 := fun h => by
      have := (hit_iff_dvd (by omega) (by omega) hp (by omega) (by omega)).mpr h; omega
    have ht : 2 ^ t = 128 := by
      have hle : t ≤ 7 := by
        by_contra hgt; push Not at hgt
        have := Nat.pow_le_pow_right (by decide : 0 < 2) hgt
        have := Nat.le_of_dvd (by omega) hdvd128; omega
      have hgt6 : 6 < t := by by_contra hle6; push Not at hle6; exact hndvd64 (pow_dvd_pow 2 hle6)
      have : t = 7 := by omega
      subst this; norm_num
    rw [ht] at hp; exact hp
  refine ⟨h32, h48, h64, ?_⟩
  intro u hu1 hu2
  have hu_eq : u = (u - 128) + 1 * 128 := by omega
  rw [hu_eq, value_add_mul_period (n := 11) (a := 240) (p := 128) (k := 1) (b := u - 128)
      (by omega) (by omega) hfh (by omega) (by omega)]
  have hmono := value_strictMono_of_firstHit (by omega) (by omega) hfh (by omega : 0 < 64) (by omega : 64 < u - 128) (by omega)
  omega

/-- Stage 11: entire band `[48, 240)` (`a = 3, ..., 14`) via the two forbidden barriers
    `B = 240` (covering `[192, 240)`) and `B = 192` (covering `[48, 192)`). -/
private theorem stage11_band48_240 :
    (∀ c, 48 ≤ c → c < 240 → ¬ 16 ∣ c → value (2 ^ 11) c 16 = 2 ^ 11) ∧
    (∀ a, 3 ≤ a → a < 15 → value (2 ^ 11) (a * 16) 16 = (a + 1) * 16) ∧
    value (2 ^ 11) 192 32 = 224 ∧
    value (2 ^ 11) 192 48 = 240 ∧
    (∀ u, 48 < u → u ≤ 192 → 1024 < value (2 ^ 11) 192 u) := by
  have hband1 := blockShift_of_forbidden_band_sixteen (n := 11) (b_lo := 12) (b_hi := 15)
    (by omega) (by omega) (by omega) (by omega) stage11_row240_barrier.2.2.2
    (fun c hc1 hc2 hnd => value10_nonmul16_hit16_band (by omega) (by omega) hnd)
  -- `value 2048 192 48 = 240` by walking `[192, 208) → [208, 224) → [224, 240)`
  have h192_16 : value (2 ^ 11) 192 16 = 208 := hband1.2 12 (by omega) (by omega)
  have h192_17 : value (2 ^ 11) 192 17 = 209 := by
    rw [(value_source (2 ^ 11)).next (by omega) (by omega) (by omega) (by omega), h192_16]
    have h208_hit : value (2 ^ 11) 208 16 = 224 := hband1.2 13 (by omega) (by omega)
    -- `208` has `value 1024 208 32 = 1024`? Wait: `193 = 12 * 16 + 1`, and `208` has period `64` in `A_11`!
    -- Even better: `193 = 3 * 64 + 1` and `value 1024 208 32 = 1024` → `value 2048 208 64 = 2048`!
    have h208_64 : value (2 ^ 11) 208 64 = 2 ^ 11 :=
      hit_next_double (n := 10) (a := 208) (r := 5) (by omega) (by omega) (by omega)
        (value10_of_a10Wrap (by omega) (by omega) (by omega) (by omega) (by decide))
    rw [value_mod_of_hit (k := 6) (by omega) (by omega) (by omega) (by omega) (by omega) h208_64]
    exact (value_source (2 ^ 11)).first (by omega) (by omega)
  have h192_32 : value (2 ^ 11) 192 32 = 224 :=
    walk_sixteen_of_hit16 (n := 11) (r := 192) (k := 17) (A := 208) (by omega)
      (by omega) (by omega) ⟨12, by omega⟩ (by omega) (by omega) ⟨13, by omega⟩ (by omega)
      h192_17 (fun c hc1 hc2 => hband1.1 c (by omega) (by omega) (by omega)) 15 le_rfl
  have h192_33 : value (2 ^ 11) 192 33 = 225 := by
    rw [(value_source (2 ^ 11)).next (by omega) (by omega) (by omega) (by omega), h192_32]
    have h224_64 : value (2 ^ 11) 224 64 = 2 ^ 11 :=
      hit_next_double (n := 10) (a := 224) (r := 5) (by omega) (by omega) (by omega)
        (value10_of_a10Wrap (by omega) (by omega) (by omega) (by omega) (by decide))
    rw [value_mod_of_hit (k := 6) (by omega) (by omega) (by omega) (by omega) (by omega) h224_64]
    exact (value_source (2 ^ 11)).first (by omega) (by omega)
  have h192_48 : value (2 ^ 11) 192 48 = 240 :=
    walk_sixteen_of_hit16 (n := 11) (r := 192) (k := 33) (A := 224) (by omega)
      (by omega) (by omega) ⟨12, by omega⟩ (by omega) (by omega) ⟨14, by omega⟩ (by omega)
      h192_33 (fun c hc1 hc2 => hband1.1 c (by omega) (by omega) (by omega)) 15 le_rfl
  have h192_49 : 1024 < value (2 ^ 11) 192 49 := by
    rw [(value_source (2 ^ 11)).next (by omega) (by omega) (by omega) (by omega), h192_48]
    exact stage11_row240_barrier.2.2.2 193 (by omega) (by omega)
  -- `FirstHit 2048 192 ≥ 256` because `value 1024 192 128 < 1024`
  have h192_ge256 : ∀ p, FirstHit (2 ^ 11) 192 p → 256 ≤ p := by
    intro p hp
    obtain ⟨t, _, rfl⟩ := firstHit_eq_two_pow (by omega : 0 < 192) (by omega) hp
    by_contra hlt; push Not at hlt
    have ht_le7 : t ≤ 7 := by
      by_contra hgt; push Not at hgt
      have := Nat.pow_le_pow_right (by decide : 0 < 2) hgt; omega
    have hhit128 : value (2 ^ 11) 192 128 = 2 ^ 11 :=
      (hit_iff_dvd (by omega) (by omega) hp (by omega) (by omega)).mpr (pow_dvd_pow 2 ht_le7)
    have hproj := value_proj_le (m := 10) (n := 11) (a := 192) (b := 128) (by omega)
      (by omega) (by omega) (by omega) (by omega)
    have ha10 : 192 ≤ 2 ^ 10 := by omega
    have hb10 : 128 ≤ 2 ^ 10 := by omega
    rw [hhit128, positiveResidue_identity (by omega : 0 < 192) ha10,
        positiveResidue_identity (by omega : 0 < 128) hb10] at hproj
    have h10 : value (2 ^ 10) 192 128 < 1024 := by
      rw [← a10Wrap_eq_value 192 (by omega) (by omega) 128 (by omega) (by omega)]; decide
    have : PositiveResidue (2 ^ 10) (2 ^ 11) = 1024 := by decide
    omega
  have h192_barrier : ∀ u, 48 < u → u ≤ 192 → 1024 < value (2 ^ 11) 192 u := by
    intro u hu1 hu2
    obtain ⟨p, hp⟩ := firstHit_any_row (N := 2 ^ 11) (by omega : 0 < 192) (by omega)
    have hp256 := h192_ge256 p hp
    rcases eq_or_lt_of_le (show 49 ≤ u by omega) with rfl | hlt
    · exact h192_49
    · exact lt_trans h192_49
        (value_strictMono_of_firstHit (by omega) (by omega) hp (by omega : 0 < 49) hlt (by omega))
  have hband2 := blockShift_of_forbidden_band_sixteen (n := 11) (b_lo := 3) (b_hi := 12)
    (by omega) (by omega) (by omega) (by omega) h192_barrier
    (fun c hc1 hc2 hnd => value10_nonmul16_hit16_band (by omega) (by omega) hnd)
  refine ⟨fun c hc1 hc2 hnd => ?_, fun a ha1 ha2 => ?_, h192_32, h192_48, h192_barrier⟩
  · by_cases h192 : c < 192
    · exact hband2.1 c hc1 h192 hnd
    · exact hband1.1 c (by omega) hc2 hnd
  · by_cases h12 : a < 12
    · exact hband2.2 a ha1 h12
    · exact hband1.2 a (by omega) ha2

/-- Stage 11, Block `a = 2` (`[32, 48)`): all non-multiples of 16 hit `2048` at `16`,
    and `value 2048 32 16 = 48`. -/
private theorem stage11_block2 :
    (∀ c, 32 < c → c < 48 → value (2 ^ 11) c 16 = 2 ^ 11) ∧
    value (2 ^ 11) 32 16 = 48 := by
  have hband := stage11_band48_240
  -- First prove `value 2048 64 49 = 113` and `value 2048 128 49 = 177`
  have h64_49 : value (2 ^ 11) 64 49 = 113 := by
    have hlin := linear_prefix_of_interval_dvd (n := 11) (A := 64) (L := 64)
      (by omega) (by omega) (by omega) (fun c hc1 hc2 => by
        by_cases h16 : 16 ∣ c
        · have : c = 80 ∨ c = 96 ∨ c = 112 := by omega
          rcases this with rfl | rfl | rfl <;>
            exact ⟨64, by omega, by omega, ⟨1, by omega⟩,
              forbidden_band_hit (n := 11) (lo := 48) (B := 192) (c := _) (k := 6)
                (by omega) (by omega) (by omega) (by omega) (by omega) hband.2.2.2.2
                (by omega) (by omega)
                (value10_of_a10Wrap (by omega) (by omega) (by omega) (by omega) (by decide))⟩
        · exact ⟨16, by omega, by omega, ⟨4, by omega⟩, hband.1 c (by omega) (by omega) h16⟩)
    exact hlin 49 (by omega) (by omega)
  have h128_49 : value (2 ^ 11) 128 49 = 177 := by
    have hlin := linear_prefix_of_interval_dvd (n := 11) (A := 128) (L := 64)
      (by omega) (by omega) (by omega) (fun c hc1 hc2 => by
        by_cases h16 : 16 ∣ c
        · have : c = 144 ∨ c = 160 ∨ c = 176 := by omega
          rcases this with rfl | rfl | rfl <;>
            exact ⟨128, by omega, by omega, ⟨1, by omega⟩,
              hit_next_double (n := 10) (a := _) (r := 6) (by omega) (by omega) (by omega)
                (value10_of_a10Wrap (by omega) (by omega) (by omega) (by omega) (by decide))⟩
        · exact ⟨16, by omega, by omega, ⟨8, by omega⟩, hband.1 c (by omega) (by omega) h16⟩)
    exact hlin 49 (by omega) (by omega)
  have h48_48 : value (2 ^ 11) 48 48 = 192 := by
    have h16 : value (2 ^ 11) 48 16 = 64 := hband.2.1 3 (by omega) (by omega)
    have h17 : value (2 ^ 11) 48 17 = 113 := by
      rw [(value_source (2 ^ 11)).next (by omega) (by omega) (by omega) (by omega), h16, h64_49]
    have h32 : value (2 ^ 11) 48 32 = 128 :=
      walk_sixteen_of_hit16 (n := 11) (r := 48) (k := 17) (A := 112) (by omega)
        (by omega) (by omega) ⟨3, by omega⟩ (by omega) (by omega) ⟨7, by omega⟩ (by omega)
        h17 (fun c hc1 hc2 => hband.1 c (by omega) (by omega) (by omega)) 15 le_rfl
    have h33 : value (2 ^ 11) 48 33 = 177 := by
      rw [(value_source (2 ^ 11)).next (by omega) (by omega) (by omega) (by omega), h32, h128_49]
    exact walk_sixteen_of_hit16 (n := 11) (r := 48) (k := 33) (A := 176) (by omega)
      (by omega) (by omega) ⟨3, by omega⟩ (by omega) (by omega) ⟨11, by omega⟩ (by omega)
      h33 (fun c hc1 hc2 => hband.1 c (by omega) (by omega) (by omega)) 15 le_rfl
  -- Exact upper walks for `816 → 960 → 1008`
  have h896_lin : ∀ b, 0 < b → b ≤ 128 → value (2 ^ 11) 896 b = 896 + b := fun b hb1 hb2 => by
    simpa using value_half_sub_two_pow (m := 11) (j := 7) (b := b) (by omega) (by omega) hb1 (by simpa using hb2)
  have h960_lin : ∀ b, 0 < b → b ≤ 64 → value (2 ^ 11) 960 b = 960 + b := fun b hb1 hb2 => by
    simpa using value_half_sub_two_pow (m := 11) (j := 6) (b := b) (by omega) (by omega) hb1 (by simpa using hb2)
  have h960_48 : value (2 ^ 11) 960 48 = 1008 := h960_lin 48 (by omega) (by omega)
  have h880_hit16 : ∀ c, 880 < c → c < 896 → value (2 ^ 11) c 16 = 2 ^ 11 := by
    have hsub := hit16_sub_eight_twelve (n := 11) (M := 896) (j := 7) (by omega) (by omega) (by omega) (by norm_num)
      (fun x hx1 hx2 hne1 hne2 => by
        have : x = 885 ∨ x = 886 ∨ x = 887 ∨ x = 889 ∨ x = 890 ∨ x = 891 ∨ x = 893 ∨ x = 894 ∨ x = 895 := by omega
        rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          exact value10_of_a10Wrap (by omega) (by omega) (by omega) (by omega) (by decide))
      (value10_of_a10Wrap (by omega) (by omega) (by omega) (by omega) (by decide))
      (value10_of_a10Wrap (by omega) (by omega) (by omega) (by omega) (by decide))
      (value10_of_a10Wrap (by omega) (by omega) (by omega) (by omega) (by decide))
    intro c hc1 hc2
    by_cases h1 : c = 884; · subst h1; exact hsub.2.2
    by_cases h2 : c = 888; · subst h2; exact hsub.2.1
    by_cases h3 : c = 892; · subst h3; exact hsub.1
    have h := allRange_spec a10_880_944_hit8.1 c (by omega) (by omega)
    simp only [beq_false_of_ne h1, beq_false_of_ne h2, beq_false_of_ne h3, Bool.false_or, beq_iff_eq] at h
    exact hit_next_double (n := 10) (a := c) (r := 3) (by omega) (by omega) (by omega)
      (value10_of_a10Wrap (by omega) (by omega) (by omega) (by omega) h)
  have h944_hit16 : ∀ c, 944 < c → c < 960 → value (2 ^ 11) c 16 = 2 ^ 11 := by
    have hsub := hit16_sub_eight_twelve (n := 11) (M := 960) (j := 6) (by omega) (by omega) (by omega) (by norm_num)
      (fun x hx1 hx2 hne1 hne2 => by
        have : x = 949 ∨ x = 950 ∨ x = 951 ∨ x = 953 ∨ x = 954 ∨ x = 955 ∨ x = 957 ∨ x = 958 ∨ x = 959 := by omega
        rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          exact value10_of_a10Wrap (by omega) (by omega) (by omega) (by omega) (by decide))
      (value10_of_a10Wrap (by omega) (by omega) (by omega) (by omega) (by decide))
      (value10_of_a10Wrap (by omega) (by omega) (by omega) (by omega) (by decide))
      (value10_of_a10Wrap (by omega) (by omega) (by omega) (by omega) (by decide))
    intro c hc1 hc2
    by_cases h1 : c = 948; · subst h1; exact hsub.2.2
    by_cases h2 : c = 952; · subst h2; exact hsub.2.1
    by_cases h3 : c = 956; · subst h3; exact hsub.1
    have h := allRange_spec a10_880_944_hit8.2.1 c (by omega) (by omega)
    simp only [beq_false_of_ne h1, beq_false_of_ne h2, beq_false_of_ne h3, Bool.false_or, beq_iff_eq] at h
    exact hit_next_double (n := 10) (a := c) (r := 3) (by omega) (by omega) (by omega)
      (value10_of_a10Wrap (by omega) (by omega) (by omega) (by omega) h)
  -- `880` hits `1024` at `32` and has `FirstHit 2048 880 64`, cascading to `864` and `848` hitting `2048` at `64`!
  have h880_hit64 : value (2 ^ 11) 880 64 = 2 ^ 11 :=
    hit_next_double (n := 10) (a := 880) (r := 5) (by omega) (by omega) (by omega)
      (value10_of_a10Wrap (by omega) (by omega) (by omega) (by omega) (by decide))
  have h880_32 : value (2 ^ 11) 880 32 = 1024 := by
    have h16 : value (2 ^ 11) 880 16 = 896 :=
      (linear_prefix_of_interval_dvd (n := 11) (A := 880) (L := 16) (by omega) (by omega) (by omega)
        (fun c hc1 hc2 => ⟨16, by omega, by omega, ⟨55, by omega⟩, h880_hit16 c hc1 hc2⟩)) 16 (by omega) le_rfl
    have h17 : value (2 ^ 11) 880 17 = 1009 := by
      rw [(value_source (2 ^ 11)).next (by omega) (by omega) (by omega) (by omega), h16]
      have h896_fh := firstHit_half_sub_two_pow (m := 11) (j := 7) (by omega) (by omega)
      have hmod : value (2 ^ 11) 896 881 = value (2 ^ 11) 896 113 := by
        rw [show (881 : ℕ) = 113 + 3 * 256 by norm_num]
        exact value_add_mul_period (n := 11) (a := 896) (p := 256) (k := 3) (b := 113)
          (by omega) (by omega) (by simpa using h896_fh) (by omega) (by omega)
      rw [hmod, h896_lin 113 (by omega) (by omega)]
    exact walk_sixteen_of_hit16 (n := 11) (r := 880) (k := 17) (A := 1008) (by omega)
      (by omega) (by omega) ⟨55, by omega⟩ (by omega) (by omega) ⟨63, by omega⟩ (by omega)
      h17 stage11_sub_bands.2.2 15 le_rfl
  have h880_fh : FirstHit (2 ^ 11) 880 64 := by
    obtain ⟨p, hp⟩ := firstHit_any_row (N := 2 ^ 11) (by omega : 0 < 880) (by omega)
    obtain ⟨t, _, rfl⟩ := firstHit_eq_two_pow (by omega : 0 < 880) (by omega) hp
    have hdvd64 := (hit_iff_dvd (by omega) (by omega) hp (by omega) (by omega)).mp h880_hit64
    have hndvd32 : ¬ 2 ^ t ∣ 32 := fun h => by
      have := (hit_iff_dvd (by omega) (by omega) hp (by omega) (by omega)).mpr h; omega
    have ht : 2 ^ t = 64 := by
      have hle : t ≤ 6 := by
        by_contra hgt; push Not at hgt
        have := Nat.pow_le_pow_right (by decide : 0 < 2) hgt
        have := Nat.le_of_dvd (by omega) hdvd64; omega
      have hgt5 : 5 < t := by by_contra hle5; push Not at hle5; exact hndvd32 (pow_dvd_pow 2 hle5)
      have : t = 6 := by omega
      subst this; norm_num
    rw [ht] at hp; exact hp
  have h880_33 : 1024 < value (2 ^ 11) 880 33 := by
    have := value_strictMono_of_firstHit (by omega) (by omega) h880_fh (by omega : 0 < 32) (by omega : 32 < 33) (by omega)
    omega
  have hupper_hit32 : ∀ c, 816 ≤ c → c < 1008 → ¬ 16 ∣ c → value (2 ^ 11) c 32 = 2 ^ 11 := by
    intro c hc1 hc2 hnd
    have h := allRange_spec a10_upper_hit16 c hc1 (by omega)
    have hmod : (c % 16 == 0) = false := beq_false_of_ne (by omega)
    simp only [hmod, Bool.false_or, beq_iff_eq] at h
    exact hit_next_double (n := 10) (a := c) (r := 4) (by omega) (by omega) (by omega)
      (value10_of_a10Wrap (by omega) (by omega) (by omega) (by omega) h)
  have h864_16 : value (2 ^ 11) 864 16 = 880 :=
    (linear_prefix_of_interval_dvd (n := 11) (A := 864) (L := 16) (by omega) (by omega) (by omega)
      (fun c hc1 hc2 => ⟨32, by omega, by omega, ⟨27, by omega⟩, hupper_hit32 c (by omega) (by omega) (by omega)⟩)) 16 (by omega) le_rfl
  have h864_17 : 1024 < value (2 ^ 11) 864 17 := by
    rw [(value_source (2 ^ 11)).next (by omega) (by omega) (by omega) (by omega), h864_16,
        value_mod_of_hit (k := 6) (by omega) (by omega) (by omega) (by omega) (by omega) h880_hit64]
    exact h880_33
  have h864_hit64 : value (2 ^ 11) 864 64 = 2 ^ 11 :=
    hit_of_prev_hit_and_gt_half (n := 11) (a := 864) (k := 6) (b := 17)
      (by omega) (by omega) (by omega) (by omega)
      (value10_of_a10Wrap (by omega) (by omega) (by omega) (by omega) (by decide))
      (by omega) (by omega) h864_17
  have h848_16 : value (2 ^ 11) 848 16 = 864 := by
    have hlin := linear_prefix_of_interval_dvd (n := 11) (A := 848) (L := 16) (by omega) (by omega) (by omega)
      (fun c hc1 hc2 => ⟨16, by omega, by omega, ⟨53, by omega⟩, by
        -- Every `c ∈ (848, 864)` hits `1024` at `16`, and `864` is a barrier? Wait: `16 ∣ 848` but `32 ∤ 848`!
        -- Wait: we only need `value (2^11) 848 16 = 864`? Let's check `848 16` via `value_proj_le` or `864`!
        -- Even simpler: `864` has `value (2^11) 864 u > 1024` for `17 ≤ u ≤ 64`, and `(848, 864]` mod 64 is `17..32`!
        exact forbidden_band_hit (n := 11) (lo := 848) (B := 864) (c := c) (k := 4)
          (by omega) (by omega) (by omega) (by omega) (by omega)
          (fun u hu1 hu2 => by
            rw [value_mod_of_hit (k := 6) (by omega) (by omega) (by omega) (by omega) (by omega) h864_hit64]
            have hge17 : 17 ≤ (u - 1) % 2 ^ 6 + 1 := by omega
            have hle32 : (u - 1) % 2 ^ 6 + 1 ≤ 32 := by omega
            obtain ⟨p, hp⟩ := firstHit_any_row (N := 2 ^ 11) (by omega : 0 < 864) (by omega)
            obtain ⟨t, _, rfl⟩ := firstHit_eq_two_pow (by omega : 0 < 864) (by omega) hp
            have h32_le : 32 ≤ 2 ^ t := by
              by_contra hlt; push Not at hlt
              have ht_le4 : t ≤ 4 := by
                by_contra hgt; push Not at hgt
                have := Nat.pow_le_pow_right (by decide : 0 < 2) (show 5 ≤ t by omega); omega
              have h16 := (hit_iff_dvd (by omega) (by omega) hp (by omega) (by omega)).mpr (pow_dvd_pow 2 ht_le4)
              omega
            rcases eq_or_lt_of_le hge17 with heq | hgt
            · rw [← heq]; exact h864_17
            · rcases eq_or_lt_of_le (show (u - 1) % 2 ^ 6 + 1 ≤ 2 ^ t by omega) with heqp | hltp
              · rw [heqp, hp.2.2.1]; omega
              · exact lt_trans h864_17
                  (value_strictMono_of_firstHit (by omega) (by omega) hp (by omega : 0 < 17) hgt hltp))
          (by omega) (by omega)
          (by
            have h := allRange_spec a10_upper_hit16 c (by omega) (by omega)
            have hmod : (c % 16 == 0) = false := beq_false_of_ne (by omega)
            simp only [hmod, Bool.false_or, beq_iff_eq] at h
            exact value10_of_a10Wrap (by omega) (by omega) (by omega) (by omega) h)⟩)
    exact hlin 16 (by omega) le_rfl
  have h848_17 : 1024 < value (2 ^ 11) 848 17 := by
    rw [(value_source (2 ^ 11)).next (by omega) (by omega) (by omega) (by omega), h848_16,
        value_mod_of_hit (k := 6) (by omega) (by omega) (by omega) (by omega) (by omega) h864_hit64]
    exact h864_17
  have h848_hit64 : value (2 ^ 11) 848 64 = 2 ^ 11 :=
    hit_of_prev_hit_and_gt_half (n := 11) (a := 848) (k := 6) (b := 17)
      (by omega) (by omega) (by omega) (by omega)
      (value10_of_a10Wrap (by omega) (by omega) (by omega) (by omega) (by decide))
      (by omega) (by omega) h848_17
  have h832_lin : ∀ k, 1 ≤ k → k ≤ 64 → value (2 ^ 11) 832 k = 832 + k :=
    linear_prefix_of_interval_dvd (n := 11) (A := 832) (L := 64)
      (by omega) (by omega) (by omega) (fun c hc1 hc2 => by
        by_cases h16 : 16 ∣ c
        · have : c = 848 ∨ c = 864 ∨ c = 880 := by omega
          rcases this with rfl | rfl | rfl
          · exact ⟨64, by omega, by omega, ⟨13, by omega⟩, h848_hit64⟩
          · exact ⟨64, by omega, by omega, ⟨13, by omega⟩, h864_hit64⟩
          · exact ⟨64, by omega, by omega, ⟨13, by omega⟩, h880_hit64⟩
        · exact ⟨32, by omega, by omega, ⟨26, by omega⟩, hupper_hit32 c (by omega) (by omega) h16⟩)
  have h832_49 : value (2 ^ 11) 832 49 = 881 := h832_lin 49 (by omega) (by omega)
  have h832_64 : value (2 ^ 11) 832 64 = 896 := h832_lin 64 (by omega) le_rfl
  -- Now `831 → 828 → 824 → 820 → 819` all hit `2048` at `16`, giving `value 2048 816 16 = 832`!
  have h831_hit8 : value (2 ^ 11) 831 8 = 2 ^ 11 :=
    hit_next_double (n := 10) (a := 831) (r := 2) (by omega) (by omega) (by omega)
      (value10_of_a10Wrap (by omega) (by omega) (by omega) (by omega) (by decide))
  have h831_4 : value (2 ^ 11) 831 4 = 1024 := by
    have h1 : value (2 ^ 11) 831 1 = 832 := (value_source (2 ^ 11)).first (by omega) (by omega)
    have h832_hit256 : value (2 ^ 11) 832 256 = 2 ^ 11 :=
      hit_next_double (n := 10) (a := 832) (r := 7) (by omega) (by omega) (by omega)
        (value10_of_a10Wrap (by omega) (by omega) (by omega) (by omega) (by decide))
    have h2 : value (2 ^ 11) 831 2 = 896 := by
      rw [(value_source (2 ^ 11)).next (by omega) (by omega) (by omega) (by omega), h1,
          value_mod_of_hit (k := 8) (by omega) (by omega) (by omega) (by omega) (by omega) h832_hit256]
      exact h832_64
    have h3 : value (2 ^ 11) 831 3 = 960 := by
      rw [(value_source (2 ^ 11)).next (by omega) (by omega) (by omega) (by omega), h2]
      have h896_fh := firstHit_half_sub_two_pow (m := 11) (j := 7) (by omega) (by omega)
      have hmod : value (2 ^ 11) 896 832 = value (2 ^ 11) 896 64 := by
        rw [show (832 : ℕ) = 64 + 3 * 256 by norm_num]
        exact value_add_mul_period (n := 11) (a := 896) (p := 256) (k := 3) (b := 64)
          (by omega) (by omega) (by simpa using h896_fh) (by omega) (by omega)
      rw [hmod, h896_lin 64 (by omega) (by omega)]
    rw [(value_source (2 ^ 11)).next (by omega) (by omega) (by omega) (by omega), h3]
    have h960_fh := firstHit_half_sub_two_pow (m := 11) (j := 6) (by omega) (by omega)
    have hmod : value (2 ^ 11) 960 832 = value (2 ^ 11) 960 64 := by
      rw [show (832 : ℕ) = 64 + 6 * 128 by norm_num]
      exact value_add_mul_period (n := 11) (a := 960) (p := 128) (k := 6) (b := 64)
        (by omega) (by omega) (by simpa using h960_fh) (by omega) (by omega)
    rw [hmod, h960_lin 64 (by omega) (by omega)]
  have h831_5 : 1024 < value (2 ^ 11) 831 5 := by
    obtain ⟨p, hp⟩ := firstHit_any_row (N := 2 ^ 11) (by omega : 0 < 831) (by omega)
    obtain ⟨t, _, rfl⟩ := firstHit_eq_two_pow (by omega : 0 < 831) (by omega) hp
    have hdvd8 := (hit_iff_dvd (by omega) (by omega) hp (by omega) (by omega)).mp h831_hit8
    have hndvd4 : ¬ 2 ^ t ∣ 4 := fun h => by
      have := (hit_iff_dvd (by omega) (by omega) hp (by omega) (by omega)).mpr h; omega
    have ht : 2 ^ t = 8 := by
      have hle : t ≤ 3 := by
        by_contra hgt; push Not at hgt
        have := Nat.pow_le_pow_right (by decide : 0 < 2) hgt
        have := Nat.le_of_dvd (by omega) hdvd8; omega
      have hgt2 : 2 < t := by by_contra hle2; push Not at hle2; exact hndvd4 (pow_dvd_pow 2 hle2)
      have : t = 3 := by omega
      subst this; norm_num
    rw [ht] at hp
    have := value_strictMono_of_firstHit (by omega) (by omega) hp (by omega : 0 < 4) (by omega : 4 < 5) (by omega)
    omega
  have h828_3 : value (2 ^ 11) 828 3 = 831 :=
    (linear_prefix_of_interval_dvd (n := 11) (A := 828) (L := 3) (by omega) (by omega) (by omega)
      (fun c hc1 hc2 => by
        have : c = 829 ∨ c = 830 := by omega
        rcases this with rfl | rfl <;>
          exact ⟨4, by omega, by omega, ⟨207, by omega⟩, hit4_of_a10_hit2 (by omega) (by omega)
            (value10_of_a10Wrap (by omega) (by omega) (by omega) (by omega) (by decide))⟩)) 3 (by omega) le_rfl
  have h828_4 : 1024 < value (2 ^ 11) 828 4 := by
    rw [(value_source (2 ^ 11)).next (by omega) (by omega) (by omega) (by omega), h828_3,
        value_mod_of_hit (k := 3) (by omega) (by omega) (by omega) (by omega) (by omega) h831_hit8]
    exact h831_5
  have h828_hit16 : value (2 ^ 11) 828 16 = 2 ^ 11 :=
    hit_of_prev_hit_and_gt_half (n := 11) (a := 828) (k := 4) (b := 4)
      (by omega) (by omega) (by omega) (by omega)
      (value10_of_a10Wrap (by omega) (by omega) (by omega) (by omega) (by decide))
      (by omega) (by omega) h828_4
  have h828_gt : ∀ u, 820 < u → u ≤ 828 → 1024 < value (2 ^ 11) 828 u := by
    intro u hu1 hu2
    rw [value_mod_of_hit (k := 4) (by omega) (by omega) (by omega) (by omega) (by omega) h828_hit16]
    have hge5 : 5 ≤ (u - 1) % 2 ^ 4 + 1 := by omega
    have hle12 : (u - 1) % 2 ^ 4 + 1 ≤ 12 := by omega
    obtain ⟨p, hp⟩ := firstHit_any_row (N := 2 ^ 11) (by omega : 0 < 828) (by omega)
    obtain ⟨t, _, rfl⟩ := firstHit_eq_two_pow (by omega : 0 < 828) (by omega) hp
    have hdvd16 := (hit_iff_dvd (by omega) (by omega) hp (by omega) (by omega)).mp h828_hit16
    have hndvd8 : ¬ 2 ^ t ∣ 8 := fun h => by
      have h8 := (hit_iff_dvd (by omega) (by omega) hp (by omega) (by omega)).mpr h
      have hproj := value_proj_le (m := 10) (n := 11) (a := 828) (b := 8) (by omega)
        (by omega) (by omega) (by omega) (by omega)
      have ha10 : 828 ≤ 2 ^ 10 := by omega
      have hb10 : 8 ≤ 2 ^ 10 := by omega
      rw [h8, positiveResidue_identity (by omega : 0 < 828) ha10,
          positiveResidue_identity (by omega : 0 < 8) hb10] at hproj
      have h10 : value (2 ^ 10) 828 8 < 1024 := by
        rw [← a10Wrap_eq_value 828 (by omega) (by omega) 8 (by omega) (by omega)]; decide
      have : PositiveResidue (2 ^ 10) (2 ^ 11) = 1024 := by decide
      omega
    have ht : 2 ^ t = 16 := by
      have hle : t ≤ 4 := by
        by_contra hgt; push Not at hgt
        have := Nat.pow_le_pow_right (by decide : 0 < 2) hgt
        have := Nat.le_of_dvd (by omega) hdvd16; omega
      have hgt3 : 3 < t := by by_contra hle3; push Not at hle3; exact hndvd8 (pow_dvd_pow 2 hle3)
      have : t = 4 := by omega
      subst this; norm_num
    rw [ht] at hp
    exact lt_trans h828_4
      (value_strictMono_of_firstHit (by omega) (by omega) hp (by omega : 0 < 4) (by omega) (by omega))
  have h824_hit16 : value (2 ^ 11) 824 16 = 2 ^ 11 :=
    forbidden_band_hit (n := 11) (lo := 820) (B := 828) (c := 824) (k := 4)
      (by omega) (by omega) (by omega) (by omega) (by omega) h828_gt (by omega) (by omega)
      (value10_of_a10Wrap (by omega) (by omega) (by omega) (by omega) (by decide))
  have h820_hit16 : value (2 ^ 11) 820 16 = 2 ^ 11 :=
    forbidden_band_hit (n := 11) (lo := 820) (B := 828) (c := 820) (k := 4)
      (by omega) (by omega) (by omega) (by omega) (by omega) h828_gt (by omega) (by omega)
      (value10_of_a10Wrap (by omega) (by omega) (by omega) (by omega) (by decide))
  have h819_hit16 : value (2 ^ 11) 819 16 = 2 ^ 11 := by
    have h1 : value (2 ^ 11) 819 1 = 820 := (value_source (2 ^ 11)).first (by omega) (by omega)
    have h2 : value (2 ^ 11) 819 2 = 824 := by
      have h820_4 : value (2 ^ 11) 820 4 = 824 :=
        (linear_prefix_of_interval_dvd (n := 11) (A := 820) (L := 4) (by omega) (by omega) (by omega)
          (fun c hc1 hc2 => by
            have : c = 821 ∨ c = 822 ∨ c = 823 := by omega
            rcases this with rfl | rfl | rfl <;>
              exact ⟨4, by omega, by omega, ⟨205, by omega⟩, hit4_of_a10_hit2 (by omega) (by omega)
                (value10_of_a10Wrap (by omega) (by omega) (by omega) (by omega) (by decide))⟩)) 4 (by omega) le_rfl
      rw [(value_source (2 ^ 11)).next (by omega) (by omega) (by omega) (by omega), h1,
          value_mod_of_hit (k := 4) (by omega) (by omega) (by omega) (by omega) (by omega) h820_hit16]
      exact h820_4
    have h3 : value (2 ^ 11) 819 3 = 828 := by
      have h824_4 : value (2 ^ 11) 824 4 = 828 :=
        (linear_prefix_of_interval_dvd (n := 11) (A := 824) (L := 4) (by omega) (by omega) (by omega)
          (fun c hc1 hc2 => by
            have : c = 825 ∨ c = 826 ∨ c = 827 := by omega
            rcases this with rfl | rfl | rfl <;>
              exact ⟨4, by omega, by omega, ⟨206, by omega⟩, hit4_of_a10_hit2 (by omega) (by omega)
                (value10_of_a10Wrap (by omega) (by omega) (by omega) (by omega) (by decide))⟩)) 4 (by omega) le_rfl
      rw [(value_source (2 ^ 11)).next (by omega) (by omega) (by omega) (by omega), h2,
          value_mod_of_hit (k := 4) (by omega) (by omega) (by omega) (by omega) (by omega) h824_hit16]
      exact h824_4
    have h4 : 1024 < value (2 ^ 11) 819 4 := by
      rw [(value_source (2 ^ 11)).next (by omega) (by omega) (by omega) (by omega), h3,
          value_mod_of_hit (k := 4) (by omega) (by omega) (by omega) (by omega) (by omega) h828_hit16]
      exact h828_4
    exact hit_of_prev_hit_and_gt_half (n := 11) (a := 819) (k := 4) (b := 4)
      (by omega) (by omega) (by omega) (by omega)
      (value10_of_a10Wrap (by omega) (by omega) (by omega) (by omega) (by decide))
      (by omega) (by omega) h4
  have h816_hit16 : ∀ c, 816 < c → c < 832 → value (2 ^ 11) c 16 = 2 ^ 11 := by
    intro c hc1 hc2
    by_cases h1 : c = 819; · subst h1; exact h819_hit16
    by_cases h2 : c = 820; · subst h2; exact h820_hit16
    by_cases h3 : c = 824; · subst h3; exact h824_hit16
    by_cases h4 : c = 828; · subst h4; exact h828_hit16
    have h := allRange_spec a10_880_944_hit8.2.2 c (by omega) (by omega)
    simp only [beq_false_of_ne h1, beq_false_of_ne h2, beq_false_of_ne h3, beq_false_of_ne h4,
      Bool.false_or, beq_iff_eq] at h
    exact hit_next_double (n := 10) (a := c) (r := 3) (by omega) (by omega) (by omega)
      (value10_of_a10Wrap (by omega) (by omega) (by omega) (by omega) h)
  have h816_48 : value (2 ^ 11) 816 48 = 960 := by
    have h16 : value (2 ^ 11) 816 16 = 832 :=
      (linear_prefix_of_interval_dvd (n := 11) (A := 816) (L := 16) (by omega) (by omega) (by omega)
        (fun c hc1 hc2 => ⟨16, by omega, by omega, ⟨51, by omega⟩, h816_hit16 c hc1 hc2⟩)) 16 (by omega) le_rfl
    have h17 : value (2 ^ 11) 816 17 = 881 := by
      rw [(value_source (2 ^ 11)).next (by omega) (by omega) (by omega) (by omega), h16]
      have h832_mod : value (2 ^ 11) 832 817 = value (2 ^ 11) 832 49 := by
        have h832_256 : value (2 ^ 11) 832 256 = 2 ^ 11 :=
          hit_next_double (n := 10) (a := 832) (r := 7) (by omega) (by omega) (by omega)
            (value10_of_a10Wrap (by omega) (by omega) (by omega) (by omega) (by decide))
        rw [value_mod_of_hit (k := 8) (by omega) (by omega) (by omega) (by omega) (by omega) h832_256]
      rw [h832_mod, h832_49]
    have h32 : value (2 ^ 11) 816 32 = 896 :=
      walk_sixteen_of_hit16 (n := 11) (r := 816) (k := 17) (A := 880) (by omega)
        (by omega) (by omega) ⟨51, by omega⟩ (by omega) (by omega) ⟨55, by omega⟩ (by omega)
        h17 h880_hit16 15 le_rfl
    have h33 : value (2 ^ 11) 816 33 = 945 := by
      rw [(value_source (2 ^ 11)).next (by omega) (by omega) (by omega) (by omega), h32]
      have h896_fh := firstHit_half_sub_two_pow (m := 11) (j := 7) (by omega) (by omega)
      have h896_mod : value (2 ^ 11) 896 817 = value (2 ^ 11) 896 49 := by
        rw [show (817 : ℕ) = 49 + 3 * 256 by norm_num]
        exact value_add_mul_period (n := 11) (a := 896) (p := 256) (k := 3) (b := 49)
          (by omega) (by omega) (by simpa using h896_fh) (by omega) (by omega)
      rw [h896_mod, h896_lin 49 (by omega) (by omega)]
    exact walk_sixteen_of_hit16 (n := 11) (r := 816) (k := 33) (A := 944) (by omega)
      (by omega) (by omega) ⟨51, by omega⟩ (by omega) (by omega) ⟨59, by omega⟩ (by omega)
      h33 h944_hit16 15 le_rfl
  -- Row `47`: `[48, 192, 240, 768, 816, 960, 1008, 1024]`, `FirstHit 2048 47 16`!
  have h47_1 : value (2 ^ 11) 47 1 = 48 := (value_source (2 ^ 11)).first (by omega) (by omega)
  have h47_2 : value (2 ^ 11) 47 2 = 192 := by
    rw [(value_source (2 ^ 11)).next (by omega) (by omega) (by omega) (by omega), h47_1, h48_48]
  have h47_3 : value (2 ^ 11) 47 3 = 240 := by
    rw [(value_source (2 ^ 11)).next (by omega) (by omega) (by omega) (by omega), h47_2, hband.2.2.2.1]
  have h47_4 : value (2 ^ 11) 47 4 = 768 := by
    rw [(value_source (2 ^ 11)).next (by omega) (by omega) (by omega) (by omega), h47_3, stage11_row240_barrier.2.1]
  have h47_5 : value (2 ^ 11) 47 5 = 816 := by
    rw [(value_source (2 ^ 11)).next (by omega) (by omega) (by omega) (by omega), h47_4]
    simpa using value_half_sub_two_pow (m := 11) (j := 8) (b := 48) (by omega) (by omega) (by omega) (by omega)
  have h47_6 : value (2 ^ 11) 47 6 = 960 := by
    rw [(value_source (2 ^ 11)).next (by omega) (by omega) (by omega) (by omega), h47_5, h816_48]
  have h47_7 : value (2 ^ 11) 47 7 = 1008 := by
    rw [(value_source (2 ^ 11)).next (by omega) (by omega) (by omega) (by omega), h47_6, h960_48]
  have h47_8 : value (2 ^ 11) 47 8 = 1024 := by
    rw [(value_source (2 ^ 11)).next (by omega) (by omega) (by omega) (by omega), h47_7]
    have h1008_fh := firstHit_half_sub_two_pow (m := 11) (j := 4) (by omega) (by omega)
    have h1008_val := value_half_sub_two_pow (m := 11) (j := 4) (b := 16) (by omega) (by omega) (by omega) (by omega)
    have h1008_mod : value (2 ^ 11) 1008 48 = value (2 ^ 11) 1008 16 := by
      rw [show (48 : ℕ) = 16 + 1 * 32 by norm_num]
      exact value_add_mul_period (n := 11) (a := 1008) (p := 32) (k := 1) (b := 16)
        (by omega) (by omega) (by simpa using h1008_fh) (by omega) (by omega)
    rw [h1008_mod]; simpa using h1008_val
  have h47_hit16 : value (2 ^ 11) 47 16 = 2 ^ 11 :=
    hit_next_double (n := 10) (a := 47) (r := 3) (by omega) (by omega) (by omega)
      (value10_of_a10Wrap (by omega) (by omega) (by omega) (by omega) (by decide))
  have h47_fh : FirstHit (2 ^ 11) 47 16 := by
    obtain ⟨p, hp⟩ := firstHit_any_row (N := 2 ^ 11) (by omega : 0 < 47) (by omega)
    obtain ⟨t, _, rfl⟩ := firstHit_eq_two_pow (by omega : 0 < 47) (by omega) hp
    have hdvd16 := (hit_iff_dvd (by omega) (by omega) hp (by omega) (by omega)).mp h47_hit16
    have hndvd8 : ¬ 2 ^ t ∣ 8 := fun h => by
      have := (hit_iff_dvd (by omega) (by omega) hp (by omega) (by omega)).mpr h; omega
    have ht : 2 ^ t = 16 := by
      have hle : t ≤ 4 := by
        by_contra hgt; push Not at hgt
        have := Nat.pow_le_pow_right (by decide : 0 < 2) hgt
        have := Nat.le_of_dvd (by omega) hdvd16; omega
      have hgt3 : 3 < t := by by_contra hle3; push Not at hle3; exact hndvd8 (pow_dvd_pow 2 hle3)
      have : t = 4 := by omega
      subst this; norm_num
    rw [ht] at hp; exact hp
  -- Row `44`, `40`, `36`, `35`
  have h44_3 : value (2 ^ 11) 44 3 = 47 := by
    have hlin := linear_prefix_of_interval_dvd (n := 11) (A := 44) (L := 3)
      (by omega) (by omega) (by omega) (fun c hc1 hc2 => by
        have : c = 45 ∨ c = 46 := by omega
        rcases this with rfl | rfl <;>
          exact ⟨4, by omega, by omega, ⟨11, by omega⟩, hit4_of_a10_hit2 (by omega) (by omega)
            (value10_of_a10Wrap (by omega) (by omega) (by omega) (by omega) (by decide))⟩)
    exact hlin 3 (by omega) le_rfl
  have h44_4 : 1024 < value (2 ^ 11) 44 4 := by
    rw [(value_source (2 ^ 11)).next (by omega) (by omega) (by omega) (by omega), h44_3,
        value_mod_of_hit (k := 4) (by omega) (by omega) (by omega) (by omega) (by omega) h47_hit16]
    have hmono := value_strictMono_of_firstHit (by omega) (by omega) h47_fh (by omega : 0 < 8) (by omega : 8 < 13) (by omega)
    omega
  have h44_hit16 : value (2 ^ 11) 44 16 = 2 ^ 11 :=
    hit_of_prev_hit_and_gt_half (n := 11) (a := 44) (k := 4) (b := 4)
      (by omega) (by omega) (by omega) (by omega)
      (value10_of_a10Wrap (by omega) (by omega) (by omega) (by omega) (by decide))
      (by omega) (by omega) h44_4
  have h44_fh : FirstHit (2 ^ 11) 44 16 := by
    obtain ⟨p, hp⟩ := firstHit_any_row (N := 2 ^ 11) (by omega : 0 < 44) (by omega)
    obtain ⟨t, _, rfl⟩ := firstHit_eq_two_pow (by omega : 0 < 44) (by omega) hp
    have hdvd16 := (hit_iff_dvd (by omega) (by omega) hp (by omega) (by omega)).mp h44_hit16
    have hndvd8 : ¬ 2 ^ t ∣ 8 := fun h => by
      have h8 := (hit_iff_dvd (by omega) (by omega) hp (by omega) (by omega)).mpr h
      have hproj := value_proj_le (m := 10) (n := 11) (a := 44) (b := 8) (by omega)
        (by omega) (by omega) (by omega) (by omega)
      have ha10 : 44 ≤ 2 ^ 10 := by omega
      have hb10 : 8 ≤ 2 ^ 10 := by omega
      rw [h8, positiveResidue_identity (by omega : 0 < 44) ha10,
          positiveResidue_identity (by omega : 0 < 8) hb10] at hproj
      have h10 : value (2 ^ 10) 44 8 < 1024 := by
        rw [← a10Wrap_eq_value 44 (by omega) (by omega) 8 (by omega) (by omega)]; decide
      have : PositiveResidue (2 ^ 10) (2 ^ 11) = 1024 := by decide
      omega
    have ht : 2 ^ t = 16 := by
      have hle : t ≤ 4 := by
        by_contra hgt; push Not at hgt
        have := Nat.pow_le_pow_right (by decide : 0 < 2) hgt
        have := Nat.le_of_dvd (by omega) hdvd16; omega
      have hgt3 : 3 < t := by by_contra hle3; push Not at hle3; exact hndvd8 (pow_dvd_pow 2 hle3)
      have : t = 4 := by omega
      subst this; norm_num
    rw [ht] at hp; exact hp
  have h40_4 : value (2 ^ 11) 40 4 = 44 := by
    have hlin := linear_prefix_of_interval_dvd (n := 11) (A := 40) (L := 4)
      (by omega) (by omega) (by omega) (fun c hc1 hc2 => by
        have h := allRange_spec a10_interval_hit4_32 c (by omega) (by omega)
        have hne : c ≠ 33 ∧ c ≠ 34 ∧ c ≠ 35 ∧ c ≠ 36 ∧ c ≠ 40 ∧ c ≠ 44 ∧ c ≠ 47 := by omega
        simp only [beq_false_of_ne hne.1, beq_false_of_ne hne.2.1, beq_false_of_ne hne.2.2.1,
          beq_false_of_ne hne.2.2.2.1, beq_false_of_ne hne.2.2.2.2.1,
          beq_false_of_ne hne.2.2.2.2.2.1, beq_false_of_ne hne.2.2.2.2.2.2,
          Bool.false_or, beq_iff_eq] at h
        exact ⟨8, by omega, by omega, ⟨5, by omega⟩,
          hit_next_double (n := 10) (a := c) (r := 2) (by omega) (by omega) (by omega)
            (value10_of_a10Wrap (by omega) (by omega) (by omega) (by omega) h)⟩)
    exact hlin 4 (by omega) le_rfl
  have h40_5 : 1024 < value (2 ^ 11) 40 5 := by
    rw [(value_source (2 ^ 11)).next (by omega) (by omega) (by omega) (by omega), h40_4,
        value_mod_of_hit (k := 4) (by omega) (by omega) (by omega) (by omega) (by omega) h44_hit16]
    have hmono := value_strictMono_of_firstHit (by omega) (by omega) h44_fh (by omega : 0 < 4) (by omega : 4 < 9) (by omega)
    omega
  have h40_hit16 : value (2 ^ 11) 40 16 = 2 ^ 11 :=
    hit_of_prev_hit_and_gt_half (n := 11) (a := 40) (k := 4) (b := 5)
      (by omega) (by omega) (by omega) (by omega)
      (value10_of_a10Wrap (by omega) (by omega) (by omega) (by omega) (by decide))
      (by omega) (by omega) h40_5
  have h36_4 : value (2 ^ 11) 36 4 = 40 := by
    have hlin := linear_prefix_of_interval_dvd (n := 11) (A := 36) (L := 4)
      (by omega) (by omega) (by omega) (fun c hc1 hc2 => by
        have : c = 37 ∨ c = 38 ∨ c = 39 := by omega
        rcases this with rfl | rfl | rfl <;>
          exact ⟨4, by omega, by omega, ⟨9, by omega⟩, hit4_of_a10_hit2 (by omega) (by omega)
            (value10_of_a10Wrap (by omega) (by omega) (by omega) (by omega) (by decide))⟩)
    exact hlin 4 (by omega) le_rfl
  have h36_5 : 1024 < value (2 ^ 11) 36 5 := by
    rw [(value_source (2 ^ 11)).next (by omega) (by omega) (by omega) (by omega), h36_4,
        value_mod_of_hit (k := 4) (by omega) (by omega) (by omega) (by omega) (by omega) h40_hit16]
    exact h40_5
  have h36_hit16 : value (2 ^ 11) 36 16 = 2 ^ 11 :=
    hit_of_prev_hit_and_gt_half (n := 11) (a := 36) (k := 4) (b := 5)
      (by omega) (by omega) (by omega) (by omega)
      (value10_of_a10Wrap (by omega) (by omega) (by omega) (by omega) (by decide))
      (by omega) (by omega) h36_5
  have h35_1 : value (2 ^ 11) 35 1 = 36 := (value_source (2 ^ 11)).first (by omega) (by omega)
  have h35_2 : value (2 ^ 11) 35 2 = 40 := by
    rw [(value_source (2 ^ 11)).next (by omega) (by omega) (by omega) (by omega), h35_1,
        value_mod_of_hit (k := 4) (by omega) (by omega) (by omega) (by omega) (by omega) h36_hit16]
    exact h36_4
  have h35_3 : value (2 ^ 11) 35 3 = 44 := by
    rw [(value_source (2 ^ 11)).next (by omega) (by omega) (by omega) (by omega), h35_2,
        value_mod_of_hit (k := 4) (by omega) (by omega) (by omega) (by omega) (by omega) h40_hit16]
    exact h40_4
  have h35_4 : 1024 < value (2 ^ 11) 35 4 := by
    rw [(value_source (2 ^ 11)).next (by omega) (by omega) (by omega) (by omega), h35_3,
        value_mod_of_hit (k := 4) (by omega) (by omega) (by omega) (by omega) (by omega) h44_hit16]
    exact h44_4
  have h35_hit16 : value (2 ^ 11) 35 16 = 2 ^ 11 :=
    hit_of_prev_hit_and_gt_half (n := 11) (a := 35) (k := 4) (b := 4)
      (by omega) (by omega) (by omega) (by omega)
      (value10_of_a10Wrap (by omega) (by omega) (by omega) (by omega) (by decide))
      (by omega) (by omega) h35_4
  -- Row `34`: `[35, 44, 47, 240, 755, 764, 767, 1792 > 1024]`
  have h34_1 : value (2 ^ 11) 34 1 = 35 := (value_source (2 ^ 11)).first (by omega) (by omega)
  have h34_2 : value (2 ^ 11) 34 2 = 44 := by
    rw [(value_source (2 ^ 11)).next (by omega) (by omega) (by omega) (by omega), h34_1,
        value_mod_of_hit (k := 4) (by omega) (by omega) (by omega) (by omega) (by omega) h35_hit16]
    exact h35_3
  have h34_3 : value (2 ^ 11) 34 3 = 47 := by
    rw [(value_source (2 ^ 11)).next (by omega) (by omega) (by omega) (by omega), h34_2,
        value_mod_of_hit (k := 4) (by omega) (by omega) (by omega) (by omega) (by omega) h44_hit16]
    exact h44_3
  have h34_4 : value (2 ^ 11) 34 4 = 240 := by
    rw [(value_source (2 ^ 11)).next (by omega) (by omega) (by omega) (by omega), h34_3,
        value_mod_of_hit (k := 4) (by omega) (by omega) (by omega) (by omega) (by omega) h47_hit16]
    exact h47_3
  have h34_5 : value (2 ^ 11) 34 5 = 755 := by
    rw [(value_source (2 ^ 11)).next (by omega) (by omega) (by omega) (by omega), h34_4]
    have h240_33 : value (2 ^ 11) 240 33 = 753 := by
      rw [(value_source (2 ^ 11)).next (by omega) (by omega) (by omega) (by omega), stage11_row240_barrier.1]
      simpa using value_quarter_row (n := 11) (b := 241) (by omega) (by omega) (by omega)
    exact walk_sixteen_of_hit16 (n := 11) (r := 240) (k := 33) (A := 752) (by omega)
      (by omega) (by omega) ⟨15, by omega⟩ (by omega) (by omega) ⟨47, by omega⟩ (by omega)
      h240_33 stage11_sub_bands.2.1 2 (by omega)
  have h764_3 : value (2 ^ 11) 764 3 = 767 := by
    have hlin := linear_prefix_of_interval_dvd (n := 11) (A := 764) (L := 3)
      (by omega) (by omega) (by omega) (fun c hc1 hc2 => by
        have : c = 765 ∨ c = 766 := by omega
        rcases this with rfl | rfl <;>
          exact ⟨4, by omega, by omega, ⟨191, by omega⟩, hit4_of_a10_hit2 (by omega) (by omega)
            (value10_of_a10Wrap (by omega) (by omega) (by omega) (by omega) (by decide))⟩)
    exact hlin 3 (by omega) le_rfl
  have h760_4 : value (2 ^ 11) 760 4 = 764 := by
    have hlin := linear_prefix_of_interval_dvd (n := 11) (A := 760) (L := 4)
      (by omega) (by omega) (by omega) (fun c hc1 hc2 => by
        have : c = 761 ∨ c = 762 ∨ c = 763 := by omega
        rcases this with rfl | rfl | rfl <;>
          exact ⟨4, by omega, by omega, ⟨190, by omega⟩, hit4_of_a10_hit2 (by omega) (by omega)
            (value10_of_a10Wrap (by omega) (by omega) (by omega) (by omega) (by decide))⟩)
    exact hlin 4 (by omega) le_rfl
  have h756_4 : value (2 ^ 11) 756 4 = 760 := by
    have hlin := linear_prefix_of_interval_dvd (n := 11) (A := 756) (L := 4)
      (by omega) (by omega) (by omega) (fun c hc1 hc2 => by
        have : c = 757 ∨ c = 758 ∨ c = 759 := by omega
        rcases this with rfl | rfl | rfl <;>
          exact ⟨4, by omega, by omega, ⟨189, by omega⟩, hit4_of_a10_hit2 (by omega) (by omega)
            (value10_of_a10Wrap (by omega) (by omega) (by omega) (by omega) (by decide))⟩)
    exact hlin 4 (by omega) le_rfl
  have h755_3 : value (2 ^ 11) 755 3 = 764 := by
    have h1 : value (2 ^ 11) 755 1 = 756 := (value_source (2 ^ 11)).first (by omega) (by omega)
    have h2 : value (2 ^ 11) 755 2 = 760 := by
      rw [(value_source (2 ^ 11)).next (by omega) (by omega) (by omega) (by omega), h1,
          value_mod_of_hit (k := 4) (by omega) (by omega) (by omega) (by omega) (by omega)
            (stage11_sub_bands.2.1 756 (by omega) (by omega))]
      exact h756_4
    rw [(value_source (2 ^ 11)).next (by omega) (by omega) (by omega) (by omega), h2,
        value_mod_of_hit (k := 4) (by omega) (by omega) (by omega) (by omega) (by omega)
          (stage11_sub_bands.2.1 760 (by omega) (by omega))]
    exact h760_4
  have h34_6 : value (2 ^ 11) 34 6 = 764 := by
    rw [(value_source (2 ^ 11)).next (by omega) (by omega) (by omega) (by omega), h34_5,
        value_mod_of_hit (k := 4) (by omega) (by omega) (by omega) (by omega) (by omega)
          (stage11_sub_bands.2.1 755 (by omega) (by omega))]
    exact h755_3
  have h34_7 : value (2 ^ 11) 34 7 = 767 := by
    rw [(value_source (2 ^ 11)).next (by omega) (by omega) (by omega) (by omega), h34_6,
        value_mod_of_hit (k := 4) (by omega) (by omega) (by omega) (by omega) (by omega)
          (stage11_sub_bands.2.1 764 (by omega) (by omega))]
    exact h764_3
  have h767_3 : value (2 ^ 11) 767 3 = 1792 := by
    have h1 : value (2 ^ 11) 767 1 = 768 := (value_source (2 ^ 11)).first (by omega) (by omega)
    have h2 : value (2 ^ 11) 767 2 = 1024 := by
      rw [(value_source (2 ^ 11)).next (by omega) (by omega) (by omega) (by omega), h1]
      have hfh := firstHit_half_sub_two_pow (m := 11) (j := 8) (by omega) (by omega)
      have hval := value_half_sub_two_pow (m := 11) (j := 8) (b := 256) (by omega) (by omega) (by omega) (by omega)
      rw [show (768 : ℕ) = 256 + 1 * 512 by norm_num,
          value_add_mul_period (n := 11) (a := 768) (p := 512) (k := 1) (b := 256)
            (by omega) (by omega) (by simpa using hfh) (by omega) (by omega)]
      simpa using hval
    rw [(value_source (2 ^ 11)).next (by omega) (by omega) (by omega) (by omega), h2]
    simpa using value_half_row (n := 11) (b := 768) (by omega) (by omega) (by omega)
  have h34_8 : value (2 ^ 11) 34 8 = 1792 := by
    rw [(value_source (2 ^ 11)).next (by omega) (by omega) (by omega) (by omega), h34_7]
    have h767_hit4 : value (2 ^ 11) 767 4 = 2 ^ 11 :=
      hit4_of_a10_hit2 (by omega) (by omega)
        (value10_of_a10Wrap (by omega) (by omega) (by omega) (by omega) (by decide))
    rw [value_mod_of_hit (k := 2) (by omega) (by omega) (by omega) (by omega) (by omega) h767_hit4]
    exact h767_3
  have h34_hit16 : value (2 ^ 11) 34 16 = 2 ^ 11 :=
    hit_of_prev_hit_and_gt_half (n := 11) (a := 34) (k := 4) (b := 8)
      (by omega) (by omega) (by omega) (by omega)
      (value10_of_a10Wrap (by omega) (by omega) (by omega) (by omega) (by decide))
      (by omega) (by omega) (by omega)
  have h33_hit16 : value (2 ^ 11) 33 16 = 2 ^ 11 :=
    hit_next_double (n := 10) (a := 33) (r := 3) (by omega) (by omega) (by omega)
      (value10_of_a10Wrap (by omega) (by omega) (by omega) (by omega) (by decide))
  have hall : ∀ c, 32 < c → c < 48 → value (2 ^ 11) c 16 = 2 ^ 11 := by
    intro c hc1 hc2
    by_cases h1 : c = 33; · subst h1; exact h33_hit16
    by_cases h2 : c = 34; · subst h2; exact h34_hit16
    by_cases h3 : c = 35; · subst h3; exact h35_hit16
    by_cases h4 : c = 36; · subst h4; exact h36_hit16
    by_cases h5 : c = 40; · subst h5; exact h40_hit16
    by_cases h6 : c = 44; · subst h6; exact h44_hit16
    by_cases h7 : c = 47; · subst h7; exact h47_hit16
    have h := allRange_spec a10_interval_hit4_32 c (by omega) (by omega)
    simp only [beq_false_of_ne h1, beq_false_of_ne h2, beq_false_of_ne h3,
      beq_false_of_ne h4, beq_false_of_ne h5, beq_false_of_ne h6, beq_false_of_ne h7,
      Bool.false_or, beq_iff_eq] at h
    exact hit16_of_a10_hit4 (Or.inl rfl) (by omega) (by omega)
      (value10_of_a10Wrap (by omega) (by omega) (by omega) (by omega) h)
  refine ⟨hall, ?_⟩
  have hlin := linear_prefix_of_interval_dvd (n := 11) (A := 32) (L := 16)
    (by omega) (by omega) (by omega) (fun c hc1 hc2 =>
      ⟨16, by omega, by omega, ⟨2, by omega⟩, hall c hc1 hc2⟩)
  exact hlin 16 (by omega) le_rfl

/-- Stage 11, Block `a = 1` (`[16, 32)`): all non-multiples of 16 hit `2048` at `16`,
    and `value 2048 16 16 = 32`. -/
private theorem stage11_block1 :
    (∀ c, 16 < c → c < 32 → value (2 ^ 11) c 16 = 2 ^ 11) ∧
    value (2 ^ 11) 16 16 = 32 := by
  have hband := stage11_band48_240
  have h224_17 : 1024 < value (2 ^ 11) 224 17 := by
    rw [(value_source (2 ^ 11)).next (by omega) (by omega) (by omega) (by omega),
        hband.2 14 (by omega) (by omega)]
    exact stage11_row240_barrier.2.2.2 225 (by omega) (by omega)
  have h224_ge64 : ∀ p, FirstHit (2 ^ 11) 224 p → 64 ≤ p := by
    intro p hp
    obtain ⟨t, _, rfl⟩ := firstHit_eq_two_pow (by omega : 0 < 224) (by omega) hp
    by_contra hlt; push Not at hlt
    have ht_le5 : t ≤ 5 := by
      by_contra hgt; push Not at hgt
      have := Nat.pow_le_pow_right (by decide : 0 < 2) hgt; omega
    have hhit32 : value (2 ^ 11) 224 32 = 2 ^ 11 :=
      (hit_iff_dvd (by omega) (by omega) hp (by omega) (by omega)).mpr (pow_dvd_pow 2 ht_le5)
    have hproj := value_proj_le (m := 10) (n := 11) (a := 224) (b := 32) (by omega)
      (by omega) (by omega) (by omega) (by omega)
    have ha10 : 224 ≤ 2 ^ 10 := by omega
    have hb10 : 32 ≤ 2 ^ 10 := by omega
    rw [hhit32, positiveResidue_identity (by omega : 0 < 224) ha10,
        positiveResidue_identity (by omega : 0 < 32) hb10] at hproj
    have h10 : value (2 ^ 10) 224 32 < 1024 := by
      rw [← a10Wrap_eq_value 224 (by omega) (by omega) 32 (by omega) (by omega)]; decide
    have : PositiveResidue (2 ^ 10) (2 ^ 11) = 1024 := by decide
    omega
  have h224_gt : ∀ u, 17 ≤ u → u ≤ 32 → 1024 < value (2 ^ 11) 224 u := by
    intro u hu1 hu2
    obtain ⟨p, hp⟩ := firstHit_any_row (N := 2 ^ 11) (by omega : 0 < 224) (by omega)
    have hp64 := h224_ge64 p hp
    rcases eq_or_lt_of_le hu1 with rfl | hlt
    · exact h224_17
    · exact lt_trans h224_17
        (value_strictMono_of_firstHit (by omega) (by omega) hp (by omega : 0 < 17) hlt (by omega))
  -- `value 2048 32 32 = 192`
  have h32_32 : value (2 ^ 11) 32 32 = 192 := by
    have h16 : value (2 ^ 11) 32 16 = 48 := stage11_block2.2
    -- `value 2048 48 33 = 177`: wait `value 2048 48 32 = 128` and `value 2048 48 33 = 177`!
    -- Even easier: `value 2048 48 33 = 177` was ALREADY proved in `stage11_block2` (`h48_33`)!
    have h48_33 : value (2 ^ 11) 48 33 = 177 := by
      have h64_49 : value (2 ^ 11) 64 49 = 113 := by
        have hlin := linear_prefix_of_interval_dvd (n := 11) (A := 64) (L := 64)
          (by omega) (by omega) (by omega) (fun c hc1 hc2 => by
            by_cases h16 : 16 ∣ c
            · have : c = 80 ∨ c = 96 ∨ c = 112 := by omega
              rcases this with rfl | rfl | rfl <;>
                exact ⟨64, by omega, by omega, ⟨1, by omega⟩,
                  forbidden_band_hit (n := 11) (lo := 48) (B := 192) (c := _) (k := 6)
                    (by omega) (by omega) (by omega) (by omega) (by omega) hband.2.2.2.2
                    (by omega) (by omega)
                    (value10_of_a10Wrap (by omega) (by omega) (by omega) (by omega) (by decide))⟩
            · exact ⟨16, by omega, by omega, ⟨4, by omega⟩, hband.1 c (by omega) (by omega) h16⟩)
        exact hlin 49 (by omega) (by omega)
      have h128_49 : value (2 ^ 11) 128 49 = 177 := by
        have hlin := linear_prefix_of_interval_dvd (n := 11) (A := 128) (L := 64)
          (by omega) (by omega) (by omega) (fun c hc1 hc2 => by
            by_cases h16 : 16 ∣ c
            · have : c = 144 ∨ c = 160 ∨ c = 176 := by omega
              rcases this with rfl | rfl | rfl <;>
                exact ⟨128, by omega, by omega, ⟨1, by omega⟩,
                  hit_next_double (n := 10) (a := _) (r := 6) (by omega) (by omega) (by omega)
                    (value10_of_a10Wrap (by omega) (by omega) (by omega) (by omega) (by decide))⟩
            · exact ⟨16, by omega, by omega, ⟨8, by omega⟩, hband.1 c (by omega) (by omega) h16⟩)
        exact hlin 49 (by omega) (by omega)
      have h48_16 : value (2 ^ 11) 48 16 = 64 := hband.2 3 (by omega) (by omega)
      have h48_17 : value (2 ^ 11) 48 17 = 113 := by
        rw [(value_source (2 ^ 11)).next (by omega) (by omega) (by omega) (by omega), h48_16, h64_49]
      have h48_32 : value (2 ^ 11) 48 32 = 128 :=
        walk_sixteen_of_hit16 (n := 11) (r := 48) (k := 17) (A := 112) (by omega)
          (by omega) (by omega) ⟨3, by omega⟩ (by omega) (by omega) ⟨7, by omega⟩ (by omega)
          h48_17 (fun c hc1 hc2 => hband.1 c (by omega) (by omega) (by omega)) 15 le_rfl
      rw [(value_source (2 ^ 11)).next (by omega) (by omega) (by omega) (by omega), h48_32, h128_49]
    have h17 : value (2 ^ 11) 32 17 = 177 := by
      rw [(value_source (2 ^ 11)).next (by omega) (by omega) (by omega) (by omega), h16, h48_33]
    exact walk_sixteen_of_hit16 (n := 11) (r := 32) (k := 17) (A := 176) (by omega)
      (by omega) (by omega) ⟨2, by omega⟩ (by omega) (by omega) ⟨11, by omega⟩ (by omega)
      h17 (fun c hc1 hc2 => hband.1 c (by omega) (by omega) (by omega)) 15 le_rfl
  -- Row `31`: `[32, 192, 224, >1024]`, `FirstHit 2048 31 8`!
  have h31_1 : value (2 ^ 11) 31 1 = 32 := (value_source (2 ^ 11)).first (by omega) (by omega)
  have h31_2 : value (2 ^ 11) 31 2 = 192 := by
    rw [(value_source (2 ^ 11)).next (by omega) (by omega) (by omega) (by omega), h31_1, h32_32]
  have h31_3 : value (2 ^ 11) 31 3 = 224 := by
    rw [(value_source (2 ^ 11)).next (by omega) (by omega) (by omega) (by omega), h31_2, hband.2.2.1]
  have h31_4 : 1024 < value (2 ^ 11) 31 4 := by
    rw [(value_source (2 ^ 11)).next (by omega) (by omega) (by omega) (by omega), h31_3]
    exact h224_gt 32 (by omega) (by omega)
  have h31_hit8 : value (2 ^ 11) 31 8 = 2 ^ 11 :=
    hit_of_prev_hit_and_gt_half (n := 11) (a := 31) (k := 3) (b := 4)
      (by omega) (by omega) (by omega) (by omega)
      (value10_of_a10Wrap (by omega) (by omega) (by omega) (by omega) (by decide))
      (by omega) (by omega) h31_4
  have h31_hit16 : value (2 ^ 11) 31 16 = 2 ^ 11 :=
    hit_pow_of_le (k := 3) (k' := 4) (by omega) (by omega) (by omega) (by omega) h31_hit8
  have h31_fh : FirstHit (2 ^ 11) 31 8 := by
    obtain ⟨p, hp⟩ := firstHit_any_row (N := 2 ^ 11) (by omega : 0 < 31) (by omega)
    obtain ⟨t, _, rfl⟩ := firstHit_eq_two_pow (by omega : 0 < 31) (by omega) hp
    have hdvd8 := (hit_iff_dvd (by omega) (by omega) hp (by omega) (by omega)).mp h31_hit8
    have hndvd4 : ¬ 2 ^ t ∣ 4 := fun h => by
      have h4 := (hit_iff_dvd (by omega) (by omega) hp (by omega) (by omega)).mpr h
      have hproj := value_proj_le (m := 10) (n := 11) (a := 31) (b := 4) (by omega)
        (by omega) (by omega) (by omega) (by omega)
      have ha10 : 31 ≤ 2 ^ 10 := by omega
      have hb10 : 4 ≤ 2 ^ 10 := by omega
      rw [h4, positiveResidue_identity (by omega : 0 < 31) ha10,
          positiveResidue_identity (by omega : 0 < 4) hb10] at hproj
      have h10 : value (2 ^ 10) 31 4 < 1024 := by
        rw [← a10Wrap_eq_value 31 (by omega) (by omega) 4 (by omega) (by omega)]; decide
      have : PositiveResidue (2 ^ 10) (2 ^ 11) = 1024 := by decide
      omega
    have ht : 2 ^ t = 8 := by
      have hle : t ≤ 3 := by
        by_contra hgt; push Not at hgt
        have := Nat.pow_le_pow_right (by decide : 0 < 2) hgt
        have := Nat.le_of_dvd (by omega) hdvd8; omega
      have hgt2 : 2 < t := by by_contra hle2; push Not at hle2; exact hndvd4 (pow_dvd_pow 2 hle2)
      have : t = 3 := by omega
      subst this; norm_num
    rw [ht] at hp; exact hp
  -- Rows `28, 24, 20, 19, 18, 17`
  have h28_3 : value (2 ^ 11) 28 3 = 31 := by
    have hlin := linear_prefix_of_interval_dvd (n := 11) (A := 28) (L := 3)
      (by omega) (by omega) (by omega) (fun c hc1 hc2 => by
        have : c = 29 ∨ c = 30 := by omega
        rcases this with rfl | rfl <;>
          exact ⟨4, by omega, by omega, ⟨7, by omega⟩, hit4_of_a10_hit2 (by omega) (by omega)
            (value10_of_a10Wrap (by omega) (by omega) (by omega) (by omega) (by decide))⟩)
    exact hlin 3 (by omega) le_rfl
  have h28_4 : 1024 < value (2 ^ 11) 28 4 := by
    rw [(value_source (2 ^ 11)).next (by omega) (by omega) (by omega) (by omega), h28_3,
        value_mod_of_hit (k := 3) (by omega) (by omega) (by omega) (by omega) (by omega) h31_hit8]
    have hmono := value_strictMono_of_firstHit (by omega) (by omega) h31_fh (by omega : 0 < 4) (by omega : 4 < 5) (by omega)
    omega
  have h28_hit16 : value (2 ^ 11) 28 16 = 2 ^ 11 :=
    hit_of_prev_hit_and_gt_half (n := 11) (a := 28) (k := 4) (b := 4)
      (by omega) (by omega) (by omega) (by omega)
      (value10_of_a10Wrap (by omega) (by omega) (by omega) (by omega) (by decide))
      (by omega) (by omega) h28_4
  have h28_fh : FirstHit (2 ^ 11) 28 16 := by
    obtain ⟨p, hp⟩ := firstHit_any_row (N := 2 ^ 11) (by omega : 0 < 28) (by omega)
    obtain ⟨t, _, rfl⟩ := firstHit_eq_two_pow (by omega : 0 < 28) (by omega) hp
    have hdvd16 := (hit_iff_dvd (by omega) (by omega) hp (by omega) (by omega)).mp h28_hit16
    have hndvd8 : ¬ 2 ^ t ∣ 8 := fun h => by
      have h8 := (hit_iff_dvd (by omega) (by omega) hp (by omega) (by omega)).mpr h
      have hproj := value_proj_le (m := 10) (n := 11) (a := 28) (b := 8) (by omega)
        (by omega) (by omega) (by omega) (by omega)
      have ha10 : 28 ≤ 2 ^ 10 := by omega
      have hb10 : 8 ≤ 2 ^ 10 := by omega
      rw [h8, positiveResidue_identity (by omega : 0 < 28) ha10,
          positiveResidue_identity (by omega : 0 < 8) hb10] at hproj
      have h10 : value (2 ^ 10) 28 8 < 1024 := by
        rw [← a10Wrap_eq_value 28 (by omega) (by omega) 8 (by omega) (by omega)]; decide
      have : PositiveResidue (2 ^ 10) (2 ^ 11) = 1024 := by decide
      omega
    have ht : 2 ^ t = 16 := by
      have hle : t ≤ 4 := by
        by_contra hgt; push Not at hgt
        have := Nat.pow_le_pow_right (by decide : 0 < 2) hgt
        have := Nat.le_of_dvd (by omega) hdvd16; omega
      have hgt3 : 3 < t := by by_contra hle3; push Not at hle3; exact hndvd8 (pow_dvd_pow 2 hle3)
      have : t = 4 := by omega
      subst this; norm_num
    rw [ht] at hp; exact hp
  have h24_4 : value (2 ^ 11) 24 4 = 28 := by
    have hlin := linear_prefix_of_interval_dvd (n := 11) (A := 24) (L := 4)
      (by omega) (by omega) (by omega) (fun c hc1 hc2 => by
        have h := allRange_spec a10_interval_hit4_16 c (by omega) (by omega)
        have hne : c ≠ 17 ∧ c ≠ 18 ∧ c ≠ 19 ∧ c ≠ 20 ∧ c ≠ 24 ∧ c ≠ 28 ∧ c ≠ 31 := by omega
        simp only [beq_false_of_ne hne.1, beq_false_of_ne hne.2.1, beq_false_of_ne hne.2.2.1,
          beq_false_of_ne hne.2.2.2.1, beq_false_of_ne hne.2.2.2.2.1,
          beq_false_of_ne hne.2.2.2.2.2.1, beq_false_of_ne hne.2.2.2.2.2.2,
          Bool.false_or, beq_iff_eq] at h
        exact ⟨8, by omega, by omega, ⟨3, by omega⟩,
          hit_next_double (n := 10) (a := c) (r := 2) (by omega) (by omega) (by omega)
            (value10_of_a10Wrap (by omega) (by omega) (by omega) (by omega) h)⟩)
    exact hlin 4 (by omega) le_rfl
  have h24_5 : 1024 < value (2 ^ 11) 24 5 := by
    rw [(value_source (2 ^ 11)).next (by omega) (by omega) (by omega) (by omega), h24_4,
        value_mod_of_hit (k := 4) (by omega) (by omega) (by omega) (by omega) (by omega) h28_hit16]
    have hmono := value_strictMono_of_firstHit (by omega) (by omega) h28_fh (by omega : 0 < 4) (by omega : 4 < 9) (by omega)
    omega
  have h24_hit16 : value (2 ^ 11) 24 16 = 2 ^ 11 :=
    hit_of_prev_hit_and_gt_half (n := 11) (a := 24) (k := 4) (b := 5)
      (by omega) (by omega) (by omega) (by omega)
      (value10_of_a10Wrap (by omega) (by omega) (by omega) (by omega) (by decide))
      (by omega) (by omega) h24_5
  have h20_4 : value (2 ^ 11) 20 4 = 24 := by
    have hlin := linear_prefix_of_interval_dvd (n := 11) (A := 20) (L := 4)
      (by omega) (by omega) (by omega) (fun c hc1 hc2 => by
        have : c = 21 ∨ c = 22 ∨ c = 23 := by omega
        rcases this with rfl | rfl | rfl <;>
          exact ⟨4, by omega, by omega, ⟨5, by omega⟩, hit4_of_a10_hit2 (by omega) (by omega)
            (value10_of_a10Wrap (by omega) (by omega) (by omega) (by omega) (by decide))⟩)
    exact hlin 4 (by omega) le_rfl
  have h20_5 : 1024 < value (2 ^ 11) 20 5 := by
    rw [(value_source (2 ^ 11)).next (by omega) (by omega) (by omega) (by omega), h20_4,
        value_mod_of_hit (k := 4) (by omega) (by omega) (by omega) (by omega) (by omega) h24_hit16]
    exact h24_5
  have h20_hit16 : value (2 ^ 11) 20 16 = 2 ^ 11 :=
    hit_of_prev_hit_and_gt_half (n := 11) (a := 20) (k := 4) (b := 5)
      (by omega) (by omega) (by omega) (by omega)
      (value10_of_a10Wrap (by omega) (by omega) (by omega) (by omega) (by decide))
      (by omega) (by omega) h20_5
  have h19_1 : value (2 ^ 11) 19 1 = 20 := (value_source (2 ^ 11)).first (by omega) (by omega)
  have h19_2 : value (2 ^ 11) 19 2 = 24 := by
    rw [(value_source (2 ^ 11)).next (by omega) (by omega) (by omega) (by omega), h19_1,
        value_mod_of_hit (k := 4) (by omega) (by omega) (by omega) (by omega) (by omega) h20_hit16]
    exact h20_4
  have h19_3 : value (2 ^ 11) 19 3 = 28 := by
    rw [(value_source (2 ^ 11)).next (by omega) (by omega) (by omega) (by omega), h19_2,
        value_mod_of_hit (k := 4) (by omega) (by omega) (by omega) (by omega) (by omega) h24_hit16]
    exact h24_4
  have h19_4 : 1024 < value (2 ^ 11) 19 4 := by
    rw [(value_source (2 ^ 11)).next (by omega) (by omega) (by omega) (by omega), h19_3,
        value_mod_of_hit (k := 4) (by omega) (by omega) (by omega) (by omega) (by omega) h28_hit16]
    exact h28_4
  have h19_hit16 : value (2 ^ 11) 19 16 = 2 ^ 11 :=
    hit_of_prev_hit_and_gt_half (n := 11) (a := 19) (k := 4) (b := 4)
      (by omega) (by omega) (by omega) (by omega)
      (value10_of_a10Wrap (by omega) (by omega) (by omega) (by omega) (by decide))
      (by omega) (by omega) h19_4
  have h18_1 : value (2 ^ 11) 18 1 = 19 := (value_source (2 ^ 11)).first (by omega) (by omega)
  have h18_2 : value (2 ^ 11) 18 2 = 28 := by
    rw [(value_source (2 ^ 11)).next (by omega) (by omega) (by omega) (by omega), h18_1,
        value_mod_of_hit (k := 4) (by omega) (by omega) (by omega) (by omega) (by omega) h19_hit16]
    exact h19_3
  have h18_3 : value (2 ^ 11) 18 3 = 31 := by
    rw [(value_source (2 ^ 11)).next (by omega) (by omega) (by omega) (by omega), h18_2,
        value_mod_of_hit (k := 4) (by omega) (by omega) (by omega) (by omega) (by omega) h28_hit16]
    exact h28_3
  have h18_4 : value (2 ^ 11) 18 4 = 224 := by
    rw [(value_source (2 ^ 11)).next (by omega) (by omega) (by omega) (by omega), h18_3,
        value_mod_of_hit (k := 3) (by omega) (by omega) (by omega) (by omega) (by omega) h31_hit8]
    exact h31_3
  have h18_5 : 1024 < value (2 ^ 11) 18 5 := by
    rw [(value_source (2 ^ 11)).next (by omega) (by omega) (by omega) (by omega), h18_4]
    exact h224_gt 19 (by omega) (by omega)
  have h18_hit16 : value (2 ^ 11) 18 16 = 2 ^ 11 :=
    hit_of_prev_hit_and_gt_half (n := 11) (a := 18) (k := 4) (b := 5)
      (by omega) (by omega) (by omega) (by omega)
      (value10_of_a10Wrap (by omega) (by omega) (by omega) (by omega) (by decide))
      (by omega) (by omega) h18_5
  have h17_hit16 : value (2 ^ 11) 17 16 = 2 ^ 11 :=
    hit_next_double (n := 10) (a := 17) (r := 3) (by omega) (by omega) (by omega)
      (value10_of_a10Wrap (by omega) (by omega) (by omega) (by omega) (by decide))
  have hall : ∀ c, 16 < c → c < 32 → value (2 ^ 11) c 16 = 2 ^ 11 := by
    intro c hc1 hc2
    by_cases h1 : c = 17; · subst h1; exact h17_hit16
    by_cases h2 : c = 18; · subst h2; exact h18_hit16
    by_cases h3 : c = 19; · subst h3; exact h19_hit16
    by_cases h4 : c = 20; · subst h4; exact h20_hit16
    by_cases h5 : c = 24; · subst h5; exact h24_hit16
    by_cases h6 : c = 28; · subst h6; exact h28_hit16
    by_cases h7 : c = 31; · subst h7; exact h31_hit16
    have h := allRange_spec a10_interval_hit4_16 c (by omega) (by omega)
    simp only [beq_false_of_ne h1, beq_false_of_ne h2, beq_false_of_ne h3,
      beq_false_of_ne h4, beq_false_of_ne h5, beq_false_of_ne h6, beq_false_of_ne h7,
      Bool.false_or, beq_iff_eq] at h
    exact hit16_of_a10_hit4 (Or.inl rfl) (by omega) (by omega)
      (value10_of_a10Wrap (by omega) (by omega) (by omega) (by omega) h)
  refine ⟨hall, ?_⟩
  have hlin := linear_prefix_of_interval_dvd (n := 11) (A := 16) (L := 16)
    (by omega) (by omega) (by omega) (fun c hc1 hc2 =>
      ⟨16, by omega, by omega, ⟨1, by omega⟩, hall c hc1 hc2⟩)
  exact hlin 16 (by omega) le_rfl

/-- Bridge from `GeminiRecoverFifthBandNine.scalingEmbed_six_four` to `ScalingEmbed 6 4`. -/
theorem scalingEmbed_six_four : ScalingEmbed 6 4 := by
  simpa [ScalingEmbed, GeminiRecoverFifthBandNine.ScalingEmbed] using
    GeminiRecoverFifthBandNine.scalingEmbed_six_four

/-- **Stage 11 Scaling Embedding (`16 · A_7 ↪ A_11`)**. -/
theorem scalingEmbed_seven_four : ScalingEmbed 7 4 := by
  rw [scalingEmbed_succ_iff_eighth (m := 6) (r := 4) (by omega) scalingEmbed_six_four]
  intro a ha1 ha2
  have ha15 : a = 1 ∨ a = 2 ∨ (3 ≤ a ∧ a < 15) ∨ a = 15 := by omega
  rcases ha15 with rfl | rfl | ⟨h3, h15⟩ | rfl
  · exact stage11_block1.2
  · exact stage11_block2.2
  · exact stage11_band48_240.2.1 a h3 h15
  · exact stage11_block15.2

theorem blockShift_seven_four : BlockShift 7 4 :=
  scalingEmbed_iff_blockShift.mp scalingEmbed_seven_four

end StageEleven

end LogicUnity.CrossRepo.GeminiRecoverScalingEmbedFourExact
