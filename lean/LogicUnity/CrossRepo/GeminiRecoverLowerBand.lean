import LogicUnity.CrossRepo.DotRecoverFullOrbitAtlas
import LogicUnity.CrossRepo.GeminiRecoverUnrelatedMovers

/-!
# RECOVER: Unconditional All-`n` Lower-Band Atlas Classification on `[0, mu z)`

Settles the all-`n` lower-band classification for Row 12 (`RECOVER`, `Atlas z n = Atlas z' n`)
completely unconditionally (no `Leveled`, no finite-table assumptions, no stage bound):

1. **Binary Zero-Bit Functions (`firstZeroBit`, `secondZeroBit`)**:
   For `m : ℕ`, `firstZeroBit m` is the 0-indexed position of the least significant `0`-bit of `m`
   (`v_2(m + 1)`), and `secondZeroBit m` is the 0-indexed position of the second least significant
   `0`-bit of `m`.
2. **All-`n` Initial Band `[0, γ 1)` (`n ≥ 1`, card 2)**:
   - On `[0, γ 0)`, every numeral fixes `x`, giving `lowerSig0 n`.
   - On `[γ 0, γ 1)`, every `1 ≤ m ≤ 2^n` with `k = firstZeroBit m < n` satisfies
     `(num z m)(x) = (num z (2^k - 1))(x) ∈ [γ k, γ (k + 1))` (with `k = 0` giving `x`),
     while `m = 2^n - 1` (`firstZeroBit m = n`) satisfies `(num z m)(x) ≥ γ n`,
     giving a single mover- and rank-independent signature `lowerSig1 n`.
   - Consequently `InitialBandAtlas z n = InitialBandAtlas z' n` for all `n ≥ 1` and every
     separating point satisfies `γ 1 ≤ x` (`separating_ge_gamma_one`).
3. **All-`n` Lower Band `[0, mu z)` (`n ≥ 2`, card `4` for `n ≥ 3`, card `3` for `n = 2`)**:
   - On `[γ 1, mu z)`, every `1 ≤ m ≤ 2^n` is live below `γ n` iff `secondZeroBit m < n`.
   - For `4 ∣ m` (`secondZeroBit m = 1`), `(num z m)(x) = x ∈ [γ 1, γ 2)`.
   - For `¬ (4 ∣ m)` with `k = secondZeroBit m - 1 ≥ 1` and `j = firstZeroBit m ≤ k`,
     `(num z m)(x) = (num z (2^(k+1) - 1 - 2^j))(x) ∈ [γ (k + 1), γ (k + 2))`.
   - If `x ∈ range(z)` (`x = z(u)` with `u ∈ [γ 0, γ 1)`), all `k + 1` values in band `k` collapse
     to `(num z (2^(k+1) - 1))(u)`, giving `lowerSig2 n`.
   - If `x ∉ range(z)`, the `k + 1` values in band `k` are strictly ordered by `j = 0 < 1 < ... < k`,
     giving `lowerSig3 n`.
   - Consequently `LowerBandAtlas z n = LowerBandAtlas z' n` (exact card `4` for `n ≥ 3`, `3` for `n = 2`)
     for every `n ≥ 2`, every pair of limit ordinals `o, o'`, and every pair of strong movers
     `z : Self ho, z' : Self ho'`, and every separating point `x` with `sig z n x ∉ Atlas z' n`
     satisfies `mu z ≤ x` (`separating_ge_mu`).
-/

namespace LogicUnity.CrossRepo.GeminiRecoverLowerBand

open LogicUnity.TrackA ZFSet Ordinal Order Function Proofs.III25
open LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages
open LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy
open Horizon LaverFBridge AppRibbonCopy RealizeQiSource RealizeAbstractTables
open RealizeAbstractRestriction
open AppDyadicCritical hiding sig
open RoadRecover DotRecoverFullActualOrbitIff DotRecoverFullOrbitAtlas
open GeminiRecoverUnrelatedMovers hiding Letters Signature sig output Atlas sigOfRank
open scoped Classical

universe u v

/-! ## Section 1. Finite Laver Quarter-Row Identity and Embedding-Algebra Laws -/

section FiniteLaverQuarterRow

private theorem firstHit_eq_two_pow {n a p : ℕ} (ha : 0 < a) (ha_le : a ≤ 2 ^ n)
    (hp : FirstHit (2 ^ n) a p) : ∃ t ≤ n, p = 2 ^ t := by
  have hdvd : p ∣ 2 ^ n := (topColumn_iff_periods_dvd (2 ^ n)).mp (dyadic_top n) a p ha ha_le hp
  exact (Nat.dvd_prime_pow Nat.prime_two).mp hdvd

private theorem firstHit_le_sub {N a p : ℕ} (ha : 0 < a) (ha_lt : a < N)
    (hp : FirstHit N a p) : p ≤ N - a := by
  have hpN : p ≤ N := hp.2.1
  have h1 : ∀ b, 1 ≤ b → b ≤ p → a + b ≤ value N a b := by
    intro b hb1 hbp
    induction b with
    | zero => omega
    | succ b ih =>
      cases b with
      | zero => rw [(value_source N).first ha ha_lt]
      | succ b =>
        have hstep : value N a (b + 1) < value N a (b + 2) := by
          have hv := value_range ha ha_lt.le (show 0 < b + 1 by omega) (by omega)
          have hltN : value N a (b + 1) < N := hp.2.2.2 (b + 1) (by omega) (by omega)
          conv_rhs => rw [(value_source N).next ha ha_lt (by omega) (by omega)]
          exact (value_range hv.1 hv.2.1 (by omega) (by omega)).2.2 hltN
        have hih := ih (by omega) (by omega)
        change a + (b + 2) ≤ value N a (b + 2)
        omega
  have htop := h1 p hp.1 le_rfl
  rw [hp.2.2.1] at htop
  omega

/-- Exact quarter-row formula in `A_{k+2}`: for `1 ≤ r ≤ 2^k`,
    `value (2^(k+2)) (2^k) r = 2^k + r`. -/
theorem value_quarter_row {k r : ℕ} (hr : 0 < r) (hr_le : r ≤ 2 ^ k) :
    value (2 ^ (k + 2)) (2 ^ k) r = 2 ^ k + r := by
  have hpow1 : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [pow_succ, Nat.mul_comm]
  have hpow2 : 2 ^ (k + 2) = 2 * 2 ^ (k + 1) := by rw [pow_succ, Nat.mul_comm]
  have ha_pos : 0 < 2 ^ k := Nat.two_pow_pos k
  have ha_lt : 2 ^ k < 2 ^ (k + 2) := by omega
  induction r with
  | zero => omega
  | succ r ih =>
    cases r with
    | zero => exact (value_source (2 ^ (k + 2))).first ha_pos ha_lt
    | succ r =>
      rw [(value_source (2 ^ (k + 2))).next ha_pos ha_lt (by omega) (by omega),
        ih (by omega) (by omega)]
      set c := 2 ^ k + (r + 1)
      have hc_pos : 0 < c := by omega
      have hc_lt1 : c < 2 ^ (k + 1) := by omega
      have hc_lt : c < 2 ^ (k + 2) := by omega
      obtain ⟨p1, hp1⟩ := firstHit_any_row (N := 2 ^ (k + 1)) hc_pos hc_lt1.le
      obtain ⟨t1, _, rfl⟩ := firstHit_eq_two_pow hc_pos hc_lt1.le hp1
      have hp1_le : 2 ^ t1 ≤ 2 ^ (k + 1) - c := firstHit_le_sub hc_pos hc_lt1 hp1
      have ht1_lt : t1 < k := by
        by_contra! hge
        have h1 : 2 ^ k ≤ 2 ^ t1 := pow_le_pow_right₀ (by decide) hge
        omega
      obtain ⟨p, hp⟩ := firstHit_any_row (N := 2 ^ (k + 2)) hc_pos hc_lt.le
      have heval1 : evalL (k + 1) (shiftWord (c - 1)) = c := by
        rw [shiftWord_eval, Nat.sub_add_cancel hc_pos]
        exact positiveResidue_identity hc_pos hc_lt1.le
      have heval2 : evalL (k + 2) (shiftWord (c - 1)) = c := by
        rw [shiftWord_eval, Nat.sub_add_cancel hc_pos]
        exact positiveResidue_identity hc_pos hc_lt.le
      have hnext : p ≤ 2 * 2 ^ t1 := by
        have hp' : FirstHit (2 ^ ((k + 1) + 1)) (evalL ((k + 1) + 1) (shiftWord (c - 1))) p := by
          rw [heval2]; exact hp
        have hp1' : FirstHit (2 ^ (k + 1)) (evalL (k + 1) (shiftWord (c - 1))) (2 ^ t1) := by
          rw [heval1]; exact hp1
        exact period_next hp1' hp'
      obtain ⟨t, _, rfl⟩ := firstHit_eq_two_pow hc_pos hc_lt.le hp
      have ht_le : t ≤ k := by
        have h1 : 2 ^ t ≤ 2 ^ (t1 + 1) := by rw [pow_succ, Nat.mul_comm]; exact hnext
        have h2 : t ≤ t1 + 1 := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp h1
        omega
      have hhit : value (2 ^ (k + 2)) c (2 ^ k) = 2 ^ (k + 2) :=
        (hit_iff_dvd hc_pos hc_lt.le hp ha_pos ha_lt.le).mpr (pow_dvd_pow 2 ht_le)
      rw [(value_source (2 ^ (k + 2))).next hc_pos hc_lt ha_pos ha_lt,
        hhit, (value_source (2 ^ (k + 2))).top (by omega) (by omega)]
      omega

end FiniteLaverQuarterRow

section EmbeddingAlgebraLaws

variable {α : Type*} [LinearOrder α] [WellFoundedLT α] (E : EmbeddingAlgebra α) (j : E.A)

/-- Mod-`2^d` agreement of numerals below `gamma E j d`. -/
theorem act_num_mod_eq {d m r : ℕ} (hm : 0 < m) (hr : 0 < r) (hr_le : r ≤ 2 ^ d)
    (hres : PositiveResidue (2 ^ d) m = r) {x : α}
    (hlt : E.act (num E j r) x < gamma E j d ∨ E.act (num E j m) x < gamma E j d) :
    E.act (num E j m) x = E.act (num E j r) x := by
  have heq : evalL d (shiftWord (m - 1)) = evalL d (shiftWord (r - 1)) := by
    rw [shiftWord_eval, shiftWord_eval, Nat.sub_add_cancel hm, Nat.sub_add_cancel hr,
      hres, positiveResidue_identity hr hr_le]
  rcases hlt with hlt | hlt
  · exact (RealizeAbstractTables.equal E j d hlt heq).act x (.inr le_rfl)
  · exact (RealizeAbstractTables.equal E j d hlt heq).act x (.inl le_rfl)

/-- If `2^k ∣ m` (`m > 0`), then `gamma E j k ≤ E.crit (num E j m)`. -/
theorem crit_num_ge_of_dvd {k m : ℕ} (hm : 0 < m) (hdvd : 2 ^ k ∣ m) :
    gamma E j k ≤ E.crit (num E j m) := by
  by_contra! hlt
  have hres : PositiveResidue (2 ^ k) m = 2 ^ k :=
    (positiveResidue_top_iff (Nat.two_pow_pos k) hm).mpr hdvd
  have heq : evalL k (shiftWord (m - 1)) = evalL k (shiftWord (2 ^ k - 1)) := by
    rw [shiftWord_eval, shiftWord_eval, Nat.sub_add_cancel hm,
      Nat.sub_add_cancel (Nat.two_pow_pos k), hres,
      positiveResidue_identity (Nat.two_pow_pos k) le_rfl]
  have hc := (RealizeAbstractTables.equal E j k hlt heq).crit (.inl le_rfl)
  exact hlt.ne hc

/-- If `2^k ∣ m` (`m > 0`) and `x < gamma E j k`, then `num E j m` fixes `x`. -/
theorem act_num_fix_of_dvd {k m : ℕ} (hm : 0 < m) (hdvd : 2 ^ k ∣ m) {x : α}
    (hx : x < gamma E j k) :
    E.act (num E j m) x = x :=
  E.crit_fix _ x (hx.trans_le (crit_num_ge_of_dvd E j hm hdvd))

/-- Quarter-row composition law: for `1 ≤ r ≤ 2^k` and `x < gamma E j k`, if either
    `(num (2^k + r))(x)` or `(num (2^k))((num r)(x))` lies below `gamma E j (k + 2)`,
    then they are equal. -/
theorem act_num_two_pow_add_eq {k r : ℕ} (hr : 0 < r) (hr_le : r ≤ 2 ^ k) {x : α}
    (hx : x < gamma E j k)
    (hlt : E.act (num E j (2 ^ k)) (E.act (num E j r) x) < gamma E j (k + 2) ∨
           E.act (num E j (2 ^ k + r)) x < gamma E j (k + 2)) :
    E.act (num E j (2 ^ k + r)) x = E.act (num E j (2 ^ k)) (E.act (num E j r) x) := by
  have hfix : E.act (num E j (2 ^ k)) x = x := E.crit_fix _ x hx
  have hcomp : E.act (E.app (num E j (2 ^ k)) (num E j r)) x =
      E.act (num E j (2 ^ k)) (E.act (num E j r) x) := by
    have := E.act_app (num E j (2 ^ k)) (num E j r) x
    rwa [hfix] at this
  have hval := value_quarter_row hr hr_le
  have ha_pos : 0 < 2 ^ k := Nat.two_pow_pos k
  have hpow : 2 ^ k ≤ 2 ^ (k + 2) := pow_le_pow_right₀ (by decide) (by omega)
  rcases hlt with hlt | hlt
  · have hlt' : E.act (E.app (num E j (2 ^ k)) (num E j r)) x < gamma E j (k + 2) := by
      rwa [hcomp]
    have hag := table_mul E j (2 ^ (k + 2)) hlt' (2 ^ k) r ha_pos hpow hr (hr_le.trans hpow)
    rw [hval] at hag
    exact ((hag.act x (.inl le_rfl)).symm).trans hcomp
  · have hag := table_mul E j (2 ^ (k + 2)) hlt (2 ^ k) r ha_pos hpow hr (hr_le.trans hpow)
    rw [hval] at hag
    exact ((hag.act x (.inr le_rfl)).symm).trans hcomp

/-- Exact dyadic critical shift: `(num E j (2^k))(gamma E j k) = gamma E j (k + 1)`. -/
theorem act_num_two_pow_gamma (k : ℕ) :
    E.act (num E j (2 ^ k)) (gamma E j k) = gamma E j (k + 1) := by
  have hlt : gamma E j (k + 1) < gamma E j (k + 2) :=
    RealizeAbstractTables.strict E j (Nat.lt_succ_self (k + 1))
  have ha_pos : 0 < 2 ^ k := Nat.two_pow_pos k
  have hpow : 2 ^ k ≤ 2 ^ (k + 2) := pow_le_pow_right₀ (by decide) (by omega)
  have hag := table_mul E j (2 ^ (k + 2)) hlt (2 ^ k) (2 ^ k) ha_pos hpow ha_pos hpow
  rw [value_quarter_row ha_pos le_rfl, show 2 ^ k + 2 ^ k = 2 ^ (k + 1) by rw [pow_succ, Nat.mul_two]] at hag
  have hc := hag.crit (.inr le_rfl)
  rw [E.crit_app] at hc
  exact hc

/-- `(num E j (2^k - 1))(gamma E j 0) = gamma E j k` for every `k ≥ 1`. -/
theorem act_num_mersenne_gamma_zero {k : ℕ} (hk : 1 ≤ k) :
    E.act (num E j (2 ^ k - 1)) (gamma E j 0) = gamma E j k := by
  have hpos : 0 < 2 ^ k - 1 := by
    have : 2 ≤ 2 ^ k := le_trans (by decide : 2 ≤ 2 ^ 1) (pow_le_pow_right₀ (by decide) hk)
    omega
  change E.act (num E j (2 ^ k - 1)) (E.crit j) = E.crit (num E j (2 ^ k))
  rw [← E.crit_app, ← RealizeAbstractTables.succ E j hpos,
    Nat.sub_add_cancel (Nat.one_le_two_pow)]

/-- `(num E j (2^k - 1))(gamma E j 1) = gamma E j (k + 1)` for every `k ≥ 1`. -/
theorem act_num_mersenne_gamma_one {k : ℕ} (hk : 1 ≤ k) :
    E.act (num E j (2 ^ k - 1)) (gamma E j 1) = gamma E j (k + 1) := by
  have hpos : 0 < 2 ^ k - 1 := by
    have : 2 ≤ 2 ^ k := le_trans (by decide : 2 ≤ 2 ^ 1) (pow_le_pow_right₀ (by decide) hk)
    omega
  have hg1 : gamma E j 1 = E.act j (gamma E j 0) := by
    have := act_num_two_pow_gamma E j 0
    simpa [RealizeAbstractTables.one] using this.symm
  rw [hg1, ← E.act_app, ← RealizeAbstractTables.succ E j hpos,
    Nat.sub_add_cancel (Nat.one_le_two_pow), act_num_mersenne_gamma_zero E j hk,
    act_num_two_pow_gamma E j k]

end EmbeddingAlgebraLaws

/-! ## Section 2. Binary Zero-Bit Functions (`firstZeroBit`, `secondZeroBit`) -/

section ZeroBitArithmetic

/-- 0-indexed position of the least significant `0`-bit of `m` (equivalently `v_2(m + 1)`). -/
def firstZeroBit (m : ℕ) : ℕ :=
  if m % 2 = 0 then 0 else firstZeroBit (m / 2) + 1
termination_by m

/-- 0-indexed position of the second least significant `0`-bit of `m`. -/
def secondZeroBit (m : ℕ) : ℕ :=
  if m % 2 = 0 then firstZeroBit (m / 2) + 1 else secondZeroBit (m / 2) + 1
termination_by m

theorem firstZeroBit_lt_secondZeroBit (m : ℕ) : firstZeroBit m < secondZeroBit m := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    rw [firstZeroBit, secondZeroBit]
    split_ifs with h
    · omega
    · have hlt : m / 2 < m := Nat.div_lt_self (by omega) (by decide)
      have := ih (m / 2) hlt
      omega

theorem firstZeroBit_eq_zero_iff (m : ℕ) : firstZeroBit m = 0 ↔ 2 ∣ m := by
  rw [firstZeroBit]
  split_ifs with h
  · exact ⟨fun _ => Nat.dvd_of_mod_eq_zero h, fun _ => rfl⟩
  · exact ⟨fun h0 => False.elim (by omega), fun hd => absurd (Nat.mod_eq_zero_of_dvd hd) h⟩

theorem secondZeroBit_eq_one_iff (m : ℕ) : secondZeroBit m = 1 ↔ 4 ∣ m := by
  rw [secondZeroBit]
  split_ifs with h
  · constructor
    · intro h1
      have h0 : firstZeroBit (m / 2) = 0 := by omega
      have h2 : 2 ∣ m / 2 := (firstZeroBit_eq_zero_iff (m / 2)).mp h0
      obtain ⟨q, hq⟩ := h2
      exact ⟨q, by omega⟩
    · rintro ⟨q, rfl⟩
      have h0 : firstZeroBit (4 * q / 2) = 0 :=
        (firstZeroBit_eq_zero_iff _).mpr ⟨q, by omega⟩
      rw [h0]
  · constructor
    · intro h1
      have hlt := firstZeroBit_lt_secondZeroBit (m / 2)
      omega
    · rintro ⟨q, rfl⟩
      exact absurd (show 4 * q % 2 = 0 by omega) h

theorem secondZeroBit_pos (m : ℕ) : 1 ≤ secondZeroBit m := by
  have := firstZeroBit_lt_secondZeroBit m
  omega

private theorem two_mul_add_one_mod {q d : ℕ} (hd : 0 < d) :
    (2 * q + 1) % (2 * d) = 2 * (q % d) + 1 := by
  have hdiv := Nat.div_add_mod q d
  have hlt : q % d < d := Nat.mod_lt q hd
  have heq : 2 * q + 1 = (2 * d) * (q / d) + (2 * (q % d) + 1) := by
    have : (2 * d) * (q / d) = 2 * (d * (q / d)) := by ring
    omega
  rw [heq, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]

/-- For any `m : ℕ`, `m % 2^(firstZeroBit m + 1) = 2^(firstZeroBit m) - 1`. -/
theorem mod_two_pow_firstZeroBit_succ (m : ℕ) :
    m % 2 ^ (firstZeroBit m + 1) = 2 ^ (firstZeroBit m) - 1 := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    rw [firstZeroBit]
    split_ifs with h
    · simp [h]
    · have hlt : m / 2 < m := Nat.div_lt_self (by omega) (by decide)
      have hrec := ih (m / 2) hlt
      set k := firstZeroBit (m / 2)
      have hm : m = 2 * (m / 2) + 1 := by omega
      have hpow1 : 2 ^ (k + 1 + 1) = 2 * 2 ^ (k + 1) := by rw [pow_succ, Nat.mul_comm]
      have hpow0 : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [pow_succ, Nat.mul_comm]
      have hpos : 1 ≤ 2 ^ k := Nat.one_le_two_pow
      rw [hpow1]
      conv_lhs => rw [hm]
      rw [two_mul_add_one_mod (Nat.two_pow_pos _), hrec, hpow0]
      omega

/-- For any `m : ℕ`, `m % 2^(secondZeroBit m + 1) = 2^(secondZeroBit m) - 1 - 2^(firstZeroBit m)`. -/
theorem mod_two_pow_secondZeroBit_succ (m : ℕ) :
    m % 2 ^ (secondZeroBit m + 1) = 2 ^ (secondZeroBit m) - 1 - 2 ^ (firstZeroBit m) := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    by_cases h : m % 2 = 0
    · have hs : secondZeroBit m = firstZeroBit (m / 2) + 1 := by rw [secondZeroBit, if_pos h]
      have hf : firstZeroBit m = 0 := by rw [firstZeroBit, if_pos h]
      rw [hs, hf]
      have hrec := mod_two_pow_firstZeroBit_succ (m / 2)
      set k := firstZeroBit (m / 2)
      have hm : m = 2 * (m / 2) := by omega
      have hpow1 : 2 ^ (k + 1 + 1) = 2 * 2 ^ (k + 1) := by rw [pow_succ, Nat.mul_comm]
      have hpow0 : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [pow_succ, Nat.mul_comm]
      have hpos : 1 ≤ 2 ^ k := Nat.one_le_two_pow
      rw [hpow1]
      conv_lhs => rw [hm]
      rw [Nat.mul_mod_mul_left, hrec, hpow0]
      simp only [pow_zero]
      omega
    · have hs : secondZeroBit m = secondZeroBit (m / 2) + 1 := by rw [secondZeroBit, if_neg h]
      have hf : firstZeroBit m = firstZeroBit (m / 2) + 1 := by rw [firstZeroBit, if_neg h]
      rw [hs, hf]
      have hlt : m / 2 < m := Nat.div_lt_self (by omega) (by decide)
      have hrec := ih (m / 2) hlt
      set s := secondZeroBit (m / 2)
      set f := firstZeroBit (m / 2)
      have hfs : f < s := firstZeroBit_lt_secondZeroBit (m / 2)
      have h2f : 2 ^ f < 2 ^ s := pow_lt_pow_right₀ (by decide) hfs
      have hposf : 1 ≤ 2 ^ f := Nat.one_le_two_pow
      have hm : m = 2 * (m / 2) + 1 := by omega
      have hpow1 : 2 ^ (s + 1 + 1) = 2 * 2 ^ (s + 1) := by rw [pow_succ, Nat.mul_comm]
      have hpow0 : 2 ^ (s + 1) = 2 * 2 ^ s := by rw [pow_succ, Nat.mul_comm]
      have hpowf : 2 ^ (f + 1) = 2 * 2 ^ f := by rw [pow_succ, Nat.mul_comm]
      rw [hpow1]
      conv_lhs => rw [hm]
      rw [two_mul_add_one_mod (Nat.two_pow_pos _), hrec, hpow0, hpowf]
      omega

/-- Exact boundary characterization of `firstZeroBit m < n` for `1 ≤ m ≤ 2^n` (`n ≥ 1`). -/
theorem firstZeroBit_lt_iff {n m : ℕ} (hn : 1 ≤ n) (hm1 : 1 ≤ m) (hmn : m ≤ 2 ^ n) :
    firstZeroBit m < n ↔ m ≠ 2 ^ n - 1 := by
  have hmod := mod_two_pow_firstZeroBit_succ m
  constructor
  · intro hlt heq
    subst heq
    set f := firstZeroBit (2 ^ n - 1)
    have hpow : 2 ^ (f + 1) ∣ 2 ^ n := pow_dvd_pow 2 hlt
    obtain ⟨q, hq⟩ := hpow
    have hq_pos : 1 ≤ q := by
      have : 0 < 2 ^ n := Nat.two_pow_pos n
      rcases Nat.eq_zero_or_pos q with rfl | hqp
      · simp at hq
      · exact hqp
    have hpow_pos : 1 ≤ 2 ^ (f + 1) := Nat.one_le_two_pow
    have hmod2 : (2 ^ n - 1) % 2 ^ (f + 1) = 2 ^ (f + 1) - 1 := by
      have heq2 : 2 ^ n - 1 = 2 ^ (f + 1) * (q - 1) + (2 ^ (f + 1) - 1) := by
        rw [hq]
        cases q with
        | zero => omega
        | succ q => simp only [Nat.mul_succ, Nat.add_sub_cancel]; omega
      rw [heq2, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
    rw [hmod2] at hmod
    have : 2 ^ (f + 1) = 2 * 2 ^ f := by rw [pow_succ, Nat.mul_comm]
    have : 1 ≤ 2 ^ f := Nat.one_le_two_pow
    omega
  · intro hne
    by_contra! hge
    have hpow : 2 ^ n < 2 ^ (firstZeroBit m + 1) := pow_lt_pow_right₀ (by decide) (by omega)
    rw [Nat.mod_eq_of_lt (lt_of_le_of_lt hmn hpow)] at hmod
    have hle : 2 ^ n ≤ 2 ^ (firstZeroBit m) := pow_le_pow_right₀ (by decide) hge
    have hlt_eq : firstZeroBit m = n := by
      by_contra! hne'
      have : n + 1 ≤ firstZeroBit m := by omega
      have : 2 ^ (n + 1) ≤ 2 ^ (firstZeroBit m) := pow_le_pow_right₀ (by decide) this
      have : 2 ^ (n + 1) = 2 * 2 ^ n := by rw [pow_succ, Nat.mul_comm]
      have : 2 ≤ 2 ^ n := le_trans (by decide : 2 ≤ 2 ^ 1) (pow_le_pow_right₀ (by decide) hn)
      omega
    rw [hlt_eq] at hmod
    exact hne hmod

/-- For `1 ≤ m ≤ 2^n` (`n ≥ 2`), if `n ≤ secondZeroBit m`, then either
    `m = 2^n - 1` or (`secondZeroBit m = n` and `m = 2^n - 1 - 2^(firstZeroBit m)`). -/
theorem eq_of_le_secondZeroBit {n m : ℕ} (hn : 2 ≤ n) (hm1 : 1 ≤ m) (hmn : m ≤ 2 ^ n)
    (hge : n ≤ secondZeroBit m) :
    m = 2 ^ n - 1 ∨ (secondZeroBit m = n ∧ m = 2 ^ n - 1 - 2 ^ (firstZeroBit m)) := by
  have hmod := mod_two_pow_secondZeroBit_succ m
  have hpow : 2 ^ n < 2 ^ (secondZeroBit m + 1) := pow_lt_pow_right₀ (by decide) (by omega)
  rw [Nat.mod_eq_of_lt (lt_of_le_of_lt hmn hpow)] at hmod
  by_cases hsn : secondZeroBit m = n
  · right
    exact ⟨hsn, by rwa [hsn] at hmod⟩
  · left
    have hs_ge : n + 1 ≤ secondZeroBit m := by omega
    by_cases hfn : firstZeroBit m < n
    · exfalso
      have h2f : 2 ^ (firstZeroBit m) ≤ 2 ^ (n - 1) := pow_le_pow_right₀ (by decide) (by omega)
      have h2n : 2 ^ n = 2 * 2 ^ (n - 1) := by
        conv_lhs => rw [show n = (n - 1) + 1 by omega, pow_succ, Nat.mul_comm]
      have h2s : 2 ^ (n + 1) ≤ 2 ^ (secondZeroBit m) := pow_le_pow_right₀ (by decide) hs_ge
      have h2n1 : 2 ^ (n + 1) = 2 * 2 ^ n := by rw [pow_succ, Nat.mul_comm]
      have h4 : 4 ≤ 2 ^ n := le_trans (by decide : 4 ≤ 2 ^ 2) (pow_le_pow_right₀ (by decide) hn)
      omega
    · by_contra hne
      exact hfn ((firstZeroBit_lt_iff (by omega) hm1 hmn).mpr hne)

end ZeroBitArithmetic

/-! ## Section 3. Canonical Lower-Band Signatures -/

section CanonicalLowerSignatures

/-- Build a stage-`n` signature from an `Option ℕ` rank function (`none` = dead `≥ γ n`). -/
def sigOfRank (n : ℕ) (rk : Letters n → Option ℕ) : Signature n :=
  (fun a => (rk a).isSome,
   fun a b => match rk a, rk b with
     | some ra, some rb => decide (ra < rb)
     | _, _ => false)

/-- Rank function for `[0, γ 0)`: every numeral is live and tied at rank `0`. -/
def rkLower0 (n : ℕ) : Letters n → Option ℕ := fun _ => some 0

/-- Rank function for `[γ 0, γ 1)`: live iff `firstZeroBit m < n`, ranked by `firstZeroBit m`. -/
def rkLower1 (n : ℕ) : Letters n → Option ℕ := fun a =>
  let f := firstZeroBit (a.val + 1)
  if f < n then some f else none

/-- Rank function for `[γ 1, mu z) ∩ range(z)`: live iff `secondZeroBit m < n`,
    ranked by `secondZeroBit m - 1`. -/
def rkLower2 (n : ℕ) : Letters n → Option ℕ := fun a =>
  let s := secondZeroBit (a.val + 1)
  if s < n then some (s - 1) else none

/-- Rank function for `[γ 1, mu z) \ range(z)`: live iff `secondZeroBit m < n`,
    ranked lexicographically by `(secondZeroBit m - 1, firstZeroBit m)`. -/
def rkLower3 (n : ℕ) : Letters n → Option ℕ := fun a =>
  let m := a.val + 1
  let s := secondZeroBit m
  if s < n then some ((s - 1) * (n + 1) + firstZeroBit m) else none

def lowerSig0 (n : ℕ) : Signature n := sigOfRank n (rkLower0 n)
def lowerSig1 (n : ℕ) : Signature n := sigOfRank n (rkLower1 n)
def lowerSig2 (n : ℕ) : Signature n := sigOfRank n (rkLower2 n)
def lowerSig3 (n : ℕ) : Signature n := sigOfRank n (rkLower3 n)

/-- Canonical 2-element atlas for `[0, γ 1)` at stage `n ≥ 1`. -/
def canonicalInitialAtlas (n : ℕ) : Finset (Signature n) :=
  {lowerSig0 n, lowerSig1 n}

/-- Canonical 4-element atlas for `[0, mu z)` at stage `n ≥ 2`. -/
def canonicalLowerAtlas (n : ℕ) : Finset (Signature n) :=
  {lowerSig0 n, lowerSig1 n, lowerSig2 n, lowerSig3 n}

private theorem firstZeroBit_mersenne (n : ℕ) : firstZeroBit (2 ^ n - 1) = n := by
  induction n with
  | zero => simp [firstZeroBit]
  | succ n ih =>
    have hpos : 1 ≤ 2 ^ n := Nat.one_le_two_pow
    have hpow : 2 ^ (n + 1) = 2 * 2 ^ n := by rw [pow_succ, Nat.mul_comm]
    rw [firstZeroBit]
    have hmod : (2 ^ (n + 1) - 1) % 2 = 1 := by omega
    have hdiv : (2 ^ (n + 1) - 1) / 2 = 2 ^ n - 1 := by omega
    simp [hmod, hdiv, ih]

private theorem secondZeroBit_mersenne (n : ℕ) : secondZeroBit (2 ^ n - 1) = n + 1 := by
  induction n with
  | zero => simp [secondZeroBit, firstZeroBit]
  | succ n ih =>
    have hpos : 1 ≤ 2 ^ n := Nat.one_le_two_pow
    have hpow : 2 ^ (n + 1) = 2 * 2 ^ n := by rw [pow_succ, Nat.mul_comm]
    rw [secondZeroBit]
    have hmod : (2 ^ (n + 1) - 1) % 2 = 1 := by omega
    have hdiv : (2 ^ (n + 1) - 1) / 2 = 2 ^ n - 1 := by omega
    simp [hmod, hdiv, ih]

private theorem secondZeroBit_two_pow_sub_two {n : ℕ} (hn : 1 ≤ n) :
    secondZeroBit (2 ^ n - 2) = n := by
  have h2 : 2 ≤ 2 ^ n := le_trans (by decide : 2 ≤ 2 ^ 1) (pow_le_pow_right₀ (by decide) hn)
  have hpow : 2 ^ n = 2 * 2 ^ (n - 1) := by
    conv_lhs => rw [show n = (n - 1) + 1 by omega, pow_succ, Nat.mul_comm]
  rw [secondZeroBit]
  have hmod : (2 ^ n - 2) % 2 = 0 := by omega
  have hdiv : (2 ^ n - 2) / 2 = 2 ^ (n - 1) - 1 := by omega
  simp [hmod, hdiv, firstZeroBit_mersenne]
  omega

private theorem firstZeroBit_two_pow_sub_two {n : ℕ} (hn : 1 ≤ n) :
    firstZeroBit (2 ^ n - 2) = 0 := by
  have h2 : 2 ≤ 2 ^ n := le_trans (by decide : 2 ≤ 2 ^ 1) (pow_le_pow_right₀ (by decide) hn)
  have hpow : 2 ^ n = 2 * 2 ^ (n - 1) := by
    conv_lhs => rw [show n = (n - 1) + 1 by omega, pow_succ, Nat.mul_comm]
  exact (firstZeroBit_eq_zero_iff _).mpr ⟨2 ^ (n - 1) - 1, by omega⟩

theorem lowerSig0_ne_lowerSig1 {n : ℕ} (hn : 1 ≤ n) : lowerSig0 n ≠ lowerSig1 n := by
  intro h
  have hpos : 2 ≤ 2 ^ n := le_trans (by decide : 2 ≤ 2 ^ 1) (pow_le_pow_right₀ (by decide) hn)
  let a : Letters n := ⟨2 ^ n - 2, by omega⟩
  have h1 := congrFun (congrArg Prod.fst h) a
  have ha1 : a.val + 1 = 2 ^ n - 1 := by simp [a]; omega
  simp [lowerSig0, lowerSig1, sigOfRank, rkLower0, rkLower1, ha1, firstZeroBit_mersenne] at h1

theorem canonicalInitialAtlas_card {n : ℕ} (hn : 1 ≤ n) :
    (canonicalInitialAtlas n).card = 2 := by
  rw [canonicalInitialAtlas, Finset.card_pair (lowerSig0_ne_lowerSig1 hn)]

theorem lowerSig0_ne_lowerSig2 {n : ℕ} (hn : 2 ≤ n) : lowerSig0 n ≠ lowerSig2 n := by
  intro h
  have hpos : 4 ≤ 2 ^ n := le_trans (by decide : 4 ≤ 2 ^ 2) (pow_le_pow_right₀ (by decide) hn)
  let a : Letters n := ⟨2 ^ n - 2, by omega⟩
  have h1 := congrFun (congrArg Prod.fst h) a
  have ha1 : a.val + 1 = 2 ^ n - 1 := by simp [a]; omega
  simp [lowerSig0, lowerSig2, sigOfRank, rkLower0, rkLower2, ha1, secondZeroBit_mersenne] at h1

theorem lowerSig0_ne_lowerSig3 {n : ℕ} (hn : 2 ≤ n) : lowerSig0 n ≠ lowerSig3 n := by
  intro h
  have hpos : 4 ≤ 2 ^ n := le_trans (by decide : 4 ≤ 2 ^ 2) (pow_le_pow_right₀ (by decide) hn)
  let a : Letters n := ⟨2 ^ n - 2, by omega⟩
  have h1 := congrFun (congrArg Prod.fst h) a
  have ha1 : a.val + 1 = 2 ^ n - 1 := by simp [a]; omega
  simp [lowerSig0, lowerSig3, sigOfRank, rkLower0, rkLower3, ha1, secondZeroBit_mersenne] at h1

theorem lowerSig1_ne_lowerSig2 {n : ℕ} (hn : 2 ≤ n) : lowerSig1 n ≠ lowerSig2 n := by
  intro h
  have hpos : 4 ≤ 2 ^ n := le_trans (by decide : 4 ≤ 2 ^ 2) (pow_le_pow_right₀ (by decide) hn)
  let a : Letters n := ⟨2 ^ n - 3, by omega⟩
  have h1 := congrFun (congrArg Prod.fst h) a
  have ha1 : a.val + 1 = 2 ^ n - 2 := by simp [a]; omega
  simp [lowerSig1, lowerSig2, sigOfRank, rkLower1, rkLower2, ha1,
    firstZeroBit_two_pow_sub_two (by omega : 1 ≤ n),
    secondZeroBit_two_pow_sub_two (by omega : 1 ≤ n)] at h1
  omega

theorem lowerSig1_ne_lowerSig3 {n : ℕ} (hn : 2 ≤ n) : lowerSig1 n ≠ lowerSig3 n := by
  intro h
  have hpos : 4 ≤ 2 ^ n := le_trans (by decide : 4 ≤ 2 ^ 2) (pow_le_pow_right₀ (by decide) hn)
  let a : Letters n := ⟨2 ^ n - 3, by omega⟩
  have h1 := congrFun (congrArg Prod.fst h) a
  have ha1 : a.val + 1 = 2 ^ n - 2 := by simp [a]; omega
  simp [lowerSig1, lowerSig3, sigOfRank, rkLower1, rkLower3, ha1,
    firstZeroBit_two_pow_sub_two (by omega : 1 ≤ n),
    secondZeroBit_two_pow_sub_two (by omega : 1 ≤ n)] at h1
  omega

theorem lowerSig2_ne_lowerSig3 {n : ℕ} (hn : 3 ≤ n) : lowerSig2 n ≠ lowerSig3 n := by
  intro h
  have hpos : 8 ≤ 2 ^ n := le_trans (by decide : 8 ≤ 2 ^ 3) (pow_le_pow_right₀ (by decide) hn)
  let a : Letters n := ⟨1, by omega⟩
  let b : Letters n := ⟨0, by omega⟩
  have h2 := congrFun (congrFun (congrArg Prod.snd h) a) b
  have hs2 : secondZeroBit 2 = 2 := by simp [secondZeroBit, firstZeroBit]
  have hs1 : secondZeroBit 1 = 2 := by
    rw [secondZeroBit]; simp [secondZeroBit, firstZeroBit]
  have hf2 : firstZeroBit 2 = 0 := by simp [firstZeroBit]
  have hf1 : firstZeroBit 1 = 1 := by rw [firstZeroBit]; simp [firstZeroBit]
  simp [lowerSig2, lowerSig3, sigOfRank, rkLower2, rkLower3, a, b, hs2, hs1, hf2, hf1,
    show 2 < n by omega] at h2

/-- At `n = 2`, `lowerSig2 2 = lowerSig3 2` (only `m = 4` is live on `[γ 1, mu z)`), so
    `canonicalLowerAtlas 2` has cardinality `3`; for every `n ≥ 3`, all 4 signatures are distinct
    and `canonicalLowerAtlas n` has cardinality `4`. -/
theorem canonicalLowerAtlas_card_two : (canonicalLowerAtlas 2).card = 3 := by
  have hs1 : secondZeroBit 1 = 2 := by rw [secondZeroBit]; simp [secondZeroBit, firstZeroBit]
  have hs2 : secondZeroBit 2 = 2 := by simp [secondZeroBit, firstZeroBit]
  have hs3 : secondZeroBit 3 = 3 := secondZeroBit_mersenne 2
  have hs4 : secondZeroBit 4 = 1 := (secondZeroBit_eq_one_iff 4).mpr ⟨1, rfl⟩
  have hf4 : firstZeroBit 4 = 0 := (firstZeroBit_eq_zero_iff 4).mpr ⟨2, rfl⟩
  have heq : lowerSig2 2 = lowerSig3 2 := by
    apply Prod.ext
    · funext a
      fin_cases a <;> simp [lowerSig2, lowerSig3, sigOfRank, rkLower2, rkLower3, hs1, hs2, hs3, hs4]
    · funext a b
      fin_cases a <;> fin_cases b <;>
        simp [lowerSig2, lowerSig3, sigOfRank, rkLower2, rkLower3, hs1, hs2, hs3, hs4, hf4]
  rw [canonicalLowerAtlas, heq]
  have h01 := lowerSig0_ne_lowerSig1 (by omega : 1 ≤ 2)
  have h03 := lowerSig0_ne_lowerSig3 (by omega : 2 ≤ 2)
  have h13 := lowerSig1_ne_lowerSig3 (by omega : 2 ≤ 2)
  simp [Finset.card_insert_of_notMem, h01, h03, h13]

theorem canonicalLowerAtlas_card {n : ℕ} (hn : 3 ≤ n) :
    (canonicalLowerAtlas n).card = 4 := by
  rw [canonicalLowerAtlas]
  have h01 := lowerSig0_ne_lowerSig1 (by omega : 1 ≤ n)
  have h02 := lowerSig0_ne_lowerSig2 (by omega : 2 ≤ n)
  have h03 := lowerSig0_ne_lowerSig3 (by omega : 2 ≤ n)
  have h12 := lowerSig1_ne_lowerSig2 (by omega : 2 ≤ n)
  have h13 := lowerSig1_ne_lowerSig3 (by omega : 2 ≤ n)
  have h23 := lowerSig2_ne_lowerSig3 hn
  simp [Finset.card_insert_of_notMem, h01, h02, h03, h12, h13, h23]

end CanonicalLowerSignatures

/-! ## Section 4. Exact Action Laws and Signature Classification on `[0, mu z)` -/

section LowerBandActions

variable {o : Ordinal.{u}} {ho : IsSuccPrelimit o}

private noncomputable abbrev k0' (z : Self ho) : Set.Iio o := (universeAlgebra ho).crit z
private noncomputable abbrev k1' (z : Self ho) : Set.Iio o := (universeAlgebra ho).act z (k0' z)
private noncomputable abbrev k2' (z : Self ho) : Set.Iio o := (universeAlgebra ho).act z (k1' z)

private theorem gamma_zero_eq_k0 (z : Self ho) :
    RealizeAbstractTables.gamma (universeAlgebra ho) z 0 = k0' z := rfl

private theorem gamma_one_eq_k1 (z : Self ho) :
    RealizeAbstractTables.gamma (universeAlgebra ho) z 1 = k1' z := by
  have h := act_num_two_pow_gamma (universeAlgebra ho) z 0
  simpa [RealizeAbstractTables.one, gamma_zero_eq_k0, k1'] using h.symm

private theorem gamma_two_eq_k2 (z : Self ho) :
    RealizeAbstractTables.gamma (universeAlgebra ho) z 2 = k2' z := by
  have h := act_num_mersenne_gamma_one (universeAlgebra ho) z (by omega : 1 ≤ 1)
  simpa [RealizeAbstractTables.one, gamma_one_eq_k1, k2'] using h.symm

private theorem mu_lt_gamma_two (z : Self ho) :
    mu z < RealizeAbstractTables.gamma (universeAlgebra ho) z 2 := by
  rw [gamma_two_eq_k2]; exact mu_lt_k2 z

private theorem gamma_one_lt_mu (z : Self ho) :
    RealizeAbstractTables.gamma (universeAlgebra ho) z 1 < mu z := by
  rw [gamma_one_eq_k1]; exact k1_lt_mu z

private theorem exists_lt_gamma_zero (z : Self ho) :
    ∃ x : Set.Iio o, x < RealizeAbstractTables.gamma (universeAlgebra ho) z 0 := by
  have hpos : (0 : Ordinal.{u}) < (RealizeAbstractTables.gamma (universeAlgebra ho) z 0).val := by
    rw [gamma_zero_eq_k0]
    change (0 : Ordinal.{u}) < (firstMove z.val).val
    exact (Ordinal.omega0_pos).trans (Strong.above_omega z.prop)
  exact ⟨⟨0, hpos.trans (RealizeAbstractTables.gamma (universeAlgebra ho) z 0).prop⟩, hpos⟩

private theorem sig_eq_sigOfRank (z : Self ho) (n : ℕ) (x : Set.Iio o)
    (rk : Letters n → Option ℕ)
    (hlive : ∀ a : Letters n,
      output z n a x < RealizeAbstractTables.gamma (universeAlgebra ho) z n ↔ (rk a).isSome = true)
    (hord : ∀ a b : Letters n, ∀ ra rb : ℕ, rk a = some ra → rk b = some rb →
      (output z n a x < output z n b x ↔ ra < rb)) :
    sig z n x = sigOfRank n rk := by
  apply Prod.ext
  · funext a
    simp only [sig, sigOfRank]
    by_cases h : (rk a).isSome = true
    · simp [h, (hlive a).mpr h]
    · simp [h, mt (hlive a).mp h]
  · funext a b
    simp only [sig, sigOfRank]
    cases ha : rk a with
    | none =>
      have hna : ¬ output z n a x < RealizeAbstractTables.gamma (universeAlgebra ho) z n := by
        rw [hlive a, ha]; simp
      simp [hna]
    | some ra =>
      cases hb : rk b with
      | none =>
        have hnb : ¬ output z n b x < RealizeAbstractTables.gamma (universeAlgebra ho) z n := by
          rw [hlive b, hb]; simp
        simp [hnb]
      | some rb =>
        have hla : output z n a x < RealizeAbstractTables.gamma (universeAlgebra ho) z n :=
          (hlive a).mpr (by simp [ha])
        have hlb : output z n b x < RealizeAbstractTables.gamma (universeAlgebra ho) z n :=
          (hlive b).mpr (by simp [hb])
        have hlt := hord a b ra rb ha hb
        by_cases h : ra < rb
        · simp [hla, hlb, h, hlt.mpr h]
        · simp [hla, hlb, h, mt hlt.mp h]

/-! ### Band `[0, γ 0)` -/

/-- On `[0, γ 0)`, every numeral fixes `x`, so `sig z n x = lowerSig0 n` for all `n`. -/
theorem sig_eq_lowerSig0 (z : Self ho) (n : ℕ) {x : Set.Iio o}
    (hx : x < gamma (universeAlgebra ho) z 0) :
    sig z n x = lowerSig0 n := by
  have hfix : ∀ a : Letters n, output z n a x = x := fun a =>
    act_num_fix_of_dvd (universeAlgebra ho) z (k := 0) (Nat.succ_pos _) (one_dvd _) hx
  have hx_lt : x < gamma (universeAlgebra ho) z n :=
    hx.trans_le ((RealizeAbstractTables.strict (universeAlgebra ho) z).monotone (Nat.zero_le n))
  apply sig_eq_sigOfRank z n x (rkLower0 n)
  · intro a; simp [hfix a, hx_lt, rkLower0]
  · intro a b ra rb ha hb
    simp [rkLower0] at ha hb
    subst ha; subst hb
    simp [hfix a, hfix b]

/-! ### Band `[γ 0, γ 1)` -/

private theorem act_num_mersenne_mem_band (z : Self ho) {k : ℕ} (hk : 1 ≤ k)
    {x : Set.Iio o} (hlo : gamma (universeAlgebra ho) z 0 ≤ x)
    (hhi : x < gamma (universeAlgebra ho) z 1) :
    gamma (universeAlgebra ho) z k ≤ (universeAlgebra ho).act (num (universeAlgebra ho) z (2 ^ k - 1)) x ∧
    (universeAlgebra ho).act (num (universeAlgebra ho) z (2 ^ k - 1)) x < gamma (universeAlgebra ho) z (k + 1) := by
  constructor
  · rw [← act_num_mersenne_gamma_zero (universeAlgebra ho) z hk]
    exact ((universeAlgebra ho).act_strictMono _).monotone hlo
  · rw [← act_num_mersenne_gamma_one (universeAlgebra ho) z hk]
    exact (universeAlgebra ho).act_strictMono _ hhi

private theorem positiveResidue_of_mod {d m r : ℕ} (_hd : 0 < d) (hm : 0 < m)
    (hr : 0 < r) (hr_lt : r < d) (hmod : m % d = r) :
    PositiveResidue d m = r := by
  have hdiv := Nat.div_add_mod m d
  have hm1 : m - 1 = d * (m / d) + (r - 1) := by omega
  simp only [PositiveResidue]
  rw [hm1, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
  omega

/-- Exact band-1 action law: for `γ 0 ≤ x < γ 1` and `m ≥ 1`, let `f = firstZeroBit m`.
    If `f = 0`, `(num m)(x) = x ∈ [γ 0, γ 1)`.
    If `f ≥ 1`, `(num m)(x) = (num (2^f - 1))(x) ∈ [γ f, γ (f + 1))`. -/
theorem act_num_band1 (z : Self ho) {m : ℕ} (hm : 0 < m) {x : Set.Iio o}
    (hlo : gamma (universeAlgebra ho) z 0 ≤ x) (hhi : x < gamma (universeAlgebra ho) z 1) :
    let f := firstZeroBit m
    (f = 0 → (universeAlgebra ho).act (num (universeAlgebra ho) z m) x = x) ∧
    (1 ≤ f → (universeAlgebra ho).act (num (universeAlgebra ho) z m) x =
      (universeAlgebra ho).act (num (universeAlgebra ho) z (2 ^ f - 1)) x) ∧
    gamma (universeAlgebra ho) z f ≤ (universeAlgebra ho).act (num (universeAlgebra ho) z m) x ∧
    (universeAlgebra ho).act (num (universeAlgebra ho) z m) x < gamma (universeAlgebra ho) z (f + 1) := by
  intro f
  by_cases hf : f = 0
  · have hdvd : 2 ^ 1 ∣ m := by simpa using (firstZeroBit_eq_zero_iff m).mp hf
    have hfix : (universeAlgebra ho).act (num (universeAlgebra ho) z m) x = x :=
      act_num_fix_of_dvd (universeAlgebra ho) z hm hdvd hhi
    refine ⟨fun _ => hfix, fun h1 => by omega, ?_, ?_⟩
    · simpa [hf, hfix] using hlo
    · simpa [hf, hfix] using hhi
  · have hf1 : 1 ≤ f := by omega
    have h2f : 2 ≤ 2 ^ f := le_trans (by decide : 2 ≤ 2 ^ 1) (pow_le_pow_right₀ (by decide) hf1)
    have hr_pos : 0 < 2 ^ f - 1 := by omega
    have hpow : 2 ^ (f + 1) = 2 * 2 ^ f := by rw [pow_succ, Nat.mul_comm]
    have hr_lt : 2 ^ f - 1 < 2 ^ (f + 1) := by omega
    have hres : PositiveResidue (2 ^ (f + 1)) m = 2 ^ f - 1 :=
      positiveResidue_of_mod (Nat.two_pow_pos _) hm hr_pos hr_lt (mod_two_pow_firstZeroBit_succ m)
    have hband := act_num_mersenne_mem_band z hf1 hlo hhi
    have heq : (universeAlgebra ho).act (num (universeAlgebra ho) z m) x =
        (universeAlgebra ho).act (num (universeAlgebra ho) z (2 ^ f - 1)) x :=
      act_num_mod_eq (universeAlgebra ho) z hm hr_pos hr_lt.le hres (.inl hband.2)
    refine ⟨fun h0 => absurd h0 hf, fun _ => heq, ?_, ?_⟩
    · rw [heq]; exact hband.1
    · rw [heq]; exact hband.2

/-- On `[γ 0, γ 1)`, `sig z n x = lowerSig1 n` for every `n ≥ 1`. -/
theorem sig_eq_lowerSig1 (z : Self ho) {n : ℕ} (hn : 1 ≤ n) {x : Set.Iio o}
    (hlo : gamma (universeAlgebra ho) z 0 ≤ x) (hhi : x < gamma (universeAlgebra ho) z 1) :
    sig z n x = lowerSig1 n := by
  apply sig_eq_sigOfRank z n x (rkLower1 n)
  · intro a
    have hm1 : 1 ≤ a.val + 1 := by omega
    have hmn : a.val + 1 ≤ 2 ^ n := a.isLt
    have hact := act_num_band1 z hm1 hlo hhi
    simp only [rkLower1]
    by_cases hfn : firstZeroBit (a.val + 1) < n
    · have hlt : output z n a x < gamma (universeAlgebra ho) z n :=
        hact.2.2.2.trans_le
          ((RealizeAbstractTables.strict (universeAlgebra ho) z).monotone (by omega))
      simp [hfn, hlt]
    · have hm_eq : a.val + 1 = 2 ^ n - 1 := by
        by_contra hne
        exact hfn ((firstZeroBit_lt_iff hn hm1 hmn).mpr hne)
      have hge : gamma (universeAlgebra ho) z n ≤ output z n a x := by
        change gamma (universeAlgebra ho) z n ≤ (universeAlgebra ho).act (num (universeAlgebra ho) z (a.val + 1)) x
        rw [hm_eq]
        exact (act_num_mersenne_mem_band z hn hlo hhi).1
      simp [hfn, hge.not_gt]
  · intro a b ra rb ha hb
    simp only [rkLower1] at ha hb
    split_ifs at ha with hfa
    split_ifs at hb with hfb
    injection ha with ha'; subst ha'
    injection hb with hb'; subst hb'
    have hA := act_num_band1 z (by omega : 0 < a.val + 1) hlo hhi
    have hB := act_num_band1 z (by omega : 0 < b.val + 1) hlo hhi
    constructor
    · intro hlt
      by_contra! hge
      rcases eq_or_lt_of_le hge with heq | hgt
      · have hval : output z n a x = output z n b x := by
          change (universeAlgebra ho).act (num (universeAlgebra ho) z (a.val + 1)) x =
            (universeAlgebra ho).act (num (universeAlgebra ho) z (b.val + 1)) x
          by_cases h0 : firstZeroBit (b.val + 1) = 0
          · rw [hA.1 (by omega), hB.1 h0]
          · rw [hA.2.1 (by omega), hB.2.1 (by omega), heq]
        exact hlt.ne hval
      · have hba : output z n b x < output z n a x :=
          hB.2.2.2.trans_le
            (((RealizeAbstractTables.strict (universeAlgebra ho) z).monotone (by omega)).trans hA.2.2.1)
        exact hlt.asymm hba
    · intro hlt
      exact hA.2.2.2.trans_le
        (((RealizeAbstractTables.strict (universeAlgebra ho) z).monotone (by omega)).trans hB.2.2.1)

/-! ### Band `[γ 1, mu z)` -/

/-- The canonical shifted-Mersenne numeral `ms k j = 2^(k + 1) - 1 - 2^j` (`k ≥ 1`, `0 ≤ j ≤ k`). -/
private def ms (k j : ℕ) : ℕ := 2 ^ (k + 1) - 1 - 2 ^ j

private theorem ms_pos {k j : ℕ} (hk : 1 ≤ k) (hj : j ≤ k) : 0 < ms k j := by
  have h1 : 2 ^ j ≤ 2 ^ k := pow_le_pow_right₀ (by decide) hj
  have h2 : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [pow_succ, Nat.mul_comm]
  have h3 : 2 ≤ 2 ^ k := le_trans (by decide : 2 ≤ 2 ^ 1) (pow_le_pow_right₀ (by decide) hk)
  simp only [ms]; omega

private theorem ms_le_two_pow {k j : ℕ} : ms k j ≤ 2 ^ (k + 1) := by
  exact (Nat.sub_le _ _).trans (Nat.sub_le _ _)

private theorem ms_step {k j : ℕ} (hk : 1 ≤ k) (hj : j ≤ k) :
    ms (k + 1) j = 2 ^ (k + 1) + ms k j := by
  have h1 : 2 ^ j ≤ 2 ^ k := pow_le_pow_right₀ (by decide) hj
  have h2 : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [pow_succ, Nat.mul_comm]
  have h3 : 2 ^ (k + 2) = 2 * 2 ^ (k + 1) := by rw [pow_succ, Nat.mul_comm]
  have h4 : 2 ≤ 2 ^ k := le_trans (by decide : 2 ≤ 2 ^ 1) (pow_le_pow_right₀ (by decide) hk)
  simp only [ms]; omega

private theorem ms_top (k : ℕ) : ms k k = 2 ^ k - 1 := by
  have h1 : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [pow_succ, Nat.mul_comm]
  have h2 : 1 ≤ 2 ^ k := Nat.one_le_two_pow
  simp only [ms]; omega

private theorem act_num_mersenne_step (z : Self ho) {k : ℕ} (hk : 1 ≤ k)
    {u : Set.Iio o} (hlo : gamma (universeAlgebra ho) z 0 ≤ u)
    (hhi : u < gamma (universeAlgebra ho) z 1) :
    (universeAlgebra ho).act (num (universeAlgebra ho) z (2 ^ (k + 2) - 1)) u =
      (universeAlgebra ho).act (num (universeAlgebra ho) z (2 ^ (k + 1)))
        ((universeAlgebra ho).act (num (universeAlgebra ho) z (2 ^ (k + 1) - 1)) u) := by
  have hpow : 2 ^ (k + 2) = 2 * 2 ^ (k + 1) := by rw [pow_succ, Nat.mul_comm]
  have h2k : 2 ≤ 2 ^ (k + 1) :=
    le_trans (by decide : 2 ≤ 2 ^ 1) (pow_le_pow_right₀ (by decide) (by omega))
  have hadd : 2 ^ (k + 2) - 1 = 2 ^ (k + 1) + (2 ^ (k + 1) - 1) := by omega
  have hu : u < gamma (universeAlgebra ho) z (k + 1) :=
    hhi.trans_le ((RealizeAbstractTables.strict (universeAlgebra ho) z).monotone (by omega))
  have hlt : (universeAlgebra ho).act (num (universeAlgebra ho) z (2 ^ (k + 1) + (2 ^ (k + 1) - 1))) u <
      gamma (universeAlgebra ho) z ((k + 1) + 2) := by
    rw [← hadd]
    exact (act_num_mersenne_mem_band z (by omega : 1 ≤ k + 2) hlo hhi).2
  rw [hadd]
  exact act_num_two_pow_add_eq (universeAlgebra ho) z (by omega) (by omega) hu (.inr hlt)

/-- Unified induction on `k ≥ 1` for the shifted-Mersenne numerals `ms k j = 2^(k+1) - 1 - 2^j`
    acting on `[γ 1, mu z)`:
    1. On `range(z) ∩ [γ 1, mu z)` (`x = z(u)` with `γ 0 ≤ u < γ 1`), all `j ≤ k` collapse to
       `(num (2^(k+1) - 1))(u)`.
    2. For every `x ∈ [γ 1, mu z)` and `j ≤ k`, `(num (ms k j))(x) ∈ [γ (k + 1), γ (k + 2))`.
    3. For every `x ∈ [γ 1, mu z) \ range(z)`, `(num (ms k j))(x)` is strictly increasing in `j ≤ k`. -/
private theorem mersenne_shift_spec (z : Self ho) :
    ∀ k : ℕ, 1 ≤ k →
      (∀ u : Set.Iio o, gamma (universeAlgebra ho) z 0 ≤ u → u < gamma (universeAlgebra ho) z 1 →
        ∀ j ≤ k, (universeAlgebra ho).act (num (universeAlgebra ho) z (ms k j))
          ((universeAlgebra ho).act z u) =
          (universeAlgebra ho).act (num (universeAlgebra ho) z (2 ^ (k + 1) - 1)) u) ∧
      (∀ x : Set.Iio o, gamma (universeAlgebra ho) z 1 ≤ x → x < mu z →
        ∀ j ≤ k,
          gamma (universeAlgebra ho) z (k + 1) ≤
            (universeAlgebra ho).act (num (universeAlgebra ho) z (ms k j)) x ∧
          (universeAlgebra ho).act (num (universeAlgebra ho) z (ms k j)) x <
            gamma (universeAlgebra ho) z (k + 2)) ∧
      (∀ x : Set.Iio o, gamma (universeAlgebra ho) z 1 ≤ x → x < mu z →
        (∀ u : Set.Iio o, (universeAlgebra ho).act z u ≠ x) →
        ∀ j₁ j₂ : ℕ, j₁ < j₂ → j₂ ≤ k →
          (universeAlgebra ho).act (num (universeAlgebra ho) z (ms k j₁)) x <
          (universeAlgebra ho).act (num (universeAlgebra ho) z (ms k j₂)) x) := by
  intro k hk
  induction k with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero =>
      -- Base case `k = 1`: `ms 1 0 = 2`, `ms 1 1 = 1`.
      have hms0 : ms 1 0 = 2 := by decide
      have hms1 : ms 1 1 = 1 := by decide
      refine ⟨?_, ?_, ?_⟩
      · intro u hlo hhi j hj
        have h3 : (universeAlgebra ho).act (num (universeAlgebra ho) z 3) u =
            (universeAlgebra ho).act (num (universeAlgebra ho) z 2) ((universeAlgebra ho).act z u) := by
          have hlt : (universeAlgebra ho).act (num (universeAlgebra ho) z (2 ^ 1 + 1)) u <
              gamma (universeAlgebra ho) z (1 + 2) :=
            (act_num_mersenne_mem_band z (by omega : 1 ≤ 2) hlo hhi).2
          have h := act_num_two_pow_add_eq (universeAlgebra ho) z (k := 1) (r := 1)
            (by omega) (by omega) hhi (.inr hlt)
          simpa [RealizeAbstractTables.one] using h
        have hself : (universeAlgebra ho).act (num (universeAlgebra ho) z 2)
            ((universeAlgebra ho).act z u) = (universeAlgebra ho).act z ((universeAlgebra ho).act z u) :=
          (self_app_eq_iff_mem_range z ((universeAlgebra ho).act z u)).mpr ⟨u, rfl⟩
        have hj01 : j = 0 ∨ j = 1 := by omega
        rcases hj01 with rfl | rfl
        · rw [hms0]; exact h3.symm
        · rw [hms1, RealizeAbstractTables.one]; exact (hself.symm.trans h3.symm)
      · intro x hlo hhi j hj
        have hj01 : j = 0 ∨ j = 1 := by omega
        have hzx : (universeAlgebra ho).act z x < gamma (universeAlgebra ho) z 3 :=
          (act_z_lt_gamma_three_iff z x).mpr hhi
        rcases hj01 with rfl | rfl
        · rw [hms0]
          refine ⟨?_, (self_app_le z x).trans_lt hzx⟩
          rw [← act_num_two_pow_gamma (universeAlgebra ho) z 1]
          exact ((universeAlgebra ho).act_strictMono _).monotone hlo
        · rw [hms1, RealizeAbstractTables.one]
          refine ⟨?_, hzx⟩
          have hg2 : (universeAlgebra ho).act z (gamma (universeAlgebra ho) z 1) =
              gamma (universeAlgebra ho) z 2 := by
            have h := act_num_mersenne_gamma_one (universeAlgebra ho) z (by omega : 1 ≤ 1)
            simpa [RealizeAbstractTables.one] using h
          rw [← hg2]
          exact ((universeAlgebra ho).act_strictMono z).monotone hlo
      · intro x _ _ hgap j₁ j₂ hlt hj₂
        have hj1 : j₁ = 0 := by omega
        have hj2 : j₂ = 1 := by omega
        subst hj1; subst hj2
        rw [hms0, hms1, RealizeAbstractTables.one]
        exact (self_app_lt_iff_not_mem_range z x).mpr (fun ⟨u, hu⟩ => hgap u hu)
    | succ k =>
      -- Step `k + 1 → k + 2` (let `m = k + 1 ≥ 1`).
      set m := k + 1
      have hm1 : 1 ≤ m := by omega
      obtain ⟨ih_range, ih_bounds, ih_strict⟩ := ih hm1
      -- Helper: for any `x ∈ [γ 1, mu z)` and `j ≤ m`, `num (ms (m+1) j) x = num (2^(m+1)) (num (ms m j) x)`
      -- and it lies in `[γ (m+2), γ (m+3))`.
      have hstep_le : ∀ x : Set.Iio o, gamma (universeAlgebra ho) z 1 ≤ x → x < mu z →
          ∀ j ≤ m,
            (universeAlgebra ho).act (num (universeAlgebra ho) z (ms (m + 1) j)) x =
              (universeAlgebra ho).act (num (universeAlgebra ho) z (2 ^ (m + 1)))
                ((universeAlgebra ho).act (num (universeAlgebra ho) z (ms m j)) x) ∧
            gamma (universeAlgebra ho) z (m + 2) ≤
              (universeAlgebra ho).act (num (universeAlgebra ho) z (ms (m + 1) j)) x ∧
            (universeAlgebra ho).act (num (universeAlgebra ho) z (ms (m + 1) j)) x <
              gamma (universeAlgebra ho) z (m + 3) := by
        intro x hlo hhi j hj
        obtain ⟨u, hu_lt_k1, hx_lt_zu⟩ := lt_mu_exists z hhi
        have hu_lt : u < gamma (universeAlgebra ho) z 1 := by rwa [gamma_one_eq_k1]
        have hu_ge : gamma (universeAlgebra ho) z 0 ≤ u := by
          have h1 : (universeAlgebra ho).act z (gamma (universeAlgebra ho) z 0) <
              (universeAlgebra ho).act z u := by
            have hg1 : (universeAlgebra ho).act z (gamma (universeAlgebra ho) z 0) =
                gamma (universeAlgebra ho) z 1 := by
              have := act_num_two_pow_gamma (universeAlgebra ho) z 0
              simpa [RealizeAbstractTables.one] using this
            rw [hg1]; exact hlo.trans_lt hx_lt_zu
          exact (((universeAlgebra ho).act_strictMono z).lt_iff_lt.mp h1).le
        have hx_lt_gm : x < gamma (universeAlgebra ho) z (m + 1) :=
          hhi.trans ((mu_lt_gamma_two z).trans_le
            ((RealizeAbstractTables.strict (universeAlgebra ho) z).monotone (by omega)))
        have hlt_inner : (universeAlgebra ho).act (num (universeAlgebra ho) z (ms m j)) x <
            (universeAlgebra ho).act (num (universeAlgebra ho) z (2 ^ (m + 1) - 1)) u := by
          calc (universeAlgebra ho).act (num (universeAlgebra ho) z (ms m j)) x
              < (universeAlgebra ho).act (num (universeAlgebra ho) z (ms m j))
                  ((universeAlgebra ho).act z u) :=
                (universeAlgebra ho).act_strictMono _ hx_lt_zu
            _ = (universeAlgebra ho).act (num (universeAlgebra ho) z (2 ^ (m + 1) - 1)) u :=
                ih_range u hu_ge hu_lt j hj
        have hlt_outer :
            (universeAlgebra ho).act (num (universeAlgebra ho) z (2 ^ (m + 1)))
              ((universeAlgebra ho).act (num (universeAlgebra ho) z (ms m j)) x) <
            gamma (universeAlgebra ho) z (m + 3) := by
          calc (universeAlgebra ho).act (num (universeAlgebra ho) z (2 ^ (m + 1)))
                ((universeAlgebra ho).act (num (universeAlgebra ho) z (ms m j)) x)
              < (universeAlgebra ho).act (num (universeAlgebra ho) z (2 ^ (m + 1)))
                  ((universeAlgebra ho).act (num (universeAlgebra ho) z (2 ^ (m + 1) - 1)) u) :=
                (universeAlgebra ho).act_strictMono _ hlt_inner
            _ = (universeAlgebra ho).act (num (universeAlgebra ho) z (2 ^ (m + 2) - 1)) u :=
                (act_num_mersenne_step z hm1 hu_ge hu_lt).symm
            _ < gamma (universeAlgebra ho) z (m + 3) :=
                (act_num_mersenne_mem_band z (by omega : 1 ≤ m + 2) hu_ge hu_lt).2
        have hcomp :
            (universeAlgebra ho).act (num (universeAlgebra ho) z (ms (m + 1) j)) x =
            (universeAlgebra ho).act (num (universeAlgebra ho) z (2 ^ (m + 1)))
              ((universeAlgebra ho).act (num (universeAlgebra ho) z (ms m j)) x) := by
          rw [ms_step hm1 hj]
          exact act_num_two_pow_add_eq (universeAlgebra ho) z (ms_pos hm1 hj) ms_le_two_pow
            hx_lt_gm (.inl hlt_outer)
        have hge_outer :
            gamma (universeAlgebra ho) z (m + 2) ≤
            (universeAlgebra ho).act (num (universeAlgebra ho) z (2 ^ (m + 1)))
              ((universeAlgebra ho).act (num (universeAlgebra ho) z (ms m j)) x) := by
          rw [← act_num_two_pow_gamma (universeAlgebra ho) z (m + 1)]
          exact ((universeAlgebra ho).act_strictMono _).monotone (ih_bounds x hlo hhi j hj).1
        exact ⟨hcomp, hcomp ▸ hge_outer, hcomp ▸ hlt_outer⟩
      -- Helper for `j = m + 1` on `range(z)`:
      have htop_range : ∀ u : Set.Iio o,
          gamma (universeAlgebra ho) z 0 ≤ u → u < gamma (universeAlgebra ho) z 1 →
          (universeAlgebra ho).act (num (universeAlgebra ho) z (2 ^ (m + 1) - 1))
            ((universeAlgebra ho).act z u) =
          (universeAlgebra ho).act (num (universeAlgebra ho) z (2 ^ (m + 2) - 1)) u := by
        intro u hlo hhi
        have hpos : 0 < 2 ^ (m + 1) - 1 := by
          have : 2 ≤ 2 ^ (m + 1) :=
            le_trans (by decide : 2 ≤ 2 ^ 1) (pow_le_pow_right₀ (by decide) (by omega))
          omega
        rw [← (universeAlgebra ho).act_app, ← RealizeAbstractTables.succ (universeAlgebra ho) z hpos,
          Nat.sub_add_cancel Nat.one_le_two_pow, ← act_num_mersenne_step z hm1 hlo hhi]
      refine ⟨?_, ?_, ?_⟩
      · -- (1) `range_eq` for `m + 1`
        intro u hlo hhi j hj
        have hzu_lo : gamma (universeAlgebra ho) z 1 ≤ (universeAlgebra ho).act z u := by
          have hg1 : (universeAlgebra ho).act z (gamma (universeAlgebra ho) z 0) =
              gamma (universeAlgebra ho) z 1 := by
            have := act_num_two_pow_gamma (universeAlgebra ho) z 0
            simpa [RealizeAbstractTables.one] using this
          rw [← hg1]
          exact ((universeAlgebra ho).act_strictMono z).monotone hlo
        have hzu_hi : (universeAlgebra ho).act z u < mu z := by
          apply act_z_lt_mu z
          change u < k1' z
          rwa [← gamma_one_eq_k1]
        rcases Nat.lt_or_eq_of_le hj with hlt | rfl
        · have hjm : j ≤ m := by omega
          rw [(hstep_le _ hzu_lo hzu_hi j hjm).1, ih_range u hlo hhi j hjm,
            ← act_num_mersenne_step z hm1 hlo hhi]
        · rw [ms_top]
          exact htop_range u hlo hhi
      · -- (2) `bounds` for `m + 1`
        intro x hlo hhi j hj
        rcases Nat.lt_or_eq_of_le hj with hlt | rfl
        · have hjm : j ≤ m := by omega
          exact ⟨(hstep_le x hlo hhi j hjm).2.1, (hstep_le x hlo hhi j hjm).2.2⟩
        · rw [ms_top]
          obtain ⟨u, hu_lt_k1, hx_lt_zu⟩ := lt_mu_exists z hhi
          have hu_lt : u < gamma (universeAlgebra ho) z 1 := by rwa [gamma_one_eq_k1]
          have hu_ge : gamma (universeAlgebra ho) z 0 ≤ u := by
            have hg1 : (universeAlgebra ho).act z (gamma (universeAlgebra ho) z 0) =
                gamma (universeAlgebra ho) z 1 := by
              have := act_num_two_pow_gamma (universeAlgebra ho) z 0
              simpa [RealizeAbstractTables.one] using this
            have h1 : (universeAlgebra ho).act z (gamma (universeAlgebra ho) z 0) <
                (universeAlgebra ho).act z u := by rw [hg1]; exact hlo.trans_lt hx_lt_zu
            exact (((universeAlgebra ho).act_strictMono z).lt_iff_lt.mp h1).le
          refine ⟨?_, ?_⟩
          · rw [← act_num_mersenne_gamma_one (universeAlgebra ho) z (by omega : 1 ≤ m + 1)]
            exact ((universeAlgebra ho).act_strictMono _).monotone hlo
          · calc (universeAlgebra ho).act (num (universeAlgebra ho) z (2 ^ (m + 1) - 1)) x
                < (universeAlgebra ho).act (num (universeAlgebra ho) z (2 ^ (m + 1) - 1))
                    ((universeAlgebra ho).act z u) :=
                  (universeAlgebra ho).act_strictMono _ hx_lt_zu
              _ = (universeAlgebra ho).act (num (universeAlgebra ho) z (2 ^ (m + 2) - 1)) u :=
                  htop_range u hu_ge hu_lt
              _ < gamma (universeAlgebra ho) z (m + 3) :=
                  (act_num_mersenne_mem_band z (by omega : 1 ≤ m + 2) hu_ge hu_lt).2
      · -- (3) `strict_off_range` for `m + 1`
        intro x hlo hhi hgap j₁ j₂ hlt hj₂
        have hstep_lt : ∀ a b : ℕ, a < b → b ≤ m →
            (universeAlgebra ho).act (num (universeAlgebra ho) z (ms (m + 1) a)) x <
            (universeAlgebra ho).act (num (universeAlgebra ho) z (ms (m + 1) b)) x := by
          intro a b hab hbm
          rw [(hstep_le x hlo hhi a (by omega)).1, (hstep_le x hlo hhi b hbm).1]
          exact (universeAlgebra ho).act_strictMono _ (ih_strict x hlo hhi hgap a b hab hbm)
        rcases Nat.lt_or_eq_of_le hj₂ with hj2_lt | rfl
        · exact hstep_lt j₁ j₂ hlt (by omega)
        · -- Need `num (ms (m+1) j₁) x < num (ms (m+1) (m+1)) x`; reduce to `j₁ = m`.
          have hlast :
              (universeAlgebra ho).act (num (universeAlgebra ho) z (ms (m + 1) m)) x <
              (universeAlgebra ho).act (num (universeAlgebra ho) z (ms (m + 1) (m + 1))) x := by
            rw [(hstep_le x hlo hhi m le_rfl).1, ms_top]
            let v := adj z x
            obtain ⟨u, hu_lt_k1, hx_lt_zu⟩ := lt_mu_exists z hhi
            have hv_lt : v < gamma (universeAlgebra ho) z 1 := by
              have hvu : v ≤ u := (adj_le_iff z x u).mpr hx_lt_zu.le
              exact hvu.trans_lt (by rwa [gamma_one_eq_k1])
            have hv_ge : gamma (universeAlgebra ho) z 0 ≤ v := by
              have hg1 : (universeAlgebra ho).act z (gamma (universeAlgebra ho) z 0) =
                  gamma (universeAlgebra ho) z 1 := by
                have := act_num_two_pow_gamma (universeAlgebra ho) z 0
                simpa [RealizeAbstractTables.one] using this
              have hle : (universeAlgebra ho).act z (gamma (universeAlgebra ho) z 0) ≤
                  (universeAlgebra ho).act z v := by
                rw [hg1]; exact hlo.trans (le_act_adj z x)
              exact ((universeAlgebra ho).act_strictMono z).le_iff_le.mp hle
            have hx_lt_zv : x < (universeAlgebra ho).act z v :=
              lt_of_le_of_ne (le_act_adj z x) (Ne.symm (hgap v))
            have hinner : (universeAlgebra ho).act (num (universeAlgebra ho) z (ms m m)) x <
                (universeAlgebra ho).act (num (universeAlgebra ho) z (2 ^ (m + 1) - 1)) v := by
              calc (universeAlgebra ho).act (num (universeAlgebra ho) z (ms m m)) x
                  < (universeAlgebra ho).act (num (universeAlgebra ho) z (ms m m))
                      ((universeAlgebra ho).act z v) :=
                    (universeAlgebra ho).act_strictMono _ hx_lt_zv
                _ = (universeAlgebra ho).act (num (universeAlgebra ho) z (2 ^ (m + 1) - 1)) v :=
                    ih_range v hv_ge hv_lt m le_rfl
            have hpos : 0 < 2 ^ (m + 1) - 1 := by
              have : 2 ≤ 2 ^ (m + 1) :=
                le_trans (by decide : 2 ≤ 2 ^ 1) (pow_le_pow_right₀ (by decide) (by omega))
              omega
            have htrans := act_app_lt_act_of_lt_act_adj (num (universeAlgebra ho) z (2 ^ (m + 1) - 1)) z
              ((universeAlgebra ho).act (num (universeAlgebra ho) z (ms m m)) x) x hinner
            rw [← RealizeAbstractTables.succ (universeAlgebra ho) z hpos,
              Nat.sub_add_cancel Nat.one_le_two_pow] at htrans
            rwa [ms_top] at htrans ⊢
          rcases Nat.lt_or_eq_of_le (show j₁ ≤ m by omega) with hj1_lt | rfl
          · exact (hstep_lt j₁ m hj1_lt le_rfl).trans hlast
          · exact hlast

/-- Exact band-2/3 action law: for `γ 1 ≤ x < mu z` and `m ≥ 1`, let `s = secondZeroBit m`
    and `f = firstZeroBit m`.
    - If `s = 1` (`4 ∣ m`), `(num m)(x) = x ∈ [γ 1, γ 2)`.
    - If `s ≥ 2`, `(num m)(x) = (num (ms (s - 1) f))(x) ∈ [γ s, γ (s + 1))`. -/
theorem act_num_band23 (z : Self ho) {m : ℕ} (hm : 0 < m) {x : Set.Iio o}
    (hlo : gamma (universeAlgebra ho) z 1 ≤ x) (hhi : x < mu z) :
    let s := secondZeroBit m
    let f := firstZeroBit m
    (s = 1 → (universeAlgebra ho).act (num (universeAlgebra ho) z m) x = x) ∧
    (2 ≤ s → (universeAlgebra ho).act (num (universeAlgebra ho) z m) x =
      (universeAlgebra ho).act (num (universeAlgebra ho) z (ms (s - 1) f)) x) ∧
    gamma (universeAlgebra ho) z s ≤ (universeAlgebra ho).act (num (universeAlgebra ho) z m) x ∧
    (universeAlgebra ho).act (num (universeAlgebra ho) z m) x < gamma (universeAlgebra ho) z (s + 1) := by
  intro s f
  have hs_pos : 1 ≤ s := secondZeroBit_pos m
  have hfs : f < s := firstZeroBit_lt_secondZeroBit m
  by_cases hs1 : s = 1
  · have hdvd : 2 ^ 2 ∣ m := by simpa using (secondZeroBit_eq_one_iff m).mp hs1
    have hfix : (universeAlgebra ho).act (num (universeAlgebra ho) z m) x = x :=
      act_num_fix_of_dvd (universeAlgebra ho) z hm hdvd (hhi.trans (mu_lt_gamma_two z))
    refine ⟨fun _ => hfix, fun h2 => by omega, ?_, ?_⟩
    · simpa [hs1, hfix] using hlo
    · simpa [hs1, hfix] using hhi.trans (mu_lt_gamma_two z)
  · have hs2 : 2 ≤ s := by omega
    have hsk : (s - 1) + 1 = s := by omega
    have hfk : f ≤ s - 1 := by omega
    have hms_eq : ms (s - 1) f = 2 ^ s - 1 - 2 ^ f := by simp [ms, hsk]
    have hr_pos : 0 < ms (s - 1) f := ms_pos (by omega) hfk
    have hpow : 2 ^ (s + 1) = 2 * 2 ^ s := by rw [pow_succ, Nat.mul_comm]
    have h2s : 4 ≤ 2 ^ s := le_trans (by decide : 4 ≤ 2 ^ 2) (pow_le_pow_right₀ (by decide) hs2)
    have hr_lt : ms (s - 1) f < 2 ^ (s + 1) := by
      have hle : ms (s - 1) f ≤ 2 ^ s := by
        rw [hms_eq]; exact (Nat.sub_le _ _).trans (Nat.sub_le _ _)
      omega
    have hres : PositiveResidue (2 ^ (s + 1)) m = ms (s - 1) f :=
      positiveResidue_of_mod (Nat.two_pow_pos _) hm hr_pos hr_lt
        (by rw [hms_eq]; exact mod_two_pow_secondZeroBit_succ m)
    have hbounds := (mersenne_shift_spec z (s - 1) (by omega)).2.1 x hlo hhi f hfk
    have hsk2 : (s - 1) + 2 = s + 1 := by omega
    rw [hsk, hsk2] at hbounds
    have heq : (universeAlgebra ho).act (num (universeAlgebra ho) z m) x =
        (universeAlgebra ho).act (num (universeAlgebra ho) z (ms (s - 1) f)) x :=
      act_num_mod_eq (universeAlgebra ho) z hm hr_pos hr_lt.le hres (.inl hbounds.2)
    refine ⟨fun h1 => absurd h1 hs1, fun _ => heq, ?_, ?_⟩
    · rw [heq]; exact hbounds.1
    · rw [heq]; exact hbounds.2

private theorem output_ge_gamma_n_of_le_secondZeroBit (z : Self ho) {n : ℕ} (hn : 2 ≤ n)
    {x : Set.Iio o} (hlo : gamma (universeAlgebra ho) z 1 ≤ x) (hhi : x < mu z)
    (a : Letters n) (hge : n ≤ secondZeroBit (a.val + 1)) :
    gamma (universeAlgebra ho) z n ≤ output z n a x := by
  rcases eq_of_le_secondZeroBit hn (by omega : 1 ≤ a.val + 1) a.isLt hge with hm_mers | ⟨hsn, hm_ms⟩
  · change gamma (universeAlgebra ho) z n ≤ (universeAlgebra ho).act (num (universeAlgebra ho) z (a.val + 1)) x
    rw [hm_mers]
    have hg0 : gamma (universeAlgebra ho) z 0 ≤ x :=
      ((RealizeAbstractTables.strict (universeAlgebra ho) z).monotone (Nat.zero_le 1)).trans hlo
    rw [← act_num_mersenne_gamma_zero (universeAlgebra ho) z (by omega : 1 ≤ n)]
    exact ((universeAlgebra ho).act_strictMono _).monotone hg0
  · change gamma (universeAlgebra ho) z n ≤ (universeAlgebra ho).act (num (universeAlgebra ho) z (a.val + 1)) x
    have hfk : firstZeroBit (a.val + 1) ≤ n - 1 := by
      have := firstZeroBit_lt_secondZeroBit (a.val + 1); omega
    have hms_eq : a.val + 1 = ms (n - 1) (firstZeroBit (a.val + 1)) := by
      simp only [ms, show (n - 1) + 1 = n by omega]; exact hm_ms
    rw [hms_eq]
    have hb := (mersenne_shift_spec z (n - 1) (by omega)).2.1 x hlo hhi (firstZeroBit (a.val + 1)) hfk
    simpa [show (n - 1) + 1 = n by omega] using hb.1

/-- On `[γ 1, mu z) ∩ range(z)`, `sig z n x = lowerSig2 n` for every `n ≥ 2`. -/
theorem sig_eq_lowerSig2 (z : Self ho) {n : ℕ} (hn : 2 ≤ n) {x : Set.Iio o}
    (hlo : gamma (universeAlgebra ho) z 1 ≤ x) (hhi : x < mu z)
    (hrange : ∃ u : Set.Iio o, (universeAlgebra ho).act z u = x) :
    sig z n x = lowerSig2 n := by
  obtain ⟨u, rfl⟩ := hrange
  have hu_ge : gamma (universeAlgebra ho) z 0 ≤ u := by
    have hg1 : (universeAlgebra ho).act z (gamma (universeAlgebra ho) z 0) =
        gamma (universeAlgebra ho) z 1 := by
      have := act_num_two_pow_gamma (universeAlgebra ho) z 0
      simpa [RealizeAbstractTables.one] using this
    exact ((universeAlgebra ho).act_strictMono z).le_iff_le.mp (hg1.symm ▸ hlo)
  have hu_lt : u < gamma (universeAlgebra ho) z 1 := by
    by_contra! hge
    have h1 : gamma (universeAlgebra ho) z 2 ≤ (universeAlgebra ho).act z u := by
      rw [gamma_two_eq_k2, k2', ← gamma_one_eq_k1]
      exact ((universeAlgebra ho).act_strictMono z).monotone hge
    exact (hhi.trans (mu_lt_gamma_two z)).not_ge h1
  apply sig_eq_sigOfRank z n ((universeAlgebra ho).act z u) (rkLower2 n)
  · intro a
    have hact := act_num_band23 z (by omega : 0 < a.val + 1) hlo hhi
    simp only [rkLower2]
    by_cases hsn : secondZeroBit (a.val + 1) < n
    · have hlt : output z n a ((universeAlgebra ho).act z u) < gamma (universeAlgebra ho) z n :=
        hact.2.2.2.trans_le
          ((RealizeAbstractTables.strict (universeAlgebra ho) z).monotone (by omega))
      simp [hsn, hlt]
    · have hge := output_ge_gamma_n_of_le_secondZeroBit z hn hlo hhi a (by omega)
      simp [hsn, hge.not_gt]
  · intro a b ra rb ha hb
    simp only [rkLower2] at ha hb
    split_ifs at ha with hsa
    split_ifs at hb with hsb
    injection ha with ha'; subst ha'
    injection hb with hb'; subst hb'
    have hA := act_num_band23 z (by omega : 0 < a.val + 1) hlo hhi
    have hB := act_num_band23 z (by omega : 0 < b.val + 1) hlo hhi
    have hsa_pos : 1 ≤ secondZeroBit (a.val + 1) := secondZeroBit_pos _
    have hsb_pos : 1 ≤ secondZeroBit (b.val + 1) := secondZeroBit_pos _
    constructor
    · intro hlt
      by_contra! hge
      rcases eq_or_lt_of_le hge with heq | hgt
      · have hs_eq : secondZeroBit (a.val + 1) = secondZeroBit (b.val + 1) := by omega
        have hval : output z n a ((universeAlgebra ho).act z u) =
            output z n b ((universeAlgebra ho).act z u) := by
          change (universeAlgebra ho).act (num (universeAlgebra ho) z (a.val + 1))
              ((universeAlgebra ho).act z u) =
            (universeAlgebra ho).act (num (universeAlgebra ho) z (b.val + 1))
              ((universeAlgebra ho).act z u)
          by_cases hs1 : secondZeroBit (b.val + 1) = 1
          · rw [hA.1 (by omega), hB.1 hs1]
          · have hs2 : 2 ≤ secondZeroBit (b.val + 1) := by omega
            have hfa : firstZeroBit (a.val + 1) ≤ secondZeroBit (a.val + 1) - 1 := by
              have := firstZeroBit_lt_secondZeroBit (a.val + 1); omega
            have hfb : firstZeroBit (b.val + 1) ≤ secondZeroBit (b.val + 1) - 1 := by
              have := firstZeroBit_lt_secondZeroBit (b.val + 1); omega
            rw [hA.2.1 (by omega), hB.2.1 hs2,
              (mersenne_shift_spec z _ (by omega)).1 u hu_ge hu_lt _ hfa,
              (mersenne_shift_spec z _ (by omega)).1 u hu_ge hu_lt _ hfb, hs_eq]
        exact hlt.ne hval
      · have hba : output z n b ((universeAlgebra ho).act z u) <
            output z n a ((universeAlgebra ho).act z u) :=
          hB.2.2.2.trans_le
            (((RealizeAbstractTables.strict (universeAlgebra ho) z).monotone (by omega)).trans hA.2.2.1)
        exact hlt.asymm hba
    · intro hlt
      exact hA.2.2.2.trans_le
        (((RealizeAbstractTables.strict (universeAlgebra ho) z).monotone (by omega)).trans hB.2.2.1)

/-- On `[γ 1, mu z) \ range(z)`, `sig z n x = lowerSig3 n` for every `n ≥ 2`. -/
theorem sig_eq_lowerSig3 (z : Self ho) {n : ℕ} (hn : 2 ≤ n) {x : Set.Iio o}
    (hlo : gamma (universeAlgebra ho) z 1 ≤ x) (hhi : x < mu z)
    (hgap : ∀ u : Set.Iio o, (universeAlgebra ho).act z u ≠ x) :
    sig z n x = lowerSig3 n := by
  apply sig_eq_sigOfRank z n x (rkLower3 n)
  · intro a
    have hact := act_num_band23 z (by omega : 0 < a.val + 1) hlo hhi
    simp only [rkLower3]
    by_cases hsn : secondZeroBit (a.val + 1) < n
    · have hlt : output z n a x < gamma (universeAlgebra ho) z n :=
        hact.2.2.2.trans_le
          ((RealizeAbstractTables.strict (universeAlgebra ho) z).monotone (by omega))
      simp [hsn, hlt]
    · have hge := output_ge_gamma_n_of_le_secondZeroBit z hn hlo hhi a (by omega)
      simp [hsn, hge.not_gt]
  · intro a b ra rb ha hb
    simp only [rkLower3] at ha hb
    split_ifs at ha with hsa
    split_ifs at hb with hsb
    injection ha with ha'; subst ha'
    injection hb with hb'; subst hb'
    set sa := secondZeroBit (a.val + 1)
    set sb := secondZeroBit (b.val + 1)
    set fa := firstZeroBit (a.val + 1)
    set fb := firstZeroBit (b.val + 1)
    have hA := act_num_band23 z (by omega : 0 < a.val + 1) hlo hhi
    have hB := act_num_band23 z (by omega : 0 < b.val + 1) hlo hhi
    have hsa_pos : 1 ≤ sa := secondZeroBit_pos _
    have hsb_pos : 1 ≤ sb := secondZeroBit_pos _
    have hfa_lt : fa < sa := firstZeroBit_lt_secondZeroBit _
    have hfb_lt : fb < sb := firstZeroBit_lt_secondZeroBit _
    have hlex : (sa - 1) * (n + 1) + fa < (sb - 1) * (n + 1) + fb ↔
        sa < sb ∨ (sa = sb ∧ fa < fb) := by
      constructor
      · intro h
        by_cases hlt : sa < sb
        · exact .inl hlt
        · by_cases heq : sa = sb
          · right; exact ⟨heq, by rw [heq] at h; omega⟩
          · exfalso
            have hmul : (sb - 1 + 1) * (n + 1) ≤ (sa - 1) * (n + 1) :=
              Nat.mul_le_mul_right (n + 1) (by omega)
            rw [Nat.add_mul, one_mul] at hmul
            omega
      · rintro (hlt | ⟨heq, hflt⟩)
        · have hmul : (sa - 1 + 1) * (n + 1) ≤ (sb - 1) * (n + 1) :=
            Nat.mul_le_mul_right (n + 1) (by omega)
          rw [Nat.add_mul, one_mul] at hmul
          omega
        · rw [heq]; omega
    rw [hlex]
    rcases lt_trichotomy sa sb with hs_lt | hs_eq | hs_gt
    · have hval : output z n a x < output z n b x :=
        hA.2.2.2.trans_le
          (((RealizeAbstractTables.strict (universeAlgebra ho) z).monotone (by omega)).trans hB.2.2.1)
      simp [hval, hs_lt]
    · by_cases hs1 : sa = 1
      · have hfa0 : fa = 0 := by omega
        have hfb0 : fb = 0 := by omega
        have hval : output z n a x = output z n b x := by
          change (universeAlgebra ho).act (num (universeAlgebra ho) z (a.val + 1)) x =
            (universeAlgebra ho).act (num (universeAlgebra ho) z (b.val + 1)) x
          rw [hA.1 hs1, hB.1 (by omega)]
        simp [hval, hs_eq, hfa0, hfb0]
      · have hs2 : 2 ≤ sa := by omega
        have hspec := (mersenne_shift_spec z (sa - 1) (by omega)).2.2 x hlo hhi hgap
        have hAeq : output z n a x =
            (universeAlgebra ho).act (num (universeAlgebra ho) z (ms (sa - 1) fa)) x :=
          hA.2.1 hs2
        have hBeq : output z n b x =
            (universeAlgebra ho).act (num (universeAlgebra ho) z (ms (sa - 1) fb)) x := by
          have h1 := hB.2.1 (by omega)
          change output z n b x = (universeAlgebra ho).act (num (universeAlgebra ho) z (ms (sb - 1) fb)) x at h1
          rwa [← hs_eq] at h1
        simp only [hs_eq, lt_irrefl, false_or, true_and]
        rw [hAeq, hBeq]
        constructor
        · intro hlt
          by_contra! hge
          rcases eq_or_lt_of_le hge with hfeq | hfgt
          · rw [hfeq] at hlt; exact hlt.false
          · exact hlt.asymm (hspec fb fa hfgt (by omega))
        · intro hflt
          exact hspec fa fb hflt (by omega)
    · have hval : output z n b x < output z n a x :=
        hB.2.2.2.trans_le
          (((RealizeAbstractTables.strict (universeAlgebra ho) z).monotone (by omega)).trans hA.2.2.1)
      simp [hval.not_gt, hs_gt.not_gt, hs_gt.ne']

end LowerBandActions

/-! ## Section 5. All-`n` Initial-Band and Lower-Band Atlas Invariance -/

section LowerBandAtlasTheorems

/-- The stage-`n` initial-band atlas of `z`: signatures realized on `[0, γ 1)`. -/
noncomputable def InitialBandAtlas {o : Ordinal.{u}} {ho : IsSuccPrelimit o}
    (z : Self ho) (n : ℕ) : Set (Signature n) :=
  {s | ∃ x : Set.Iio o, x < gamma (universeAlgebra ho) z 1 ∧ sig z n x = s}

/-- The stage-`n` lower-band atlas of `z`: signatures realized on `[0, mu z)`. -/
noncomputable def LowerBandAtlas {o : Ordinal.{u}} {ho : IsSuccPrelimit o}
    (z : Self ho) (n : ℕ) : Set (Signature n) :=
  {s | ∃ x : Set.Iio o, x < mu z ∧ sig z n x = s}

/-- **All-`n` Initial-Band Classification**: for every `n ≥ 1`, every limit ordinal `o`,
    and every strong mover `z : Self ho`,
    `InitialBandAtlas z n = (canonicalInitialAtlas n : Set (Signature n))`. -/
theorem initialBandAtlas_eq_canonical {o : Ordinal.{u}} {ho : IsSuccPrelimit o}
    (z : Self ho) {n : ℕ} (hn : 1 ≤ n) :
    InitialBandAtlas z n = (canonicalInitialAtlas n : Set (Signature n)) := by
  ext s
  simp only [InitialBandAtlas, Set.mem_setOf_eq, canonicalInitialAtlas,
    Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨x, hx, rfl⟩
    by_cases h0 : x < gamma (universeAlgebra ho) z 0
    · exact .inl (sig_eq_lowerSig0 z n h0)
    · exact .inr (sig_eq_lowerSig1 z hn (not_lt.mp h0) hx)
  · rintro (rfl | rfl)
    · obtain ⟨x, hx⟩ := exists_lt_gamma_zero z
      exact ⟨x, hx.trans (RealizeAbstractTables.strict (universeAlgebra ho) z (by omega)),
        sig_eq_lowerSig0 z n hx⟩
    · exact ⟨gamma (universeAlgebra ho) z 0,
        RealizeAbstractTables.strict (universeAlgebra ho) z (by omega),
        sig_eq_lowerSig1 z hn le_rfl (RealizeAbstractTables.strict (universeAlgebra ho) z (by omega))⟩

/-- **Unconditional All-`n` Initial-Band Atlas Invariance**:
    for all `n ≥ 1`, all limit ordinals `o, o'`, and all strong movers `z : Self ho`, `z' : Self ho'`,
    `InitialBandAtlas z n = InitialBandAtlas z' n`. -/
theorem initialBandAtlas_eq {o : Ordinal.{u}} {ho : IsSuccPrelimit o}
    {o' : Ordinal.{v}} {ho' : IsSuccPrelimit o'}
    (z : Self ho) (z' : Self ho') {n : ℕ} (hn : 1 ≤ n) :
    InitialBandAtlas z n = InitialBandAtlas z' n := by
  rw [initialBandAtlas_eq_canonical z hn, initialBandAtlas_eq_canonical z' hn]

/-- Every separating point `x` (`sig z n x ∉ Atlas z' n`) at any stage `n ≥ 1` satisfies
    `γ 1 ≤ x`. -/
theorem separating_ge_gamma_one {o : Ordinal.{u}} {ho : IsSuccPrelimit o}
    {o' : Ordinal.{v}} {ho' : IsSuccPrelimit o'}
    (z : Self ho) (z' : Self ho') {n : ℕ} (hn : 1 ≤ n) {x : Set.Iio o}
    (hsep : sig z n x ∉ Atlas z' n) :
    gamma (universeAlgebra ho) z 1 ≤ x := by
  by_contra! hlt
  have hmem : sig z n x ∈ InitialBandAtlas z n := ⟨x, hlt, rfl⟩
  rw [initialBandAtlas_eq z z' hn] at hmem
  obtain ⟨y, _, hy⟩ := hmem
  exact hsep ⟨y, hy⟩

/-- **All-`n` Lower-Band Classification**: for every `n ≥ 2`, every limit ordinal `o`,
    and every strong mover `z : Self ho`,
    `LowerBandAtlas z n = (canonicalLowerAtlas n : Set (Signature n))`
    (exact cardinality `4` for `n ≥ 3`, `3` for `n = 2`). -/
theorem lowerBandAtlas_eq_canonical {o : Ordinal.{u}} {ho : IsSuccPrelimit o}
    (z : Self ho) {n : ℕ} (hn : 2 ≤ n) :
    LowerBandAtlas z n = (canonicalLowerAtlas n : Set (Signature n)) := by
  ext s
  simp only [LowerBandAtlas, Set.mem_setOf_eq, canonicalLowerAtlas,
    Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨x, hx, rfl⟩
    by_cases h0 : x < gamma (universeAlgebra ho) z 0
    · exact .inl (sig_eq_lowerSig0 z n h0)
    · by_cases h1 : x < gamma (universeAlgebra ho) z 1
      · exact .inr (.inl (sig_eq_lowerSig1 z (by omega) (not_lt.mp h0) h1))
      · by_cases hr : ∃ u : Set.Iio o, (universeAlgebra ho).act z u = x
        · exact .inr (.inr (.inl (sig_eq_lowerSig2 z hn (not_lt.mp h1) hx hr)))
        · push Not at hr
          exact .inr (.inr (.inr (sig_eq_lowerSig3 z hn (not_lt.mp h1) hx hr)))
  · rintro (rfl | rfl | rfl | rfl)
    · obtain ⟨x, hx⟩ := exists_lt_gamma_zero z
      exact ⟨x, hx.trans ((RealizeAbstractTables.strict (universeAlgebra ho) z (by omega)).trans
        (gamma_one_lt_mu z)), sig_eq_lowerSig0 z n hx⟩
    · exact ⟨gamma (universeAlgebra ho) z 0,
        (RealizeAbstractTables.strict (universeAlgebra ho) z (by omega)).trans (gamma_one_lt_mu z),
        sig_eq_lowerSig1 z (by omega) le_rfl
          (RealizeAbstractTables.strict (universeAlgebra ho) z (by omega))⟩
    · have hg1 : (universeAlgebra ho).act z (gamma (universeAlgebra ho) z 0) =
          gamma (universeAlgebra ho) z 1 := by
        have := act_num_two_pow_gamma (universeAlgebra ho) z 0
        simpa [RealizeAbstractTables.one] using this
      exact ⟨gamma (universeAlgebra ho) z 1, gamma_one_lt_mu z,
        sig_eq_lowerSig2 z hn le_rfl (gamma_one_lt_mu z) ⟨gamma (universeAlgebra ho) z 0, hg1⟩⟩
    · obtain ⟨x, hk1_lt, hx_lt, hgap⟩ := exists_gap_below_mu z
      have hlo : gamma (universeAlgebra ho) z 1 ≤ x := by
        rw [gamma_one_eq_k1]; exact hk1_lt.le
      exact ⟨x, hx_lt, sig_eq_lowerSig3 z hn hlo hx_lt hgap⟩

/-- **Unconditional All-`n` Lower-Band Atlas Invariance**:
    for all `n ≥ 2`, all limit ordinals `o, o'`, and all strong movers `z : Self ho`, `z' : Self ho'`,
    `LowerBandAtlas z n = LowerBandAtlas z' n`. -/
theorem lowerBandAtlas_eq {o : Ordinal.{u}} {ho : IsSuccPrelimit o}
    {o' : Ordinal.{v}} {ho' : IsSuccPrelimit o'}
    (z : Self ho) (z' : Self ho') {n : ℕ} (hn : 2 ≤ n) :
    LowerBandAtlas z n = LowerBandAtlas z' n := by
  rw [lowerBandAtlas_eq_canonical z hn, lowerBandAtlas_eq_canonical z' hn]

/-- **Separating Lower Bound (`mu z ≤ x`)**:
    for every `n ≥ 2`, every pair of limit ordinals `o, o'`, and every pair of strong movers
    `z : Self ho`, `z' : Self ho'`, any point `x` separating `Atlas z n` from `Atlas z' n`
    (`sig z n x ∉ Atlas z' n`) must lie at or above `mu z`. -/
theorem separating_ge_mu {o : Ordinal.{u}} {ho : IsSuccPrelimit o}
    {o' : Ordinal.{v}} {ho' : IsSuccPrelimit o'}
    (z : Self ho) (z' : Self ho') {n : ℕ} (hn : 2 ≤ n) {x : Set.Iio o}
    (hsep : sig z n x ∉ Atlas z' n) :
    mu z ≤ x := by
  by_contra! hlt
  have hmem : sig z n x ∈ LowerBandAtlas z n := ⟨x, hlt, rfl⟩
  rw [lowerBandAtlas_eq z z' hn] at hmem
  obtain ⟨y, _, hy⟩ := hmem
  exact hsep ⟨y, hy⟩

end LowerBandAtlasTheorems

#print axioms initialBandAtlas_eq_canonical
#print axioms initialBandAtlas_eq
#print axioms separating_ge_gamma_one
#print axioms lowerBandAtlas_eq_canonical
#print axioms lowerBandAtlas_eq
#print axioms separating_ge_mu
#print axioms canonicalInitialAtlas_card
#print axioms canonicalLowerAtlas_card_two
#print axioms canonicalLowerAtlas_card

end LogicUnity.CrossRepo.GeminiRecoverLowerBand
