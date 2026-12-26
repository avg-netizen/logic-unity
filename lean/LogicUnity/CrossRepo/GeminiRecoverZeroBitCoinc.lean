import LogicUnity.CrossRepo.GeminiRecoverLowerBand
import LogicUnity.CrossRepo.GeminiRecoverSubThresholdDominance
import LogicUnity.CrossRepo.GeminiRecoverAppPrefixCancel

/-!
# RECOVER: Exact Zero-Bit Action Laws on `γ 0, γ 1` and Unconditional All-`n` `Fin 2` Invariance for `{leftPow w m, compPow w r}` Coincidence Families

Advances Row 12 (`RECOVER`, `OPEN-TARGETS.md` §7) and Row 24 (two-point `RECOVER`) of
`BLOCKED-OPUS56.md` with **general, stage-independent (`∀ n`) laws** requiring no `Leveled`,
no `PairSep`, and no finite-table stage bound:

1. **Exact Zero-Bit Action Laws in Arbitrary Embedding Algebras** (`EmbeddingAlgebra α`):
   - `firstZeroBit_eq_iff`: `firstZeroBit m = j ↔ m % 2 ^ (j + 1) = 2 ^ j - 1`.
   - `secondZeroBit_eq_iff`: `secondZeroBit m = j ↔ ∃ a < j, m % 2 ^ (j + 1) = 2 ^ j - 1 - 2 ^ a`.
   - `act_num_gamma_zero`: `E.act (num E j m) (gamma E j 0) = gamma E j (firstZeroBit m)`
     for every `m > 0`.
   - `act_num_gamma_one`: `E.act (num E j m) (gamma E j 1) = gamma E j (secondZeroBit m)`
     for every `m > 0`.
2. **Exact `κ₀` and `κ₁` Coincidence Characterizations for `{leftPow w m, compPow w r}`**:
   - `act_leftPow_eq_compPow_kappa_zero_iff`: agreement at `κ₀(eval w)` holds iff
     `firstZeroBit (m + 1) = index (levelled z) (rightIter .gen (r + 1))`.
   - `act_leftPow_eq_compPow_kappa_one_iff`: agreement at `κ₁(eval w)` holds iff
     `secondZeroBit (m + 1) = index (levelled z) (rightIter .gen (r + 2))`.
   - Exact `index` evaluations (`0, 1, 2, 4` for `rightIter .gen 0, 1, 2, 3`).
3. **Unconditional All-`n` `Fin 2` Invariance (and Outer `appPrefixList` Lifts)**:
   - `two_invariant_leftPow_vs_compPow_of_firstZeroBit` and
     `two_invariant_leftPow_vs_compPow_of_secondZeroBit` for all `r ≥ 1`, all `w : Code`,
     and all movers `z, z'`.
   - Explicit zero-`index` infinite arithmetic progressions above the `m ≤ r` dominance
     threshold:
     - `r = 1`, `(m + 1) % 8 = 3` (`m ≡ 2 (mod 8)`, coinciding at `κ₀`);
     - `r = 1`, `(m + 1) % 32 ∈ {7, 11, 13, 14}` (`m % 32 ∈ {6, 10, 12, 13}`, coinciding at `κ₁`);
     - `r = 2`, `(m + 1) % 32 = 15` (`m ≡ 14 (mod 32)`, coinciding at `κ₀`).
   - General unequal-shift `{leftPow w m, substCode w c}` invariance theorems (`codeShift c ≠ 1`)
     and outer `appPrefixList l` lifts.
-/

namespace LogicUnity.CrossRepo.GeminiRecoverZeroBitCoinc

open LogicUnity.TrackA ZFSet Ordinal Order Function Proofs.III25
open LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages
open LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy
open Horizon LaverFBridge AppRibbonCopy RealizeQiSource RealizeAbstractTables AppDyadicCritical
open RealizeLaverLists RoadRecover
open DotRecoverFullOrbitAtlas GeminiRecoverAtlasBridge
open GeminiRecoverTwoPoints GeminiRecoverMultiPoints GeminiRecoverCompCoinc
open GeminiRecoverLowerBand GeminiRecoverSubThresholdDominance GeminiRecoverAppPrefixCancel
open scoped Classical

universe u v

/-! ## Section 1. Zero-Bit Residue Characterizations and Exact `γ 0, γ 1` Action Laws -/

section ZeroBitResidues

private theorem mod_two_pow_sub_one_eq {a b : ℕ} (hab : a ≤ b) :
    (2 ^ b - 1) % 2 ^ a = 2 ^ a - 1 := by
  have h1 : 1 ≤ 2 ^ a := Nat.one_le_two_pow
  have h2 : 1 ≤ 2 ^ b := Nat.one_le_two_pow
  have hdvd : 2 ^ a ∣ 2 ^ b := Nat.pow_dvd_pow 2 hab
  obtain ⟨q, hq⟩ := hdvd
  have hqpos : 1 ≤ q := by
    by_contra h
    have hq0 : q = 0 := by omega
    rw [hq0, mul_zero] at hq
    omega
  have hsplit : 2 ^ b - 1 = 2 ^ a * (q - 1) + (2 ^ a - 1) := by
    rw [hq, Nat.mul_sub_left_distrib, mul_one]
    have : 2 ^ a ≤ 2 ^ a * q := Nat.le_mul_of_pos_right _ (by omega)
    omega
  rw [hsplit, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega : 2 ^ a - 1 < 2 ^ a)]

private theorem mod_mod_of_le {m a b : ℕ} (hab : a ≤ b) :
    (m % 2 ^ b) % 2 ^ a = m % 2 ^ a :=
  Nat.mod_mod_of_dvd m (Nat.pow_dvd_pow 2 hab)

/-- Exact modular characterization of `firstZeroBit m = j`. -/
theorem firstZeroBit_eq_iff (m j : ℕ) :
    firstZeroBit m = j ↔ m % 2 ^ (j + 1) = 2 ^ j - 1 := by
  constructor
  · rintro rfl
    exact mod_two_pow_firstZeroBit_succ m
  · intro hmod
    set f := firstZeroBit m
    have hf := mod_two_pow_firstZeroBit_succ m
    by_contra hne
    rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
    · have h1 : m % 2 ^ (f + 1) = (2 ^ j - 1) % 2 ^ (f + 1) := by
        rw [← hmod, mod_mod_of_le (by omega : f + 1 ≤ j + 1)]
      rw [hf, mod_two_pow_sub_one_eq (by omega : f + 1 ≤ j)] at h1
      have hpow : 2 ^ (f + 1) = 2 * 2 ^ f := by rw [pow_succ, Nat.mul_comm]
      have hpos : 1 ≤ 2 ^ f := Nat.one_le_two_pow
      change 2 ^ f - 1 = 2 ^ (f + 1) - 1 at h1
      rw [hpow] at h1
      omega
    · have h1 : m % 2 ^ (j + 1) = (2 ^ f - 1) % 2 ^ (j + 1) := by
        rw [← hf, mod_mod_of_le (by omega : j + 1 ≤ f + 1)]
      rw [hmod, mod_two_pow_sub_one_eq (by omega : j + 1 ≤ f)] at h1
      have hpow : 2 ^ (j + 1) = 2 * 2 ^ j := by rw [pow_succ, Nat.mul_comm]
      have hpos : 1 ≤ 2 ^ j := Nat.one_le_two_pow
      rw [hpow] at h1
      omega

private theorem mod_two_pow_sub_one_sub_pow_of_le {a b c : ℕ} (hab : a < b) (hbc : b ≤ c) :
    (2 ^ c - 1 - 2 ^ a) % 2 ^ b = 2 ^ b - 1 - 2 ^ a := by
  have ha1 : 1 ≤ 2 ^ a := Nat.one_le_two_pow
  have hab_pow : 2 ^ (a + 1) ≤ 2 ^ b := Nat.pow_le_pow_right (by omega) (by omega)
  have h2a : 2 ^ (a + 1) = 2 * 2 ^ a := by rw [pow_succ, Nat.mul_comm]
  have hpow_le : 2 ^ a < 2 ^ b := by omega
  have hbc_pow : 2 ^ b ≤ 2 ^ c := Nat.pow_le_pow_right (by omega) hbc
  obtain ⟨q, hq⟩ := Nat.pow_dvd_pow 2 hbc
  have hqpos : 1 ≤ q := by
    by_contra h
    have hq0 : q = 0 := by omega
    rw [hq0, mul_zero] at hq
    omega
  have hsplit : 2 ^ c - 1 - 2 ^ a = 2 ^ b * (q - 1) + (2 ^ b - 1 - 2 ^ a) := by
    rw [hq, Nat.mul_sub_left_distrib, mul_one]
    have : 2 ^ b ≤ 2 ^ b * q := Nat.le_mul_of_pos_right _ (by omega)
    omega
  rw [hsplit, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega : 2 ^ b - 1 - 2 ^ a < 2 ^ b)]

/-- Exact modular characterization of `secondZeroBit m = j`. -/
theorem secondZeroBit_eq_iff (m j : ℕ) :
    secondZeroBit m = j ↔ ∃ a < j, m % 2 ^ (j + 1) = 2 ^ j - 1 - 2 ^ a := by
  constructor
  · rintro rfl
    exact ⟨firstZeroBit m, firstZeroBit_lt_secondZeroBit m, mod_two_pow_secondZeroBit_succ m⟩
  · rintro ⟨a, haj, hmod⟩
    have hf_mod : m % 2 ^ (a + 1) = 2 ^ a - 1 := by
      have h1 : m % 2 ^ (a + 1) = (2 ^ j - 1 - 2 ^ a) % 2 ^ (a + 1) := by
        rw [← hmod, mod_mod_of_le (by omega : a + 1 ≤ j + 1)]
      rw [h1]
      have hdvd : 2 ^ (a + 1) ∣ 2 ^ j := Nat.pow_dvd_pow 2 (by omega)
      obtain ⟨q, hq⟩ := hdvd
      have hqpos : 1 ≤ q := by
        by_contra h
        have hq0 : q = 0 := by omega
        rw [hq0, mul_zero] at hq
        have : 1 ≤ 2 ^ j := Nat.one_le_two_pow
        omega
      have h2a : 2 ^ (a + 1) = 2 * 2 ^ a := by rw [pow_succ, Nat.mul_comm]
      have ha1 : 1 ≤ 2 ^ a := Nat.one_le_two_pow
      have hsplit : 2 ^ j - 1 - 2 ^ a = 2 ^ (a + 1) * (q - 1) + (2 ^ a - 1) := by
        rw [hq, Nat.mul_sub_left_distrib, mul_one]
        have : 2 ^ (a + 1) ≤ 2 ^ (a + 1) * q := Nat.le_mul_of_pos_right _ (by omega)
        omega
      rw [hsplit, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega : 2 ^ a - 1 < 2 ^ (a + 1))]
    have hf_eq : firstZeroBit m = a := (firstZeroBit_eq_iff m a).mpr hf_mod
    set s := secondZeroBit m
    have hs := mod_two_pow_secondZeroBit_succ m
    rw [hf_eq] at hs
    have has : a < s := hf_eq ▸ firstZeroBit_lt_secondZeroBit m
    by_contra hne
    rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
    · have h1 : m % 2 ^ (s + 1) = (2 ^ j - 1 - 2 ^ a) % 2 ^ (s + 1) := by
        rw [← hmod, mod_mod_of_le (by omega : s + 1 ≤ j + 1)]
      rw [hs, mod_two_pow_sub_one_sub_pow_of_le (by omega : a < s + 1) (by omega : s + 1 ≤ j)] at h1
      have h2s : 2 ^ (s + 1) = 2 * 2 ^ s := by rw [pow_succ, Nat.mul_comm]
      have ha_lt : 2 ^ a < 2 ^ s := Nat.pow_lt_pow_right (by omega) has
      change 2 ^ s - 1 - 2 ^ a = 2 ^ (s + 1) - 1 - 2 ^ a at h1
      rw [h2s] at h1
      omega
    · have h1 : m % 2 ^ (j + 1) = (2 ^ s - 1 - 2 ^ a) % 2 ^ (j + 1) := by
        rw [← hs, mod_mod_of_le (by omega : j + 1 ≤ s + 1)]
      rw [hmod, mod_two_pow_sub_one_sub_pow_of_le (by omega : a < j + 1) (by omega : j + 1 ≤ s)] at h1
      have h2j : 2 ^ (j + 1) = 2 * 2 ^ j := by rw [pow_succ, Nat.mul_comm]
      have ha_lt : 2 ^ a < 2 ^ j := Nat.pow_lt_pow_right (by omega) haj
      rw [h2j] at h1
      omega

end ZeroBitResidues

section AlgebraZeroBitLaws

variable {α : Type*} [LinearOrder α] [WellFoundedLT α] (E : EmbeddingAlgebra α) (j : E.A)

private theorem positiveResidue_of_mod_eq {d m r : ℕ} (hm : 0 < m)
    (hr : 0 < r) (hr_lt : r < d) (hmod : m % d = r) :
    PositiveResidue d m = r := by
  have hdiv := Nat.div_add_mod m d
  have hm1 : m - 1 = d * (m / d) + (r - 1) := by omega
  simp only [PositiveResidue]
  rw [hm1, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega : r - 1 < d)]
  omega

/-- Exact `γ 1` action of the Mersenne-minus-power-of-two numerals `2^(k+1) - 1 - 2^a`
    for all `k ≥ 1` and `a ≤ k`, in any embedding algebra `E`. -/
theorem act_num_ms_gamma_one {k : ℕ} (hk : 1 ≤ k) :
    ∀ {a : ℕ}, a ≤ k →
      E.act (num E j (2 ^ (k + 1) - 1 - 2 ^ a)) (gamma E j 1) = gamma E j (k + 1) := by
  induction k with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero =>
      intro a ha
      have ha01 : a = 0 ∨ a = 1 := by omega
      rcases ha01 with rfl | rfl
      · simpa using act_num_two_pow_gamma E j 1
      · simpa using act_num_mersenne_gamma_one E j (by omega : 1 ≤ 1)
    | succ k =>
      intro a ha
      set t := k + 1
      have ht1 : 1 ≤ t := by omega
      rcases Nat.lt_or_eq_of_le ha with hlt | rfl
      · have hat : a ≤ t := by omega
        set r := 2 ^ (t + 1) - 1 - 2 ^ a
        have h2a_le : 2 ^ a ≤ 2 ^ t := Nat.pow_le_pow_right (by omega) hat
        have h2t_ge : 2 ≤ 2 ^ t :=
          le_trans (by decide : 2 ≤ 2 ^ 1) (Nat.pow_le_pow_right (by omega) ht1)
        have h2t1 : 2 ^ (t + 1) = 2 * 2 ^ t := by rw [pow_succ, Nat.mul_comm]
        have h2t2 : 2 ^ (t + 2) = 2 * 2 ^ (t + 1) := by rw [pow_succ, Nat.mul_comm]
        have hr_pos : 0 < r := by dsimp only [r]; rw [h2t1]; omega
        have hr_le : r ≤ 2 ^ (t + 1) := (Nat.sub_le _ _).trans (Nat.sub_le _ _)
        have hsplit : 2 ^ (t + 2) - 1 - 2 ^ a = 2 ^ (t + 1) + r := by
          dsimp only [r]; rw [h2t2, h2t1]; omega
        have hih : E.act (num E j r) (gamma E j 1) = gamma E j (t + 1) := ih ht1 hat
        have houter : E.act (num E j (2 ^ (t + 1))) (E.act (num E j r) (gamma E j 1)) =
            gamma E j (t + 2) := by
          rw [hih, act_num_two_pow_gamma E j (t + 1)]
        have hlt_g : gamma E j 1 < gamma E j (t + 1) :=
          RealizeAbstractTables.strict E j (by omega : 1 < t + 1)
        have hlt_out : E.act (num E j (2 ^ (t + 1))) (E.act (num E j r) (gamma E j 1)) <
            gamma E j ((t + 1) + 2) := by
          rw [houter]
          exact RealizeAbstractTables.strict E j (by omega)
        rw [hsplit, act_num_two_pow_add_eq E j hr_pos hr_le hlt_g (.inl hlt_out), houter]
      · have htop : 2 ^ (t + 2) - 1 - 2 ^ (t + 1) = 2 ^ (t + 1) - 1 := by
          have h2t2 : 2 ^ (t + 2) = 2 * 2 ^ (t + 1) := by rw [pow_succ, Nat.mul_comm]
          have h1 : 1 ≤ 2 ^ (t + 1) := Nat.one_le_two_pow
          omega
        rw [htop]
        exact act_num_mersenne_gamma_one E j (by omega : 1 ≤ t + 1)

/-- **Exact `γ 0` Zero-Bit Law (Arbitrary Embedding Algebra)**:
    for every `m > 0`, `(num E j m)(γ 0) = γ (firstZeroBit m)`. -/
theorem act_num_gamma_zero {m : ℕ} (hm : 0 < m) :
    E.act (num E j m) (gamma E j 0) = gamma E j (firstZeroBit m) := by
  set f := firstZeroBit m
  by_cases hf0 : f = 0
  · have hdvd : 2 ^ 1 ∣ m := by simpa using (firstZeroBit_eq_zero_iff m).mp hf0
    rw [hf0]
    exact act_num_fix_of_dvd E j hm hdvd (RealizeAbstractTables.strict E j (by omega : 0 < 1))
  · have hf1 : 1 ≤ f := by omega
    set r := 2 ^ f - 1
    have h2f : 2 ≤ 2 ^ f :=
      le_trans (by decide : 2 ≤ 2 ^ 1) (Nat.pow_le_pow_right (by omega) hf1)
    have h2f1 : 2 ^ (f + 1) = 2 * 2 ^ f := by rw [pow_succ, Nat.mul_comm]
    have hr_pos : 0 < r := by omega
    have hr_lt : r < 2 ^ (f + 1) := by omega
    have hres : PositiveResidue (2 ^ (f + 1)) m = r :=
      positiveResidue_of_mod_eq hm hr_pos hr_lt (mod_two_pow_firstZeroBit_succ m)
    have hval : E.act (num E j r) (gamma E j 0) = gamma E j f :=
      act_num_mersenne_gamma_zero E j hf1
    have hlt : E.act (num E j r) (gamma E j 0) < gamma E j (f + 1) := by
      rw [hval]
      exact RealizeAbstractTables.strict E j (Nat.lt_succ_self f)
    rw [act_num_mod_eq E j hm hr_pos hr_lt.le hres (.inl hlt), hval]

/-- **Exact `γ 1` Zero-Bit Law (Arbitrary Embedding Algebra)**:
    for every `m > 0`, `(num E j m)(γ 1) = γ (secondZeroBit m)`. -/
theorem act_num_gamma_one {m : ℕ} (hm : 0 < m) :
    E.act (num E j m) (gamma E j 1) = gamma E j (secondZeroBit m) := by
  set s := secondZeroBit m
  set f := firstZeroBit m
  have hs_pos : 1 ≤ s := secondZeroBit_pos m
  have hfs : f < s := firstZeroBit_lt_secondZeroBit m
  by_cases hs1 : s = 1
  · have hdvd : 2 ^ 2 ∣ m := by simpa using (secondZeroBit_eq_one_iff m).mp hs1
    rw [hs1]
    exact act_num_fix_of_dvd E j hm hdvd (RealizeAbstractTables.strict E j (by omega : 1 < 2))
  · have hs2 : 2 ≤ s := by omega
    have hsk : (s - 1) + 1 = s := by omega
    set r := 2 ^ s - 1 - 2 ^ f
    have h2f_le : 2 ^ f ≤ 2 ^ (s - 1) := Nat.pow_le_pow_right (by omega) (by omega)
    have h2s1_ge : 2 ≤ 2 ^ (s - 1) :=
      le_trans (by decide : 2 ≤ 2 ^ 1) (Nat.pow_le_pow_right (by omega) (by omega))
    have h2s : 2 ^ s = 2 * 2 ^ (s - 1) := by
      conv_lhs => rw [← hsk]
      rw [pow_succ, Nat.mul_comm]
    have h2s_succ : 2 ^ (s + 1) = 2 * 2 ^ s := by rw [pow_succ, Nat.mul_comm]
    have hr_pos : 0 < r := by dsimp only [r]; rw [h2s]; omega
    have hr_lt : r < 2 ^ (s + 1) := by
      have hle : r ≤ 2 ^ s := (Nat.sub_le _ _).trans (Nat.sub_le _ _)
      omega
    have hres : PositiveResidue (2 ^ (s + 1)) m = r :=
      positiveResidue_of_mod_eq hm hr_pos hr_lt (mod_two_pow_secondZeroBit_succ m)
    have hval : E.act (num E j r) (gamma E j 1) = gamma E j s := by
      have h := act_num_ms_gamma_one E j (k := s - 1) (by omega) (a := f) (by omega)
      simpa [hsk, r] using h
    have hlt : E.act (num E j r) (gamma E j 1) < gamma E j (s + 1) := by
      rw [hval]
      exact RealizeAbstractTables.strict E j (Nat.lt_succ_self s)
    rw [act_num_mod_eq E j hm hr_pos hr_lt.le hres (.inl hlt), hval]

/-- Evaluation of `leftPow .gen m` is the `(m + 1)`-st dyadic numeral `num E j (m + 1)`. -/
theorem eval_leftPow_gen_eq_num (C : ComposeLaws E) :
    ∀ m : ℕ, RealizeQiSource.eval C j (leftPow .gen m) = num E j (m + 1)
  | 0 => by simp [leftPow, RealizeQiSource.eval, RealizeAbstractTables.one]
  | m + 1 => by
    simp only [leftPow, RealizeQiSource.eval, eval_leftPow_gen_eq_num C m]
    exact (RealizeAbstractTables.succ E j (Nat.succ_pos m)).symm

/-- Exact action of `leftPow w m` on `κ₀(eval w) = γ (eval w) 0`. -/
theorem act_eval_leftPow_gamma_zero (C : ComposeLaws E) (w : Code) (m : ℕ) :
    E.act (RealizeQiSource.eval C j (leftPow w m))
      (gamma E (RealizeQiSource.eval C j w) 0) =
    gamma E (RealizeQiSource.eval C j w) (firstZeroBit (m + 1)) := by
  rw [← substCode_leftPow w m, eval_substCode C j w (leftPow .gen m),
      eval_leftPow_gen_eq_num E (RealizeQiSource.eval C j w) C m]
  exact act_num_gamma_zero E (RealizeQiSource.eval C j w) (Nat.succ_pos m)

/-- Exact action of `leftPow w m` on `κ₁(eval w) = γ (eval w) 1`. -/
theorem act_eval_leftPow_gamma_one (C : ComposeLaws E) (w : Code) (m : ℕ) :
    E.act (RealizeQiSource.eval C j (leftPow w m))
      (gamma E (RealizeQiSource.eval C j w) 1) =
    gamma E (RealizeQiSource.eval C j w) (secondZeroBit (m + 1)) := by
  rw [← substCode_leftPow w m, eval_substCode C j w (leftPow .gen m),
      eval_leftPow_gen_eq_num E (RealizeQiSource.eval C j w) C m]
  exact act_num_gamma_one E (RealizeQiSource.eval C j w) (Nat.succ_pos m)

end AlgebraZeroBitLaws

/-! ## Section 2. Exact `index` Values and `κ₀, κ₁` Coincidence Characterizations -/

section IndexAndCoinc

private def a5Row : ℕ → List ℕ
  | 1 => [2, 12, 14, 16, 18, 28, 30, 32]
  | 2 => [3, 12, 15, 16, 19, 28, 31, 32]
  | 3 => [4, 8, 12, 16, 20, 24, 28, 32]
  | 4 => [5, 6, 7, 8, 13, 14, 15, 16, 21, 22, 23, 24, 29, 30, 31, 32]
  | 5 => [6, 24, 30, 32]
  | 6 => [7, 24, 31, 32]
  | 7 => [8, 16, 24, 32]
  | 8 => [9, 10, 11, 12, 13, 14, 15, 16, 25, 26, 27, 28, 29, 30, 31, 32]
  | 9 => [10, 28, 30, 32]
  | 10 => [11, 28, 31, 32]
  | 11 => [12, 16, 28, 32]
  | 12 => [13, 14, 15, 16, 29, 30, 31, 32]
  | 13 => [14, 16, 30, 32]
  | 14 => [15, 16, 31, 32]
  | 15 => [16, 32]
  | 16 => [17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32]
  | 17 => [18, 28, 30, 32]
  | 18 => [19, 28, 31, 32]
  | 19 => [20, 24, 28, 32]
  | 20 => [21, 22, 23, 24, 29, 30, 31, 32]
  | 21 => [22, 24, 30, 32]
  | 22 => [23, 24, 31, 32]
  | 23 => [24, 32]
  | 24 => [25, 26, 27, 28, 29, 30, 31, 32]
  | 25 => [26, 28, 30, 32]
  | 26 => [27, 28, 31, 32]
  | 27 => [28, 32]
  | 28 => [29, 30, 31, 32]
  | 29 => [30, 32]
  | 30 => [31, 32]
  | 31 => [32]
  | _ => []

private def a5 (a b : ℕ) : ℕ :=
  if a = 32 then b
  else
    let r := a5Row a
    if r.length = 0 then 0 else r.getD ((b - 1) % r.length) 0

private theorem a5_first : ∀ a : Fin 31, a5 (a.val + 1) 1 = a.val + 2 := by decide

private theorem a5_next : ∀ a : Fin 31, ∀ b : Fin 31,
    a.val + 1 < a5 (a.val + 1) (b.val + 1) ∧
    a5 (a.val + 1) (b.val + 1) ≤ 32 ∧
    a5 (a.val + 1) (b.val + 2) = a5 (a5 (a.val + 1) (b.val + 1)) (a.val + 2) := by decide

private theorem a5_eq_value :
    ∀ a b, 0 < a → a ≤ 32 → 0 < b → b ≤ 32 → a5 a b = value 32 a b := by
  have hmain : ∀ k, k < 32 → ∀ b, 0 < b → b ≤ 32 → a5 (32 - k) b = value 32 (32 - k) b := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      intro hk b hb hb32
      cases k with
      | zero =>
        simp only [Nat.sub_zero, a5, ↓reduceIte]
        exact ((value_source 32).top hb hb32).symm
      | succ k =>
        set a := 32 - (k + 1)
        have ha_pos : 0 < a := by omega
        have ha_lt : a < 32 := by omega
        induction b with
        | zero => omega
        | succ b ihb =>
          cases b with
          | zero =>
            have hf := a5_first ⟨a - 1, by omega⟩
            dsimp only at hf
            have ha1 : a - 1 + 1 = a := by omega
            have ha2 : a - 1 + 2 = a + 1 := by omega
            rw [ha1, ha2] at hf
            rw [hf]
            exact ((value_source 32).first ha_pos ha_lt).symm
          | succ b =>
            have hb_pos : 0 < b + 1 := Nat.succ_pos b
            have hb_lt : b + 1 < 32 := by omega
            have hprev : a5 a (b + 1) = value 32 a (b + 1) := ihb hb_pos (by omega)
            have hn := a5_next ⟨a - 1, by omega⟩ ⟨b, by omega⟩
            dsimp only at hn
            have ha1 : a - 1 + 1 = a := by omega
            have ha2 : a - 1 + 2 = a + 1 := by omega
            rw [ha1, ha2] at hn
            have hrec : a5 (a5 a (b + 1)) (a + 1) = value 32 (a5 a (b + 1)) (a + 1) := by
              have h := ih (32 - a5 a (b + 1)) (by omega) (by omega) (a + 1) (by omega) (by omega)
              rwa [show 32 - (32 - a5 a (b + 1)) = a5 a (b + 1) by omega] at h
            rw [hn.2.2, hrec, hprev, (value_source 32).next ha_pos ha_lt hb_pos hb_lt]
  intro a b ha ha32 hb hb32
  have h := hmain (32 - a) (by omega) b hb hb32
  rwa [show 32 - (32 - a) = a by omega] at h

/-- Exact `κ₃ = γ 4` identity in any embedding algebra: `j(γ 2) = γ 4`. -/
theorem act_gen_gamma_two {α : Type*} [LinearOrder α] [WellFoundedLT α]
    (E : EmbeddingAlgebra α) (j : E.A) :
    E.act j (gamma E j 2) = gamma E j 4 := by
  have hval : value (2 ^ 5) 1 4 = 16 := by
    have h := a5_eq_value 1 4 (by omega) (by omega) (by omega) (by omega)
    have hdec : a5 1 4 = 16 := by decide
    simpa [hdec] using h.symm
  have hlt : gamma E j 4 < gamma E j 5 := RealizeAbstractTables.strict E j (by omega)
  have hag := table_mul E j (2 ^ 5) hlt 1 4 (by omega) (by omega) (by omega) (by omega)
  rw [hval] at hag
  have hc := hag.crit (.inr le_rfl)
  rw [E.crit_app, RealizeAbstractTables.one] at hc
  exact hc

variable {o : Ordinal.{u}} {ho : IsSuccPrelimit o}
local notation "Alg" => universeAlgebra ho
local notation "Cmp" => universeComp ho

/-- `γ g 0 = κ₀(g)` and `γ g 1 = κ₁(g)` for any strong mover `g`. -/
private theorem gamma_zero_eq_kappa_zero (g : Self ho) :
    gamma Alg g 0 = kappa Alg g 0 := rfl

private theorem gamma_one_eq_kappa_one (g : Self ho) :
    gamma Alg g 1 = kappa Alg g 1 := by
  have h := act_num_two_pow_gamma Alg g 0
  simpa [RealizeAbstractTables.one, kappa, gamma_zero_eq_kappa_zero] using h.symm

private theorem gamma_two_eq_kappa_two (g : Self ho) :
    gamma Alg g 2 = kappa Alg g 2 := by
  have h := act_num_mersenne_gamma_one Alg g (by omega : 1 ≤ 1)
  simpa [RealizeAbstractTables.one, kappa, gamma_one_eq_kappa_one] using h.symm

private theorem gamma_four_eq_kappa_three (g : Self ho) :
    gamma Alg g 4 = kappa Alg g 3 := by
  have h := act_gen_gamma_two Alg g
  simpa [kappa, gamma_two_eq_kappa_two] using h.symm

/-- `γ g (index H (rightIter .gen t)) = κ_t(g)` for any `H : Leveled` and any strong mover `g`. -/
theorem gamma_index_rightIter_eq_kappa (H : Leveled) (g : Self ho) (t : ℕ) :
    gamma Alg g (RealizeQiComparison.index H (rightIter .gen t)) = kappa Alg g t := by
  rw [← RealizeQiUniversality.critical H g (universeLaws ho) (rightIter .gen t),
      crit_eval_rightIter Cmp g .gen t]
  rfl

/-- `index (levelled z) (rightIter .gen 0) = 0`. -/
theorem index_rightIter_zero (z : Self ho) :
    RealizeQiComparison.index (levelled z) (rightIter .gen 0) = 0 :=
  (RealizeAbstractTables.strict Alg z).injective (by
    rw [gamma_index_rightIter_eq_kappa (levelled z) z 0, gamma_zero_eq_kappa_zero])

/-- `index (levelled z) (rightIter .gen 1) = 1`. -/
theorem index_rightIter_one (z : Self ho) :
    RealizeQiComparison.index (levelled z) (rightIter .gen 1) = 1 :=
  (RealizeAbstractTables.strict Alg z).injective (by
    rw [gamma_index_rightIter_eq_kappa (levelled z) z 1, gamma_one_eq_kappa_one])

/-- `index (levelled z) (rightIter .gen 2) = 2`. -/
theorem index_rightIter_two (z : Self ho) :
    RealizeQiComparison.index (levelled z) (rightIter .gen 2) = 2 :=
  (RealizeAbstractTables.strict Alg z).injective (by
    rw [gamma_index_rightIter_eq_kappa (levelled z) z 2, gamma_two_eq_kappa_two])

/-- `index (levelled z) (rightIter .gen 3) = 4`. -/
theorem index_rightIter_three (z : Self ho) :
    RealizeQiComparison.index (levelled z) (rightIter .gen 3) = 4 :=
  (RealizeAbstractTables.strict Alg z).injective (by
    rw [gamma_index_rightIter_eq_kappa (levelled z) z 3, gamma_four_eq_kappa_three])

/-- `t ↦ index (levelled z) (rightIter .gen t)` is strictly increasing. -/
theorem index_rightIter_strictMono (z : Self ho) :
    StrictMono (fun t => RealizeQiComparison.index (levelled z) (rightIter .gen t)) := by
  intro a b hab
  have hlt : gamma Alg z (RealizeQiComparison.index (levelled z) (rightIter .gen a)) <
      gamma Alg z (RealizeQiComparison.index (levelled z) (rightIter .gen b)) := by
    rw [gamma_index_rightIter_eq_kappa (levelled z) z a,
        gamma_index_rightIter_eq_kappa (levelled z) z b]
    exact kappa_strictMono z hab
  exact (RealizeAbstractTables.strict Alg z).lt_iff_lt.mp hlt

/-- **Exact `κ₀`-Coincidence Characterization for `{leftPow w m, compPow w r}`**:
    `leftPow w m` and `compPow w r` agree at `κ₀(eval w)` if and only if
    `firstZeroBit (m + 1) = index (levelled z) (rightIter .gen (r + 1))`. -/
theorem act_leftPow_eq_compPow_kappa_zero_iff (z : Self ho) (w : Code) (m r : ℕ) :
    (Alg).act (RealizeQiSource.eval Cmp z (leftPow w m))
      (kappa Alg (RealizeQiSource.eval Cmp z w) 0) =
    (Alg).act (RealizeQiSource.eval Cmp z (compPow w r))
      (kappa Alg (RealizeQiSource.eval Cmp z w) 0) ↔
    firstZeroBit (m + 1) = RealizeQiComparison.index (levelled z) (rightIter .gen (r + 1)) := by
  let g := RealizeQiSource.eval Cmp z w
  rw [← gamma_zero_eq_kappa_zero g,
      act_eval_leftPow_gamma_zero Alg z Cmp w m,
      gamma_zero_eq_kappa_zero g,
      act_eval_compPow_kappa Cmp z w r 0, zero_add,
      ← gamma_index_rightIter_eq_kappa (levelled z) g (r + 1)]
  exact (RealizeAbstractTables.strict Alg g).injective.eq_iff

/-- **Exact `κ₁`-Coincidence Characterization for `{leftPow w m, compPow w r}`**:
    `leftPow w m` and `compPow w r` agree at `κ₁(eval w)` if and only if
    `secondZeroBit (m + 1) = index (levelled z) (rightIter .gen (r + 2))`. -/
theorem act_leftPow_eq_compPow_kappa_one_iff (z : Self ho) (w : Code) (m r : ℕ) :
    (Alg).act (RealizeQiSource.eval Cmp z (leftPow w m))
      (kappa Alg (RealizeQiSource.eval Cmp z w) 1) =
    (Alg).act (RealizeQiSource.eval Cmp z (compPow w r))
      (kappa Alg (RealizeQiSource.eval Cmp z w) 1) ↔
    secondZeroBit (m + 1) = RealizeQiComparison.index (levelled z) (rightIter .gen (r + 2)) := by
  let g := RealizeQiSource.eval Cmp z w
  rw [← gamma_one_eq_kappa_one g,
      act_eval_leftPow_gamma_one Alg z Cmp w m,
      gamma_one_eq_kappa_one g,
      act_eval_compPow_kappa Cmp z w r 1,
      show 1 + (r + 1) = r + 2 by omega,
      ← gamma_index_rightIter_eq_kappa (levelled z) g (r + 2)]
  exact (RealizeAbstractTables.strict Alg g).injective.eq_iff

end IndexAndCoinc

/-! ## Section 3. Unconditional All-`n` `Fin 2` Invariance and Prefix Lifts -/

section UnconditionalInvariance

variable {o : Ordinal.{u}} {ho : IsSuccPrelimit o}
variable {o' : Ordinal.{v}} {ho' : IsSuccPrelimit o'}
local notation "Alg" => universeAlgebra ho
local notation "Cmp" => universeComp ho
local notation "Cmp'" => universeComp ho'

private theorem crit_le_of_act_ne {a : Self ho} {x : Set.Iio o}
    (hne : (Alg).act a x ≠ x) : (Alg).crit a ≤ x := by
  by_contra! hlt
  exact hne ((Alg).crit_fix a x hlt)

/-- **General Unequal-Shift `κ₀`-Coincidence Invariance (`{leftPow w m, substCode w c}`)**:
    if `codeShift c ≠ 1`, `eval z (substCode w c)` has critical point `≤ κ₀(eval w)` and maps
    `κ₀(eval w)` to `γ (eval w) j` for some `1 ≤ j = firstZeroBit (m + 1)`, then
    `{leftPow w m, substCode w c}` is unconditionally `Fin 2`-invariant across all movers. -/
theorem two_invariant_leftPow_vs_substCode_of_firstZeroBit (z : Self ho) (z' : Self ho')
    (w c : Code) (m j : ℕ)
    (hshift : codeShift c ≠ 1) (hj : 1 ≤ j) (hf : firstZeroBit (m + 1) = j)
    (hcrit : (Alg).crit (RealizeQiSource.eval Cmp z (substCode w c)) ≤
      kappa Alg (RealizeQiSource.eval Cmp z w) 0)
    (hact : (Alg).act (RealizeQiSource.eval Cmp z (substCode w c))
      (kappa Alg (RealizeQiSource.eval Cmp z w) 0) =
      gamma Alg (RealizeQiSource.eval Cmp z w) j)
    (P : Pattern (Fin 2)) :
    Observes Cmp z ({leftPow w m, substCode w c} : Set Code) P ↔
    Observes Cmp' z' ({leftPow w m, substCode w c} : Set Code) P := by
  have H := levelled z
  have L := universeLaws ho
  let g := RealizeQiSource.eval Cmp z w
  have hlp : substCode w (leftPow .gen m) = leftPow w m := substCode_leftPow w m
  rw [← hlp]
  refine two_invariant_of_named_coinc_of_codeShift_ne_base z z' w
    (by rw [codeShift_leftPow .gen m, codeShift]; exact hshift.symm)
    (RealizeQiComparison.index H w) ?_ ?_ P
  · rw [hlp, ← RealizeQiUniversality.critical H z L w]
    have hact_lp : (Alg).act (RealizeQiSource.eval Cmp z (leftPow w m)) (gamma Alg g 0) =
        gamma Alg g j := by
      rw [act_eval_leftPow_gamma_zero Alg z Cmp w m, hf]
    have hcrit_lp : (Alg).crit (RealizeQiSource.eval Cmp z (leftPow w m)) ≤ gamma Alg g 0 :=
      crit_le_of_act_ne (by
        rw [hact_lp]
        exact ne_of_gt (RealizeAbstractTables.strict Alg g (by omega : 0 < j)))
    exact max_le hcrit_lp hcrit
  · rw [hlp, ← RealizeQiUniversality.critical H z L w]
    change (Alg).act (RealizeQiSource.eval Cmp z (leftPow w m)) (gamma Alg g 0) =
      (Alg).act (RealizeQiSource.eval Cmp z (substCode w c)) (kappa Alg g 0)
    rw [act_eval_leftPow_gamma_zero Alg z Cmp w m, hf, hact]

/-- **General Unequal-Shift `κ₁`-Coincidence Invariance (`{leftPow w m, substCode w c}`)**:
    if `codeShift c ≠ 1`, `eval z (substCode w c)` has critical point `≤ κ₁(eval w)` and maps
    `κ₁(eval w)` to `γ (eval w) j` for some `2 ≤ j = secondZeroBit (m + 1)`, then
    `{leftPow w m, substCode w c}` is unconditionally `Fin 2`-invariant across all movers. -/
theorem two_invariant_leftPow_vs_substCode_of_secondZeroBit (z : Self ho) (z' : Self ho')
    (w c : Code) (m j : ℕ)
    (hshift : codeShift c ≠ 1) (hj : 2 ≤ j) (hs : secondZeroBit (m + 1) = j)
    (hcrit : (Alg).crit (RealizeQiSource.eval Cmp z (substCode w c)) ≤
      kappa Alg (RealizeQiSource.eval Cmp z w) 1)
    (hact : (Alg).act (RealizeQiSource.eval Cmp z (substCode w c))
      (kappa Alg (RealizeQiSource.eval Cmp z w) 1) =
      gamma Alg (RealizeQiSource.eval Cmp z w) j)
    (P : Pattern (Fin 2)) :
    Observes Cmp z ({leftPow w m, substCode w c} : Set Code) P ↔
    Observes Cmp' z' ({leftPow w m, substCode w c} : Set Code) P := by
  have H := levelled z
  have L := universeLaws ho
  let g := RealizeQiSource.eval Cmp z w
  have hlp : substCode w (leftPow .gen m) = leftPow w m := substCode_leftPow w m
  have hk1 : RealizeAbstractTables.gamma Alg z (RealizeQiComparison.index H (rightIter w 1)) =
      kappa Alg g 1 := by
    rw [← RealizeQiUniversality.critical H z L (rightIter w 1),
        crit_eval_rightIter Cmp z w 1]
  rw [← hlp]
  refine two_invariant_of_named_coinc_of_codeShift_ne_base z z' w
    (by rw [codeShift_leftPow .gen m, codeShift]; exact hshift.symm)
    (RealizeQiComparison.index H (rightIter w 1)) ?_ ?_ P
  · rw [hlp, hk1]
    have hact_lp : (Alg).act (RealizeQiSource.eval Cmp z (leftPow w m)) (gamma Alg g 1) =
        gamma Alg g j := by
      rw [act_eval_leftPow_gamma_one Alg z Cmp w m, hs]
    have hcrit_lp : (Alg).crit (RealizeQiSource.eval Cmp z (leftPow w m)) ≤ kappa Alg g 1 := by
      rw [← gamma_one_eq_kappa_one g]
      exact crit_le_of_act_ne (by
        rw [hact_lp]
        exact ne_of_gt (RealizeAbstractTables.strict Alg g (by omega : 1 < j)))
    exact max_le hcrit_lp hcrit
  · rw [hlp, hk1, ← gamma_one_eq_kappa_one g,
        act_eval_leftPow_gamma_one Alg z Cmp w m, hs,
        gamma_one_eq_kappa_one g, hact]

/-- **All-`r` `κ₀` Zero-Bit Coincidence Invariance for `{leftPow w m, compPow w r}`**:
    for all `r ≥ 1`, all `w : Code`, and all `m` with
    `firstZeroBit (m + 1) = index (levelled z) (rightIter .gen (r + 1))`,
    `{leftPow w m, compPow w r}` is unconditionally `Fin 2`-invariant across all movers. -/
theorem two_invariant_leftPow_vs_compPow_of_firstZeroBit (z : Self ho) (z' : Self ho')
    (w : Code) (m r : ℕ) (hr : 1 ≤ r)
    (hf : firstZeroBit (m + 1) = RealizeQiComparison.index (levelled z) (rightIter .gen (r + 1)))
    (P : Pattern (Fin 2)) :
    Observes Cmp z ({leftPow w m, compPow w r} : Set Code) P ↔
    Observes Cmp' z' ({leftPow w m, compPow w r} : Set Code) P := by
  have hcp : substCode w (compPow .gen r) = compPow w r := by
    rw [substCode_compPow]; rfl
  rw [← hcp]
  have hidx_ge : 2 ≤ RealizeQiComparison.index (levelled z) (rightIter .gen (r + 1)) := by
    have h2 : RealizeQiComparison.index (levelled z) (rightIter .gen 2) = 2 :=
      index_rightIter_two z
    rw [← h2]
    exact (index_rightIter_strictMono z).monotone (by omega : 2 ≤ r + 1)
  refine two_invariant_leftPow_vs_substCode_of_firstZeroBit z z' w (compPow .gen r) m
    (RealizeQiComparison.index (levelled z) (rightIter .gen (r + 1)))
    (by rw [codeShift_compPow, codeShift]; omega) (by omega) hf ?_ ?_ P
  · rw [hcp, crit_eval_compPow Cmp z w r]; rfl
  · rw [hcp, act_eval_compPow_kappa Cmp z w r 0, zero_add,
        gamma_index_rightIter_eq_kappa (levelled z) (RealizeQiSource.eval Cmp z w) (r + 1)]

/-- **All-`r` `κ₁` Zero-Bit Coincidence Invariance for `{leftPow w m, compPow w r}`**:
    for all `r ≥ 1`, all `w : Code`, and all `m` with
    `secondZeroBit (m + 1) = index (levelled z) (rightIter .gen (r + 2))`,
    `{leftPow w m, compPow w r}` is unconditionally `Fin 2`-invariant across all movers. -/
theorem two_invariant_leftPow_vs_compPow_of_secondZeroBit (z : Self ho) (z' : Self ho')
    (w : Code) (m r : ℕ) (hr : 1 ≤ r)
    (hs : secondZeroBit (m + 1) = RealizeQiComparison.index (levelled z) (rightIter .gen (r + 2)))
    (P : Pattern (Fin 2)) :
    Observes Cmp z ({leftPow w m, compPow w r} : Set Code) P ↔
    Observes Cmp' z' ({leftPow w m, compPow w r} : Set Code) P := by
  have hcp : substCode w (compPow .gen r) = compPow w r := by
    rw [substCode_compPow]; rfl
  rw [← hcp]
  have hidx_ge : 4 ≤ RealizeQiComparison.index (levelled z) (rightIter .gen (r + 2)) := by
    have h3 : RealizeQiComparison.index (levelled z) (rightIter .gen 3) = 4 :=
      index_rightIter_three z
    rw [← h3]
    exact (index_rightIter_strictMono z).monotone (by omega : 3 ≤ r + 2)
  refine two_invariant_leftPow_vs_substCode_of_secondZeroBit z z' w (compPow .gen r) m
    (RealizeQiComparison.index (levelled z) (rightIter .gen (r + 2)))
    (by rw [codeShift_compPow, codeShift]; omega) (by omega) hs ?_ ?_ P
  · rw [hcp, crit_eval_compPow Cmp z w r]
    exact (kappa_strictMono (RealizeQiSource.eval Cmp z w)).monotone (by omega : 0 ≤ 1)
  · rw [hcp, act_eval_compPow_kappa Cmp z w r 1, show 1 + (r + 1) = r + 2 by omega,
        gamma_index_rightIter_eq_kappa (levelled z) (RealizeQiSource.eval Cmp z w) (r + 2)]

/-- **Explicit Infinite Arithmetic Progression (`r = 1`, `κ₀`-coincidence)**:
    for every `w : Code` and every `m : ℕ` with `(m + 1) % 8 = 3` (`m ≡ 2 (mod 8)`),
    `{leftPow w m, compPow w 1}` (`{leftPow w m, w ∘ w}`) is unconditionally `Fin 2`-invariant. -/
theorem two_invariant_leftPow_vs_compPow_one_of_mod_eight (z : Self ho) (z' : Self ho')
    (w : Code) (m : ℕ) (hmod : (m + 1) % 8 = 3) (P : Pattern (Fin 2)) :
    Observes Cmp z ({leftPow w m, compPow w 1} : Set Code) P ↔
    Observes Cmp' z' ({leftPow w m, compPow w 1} : Set Code) P := by
  refine two_invariant_leftPow_vs_compPow_of_firstZeroBit z z' w m 1 le_rfl ?_ P
  rw [index_rightIter_two z]
  exact (firstZeroBit_eq_iff (m + 1) 2).mpr hmod

/-- **Explicit Infinite Arithmetic Progressions (`r = 1`, `κ₁`-coincidence)**:
    for every `w : Code` and every `m : ℕ` with
    `(m + 1) % 32 ∈ {7, 11, 13, 14}` (`m % 32 ∈ {6, 10, 12, 13}`),
    `{leftPow w m, compPow w 1}` (`{leftPow w m, w ∘ w}`) is unconditionally `Fin 2`-invariant. -/
theorem two_invariant_leftPow_vs_compPow_one_of_mod_thirty_two (z : Self ho) (z' : Self ho')
    (w : Code) (m : ℕ)
    (hmod : (m + 1) % 32 = 7 ∨ (m + 1) % 32 = 11 ∨ (m + 1) % 32 = 13 ∨ (m + 1) % 32 = 14)
    (P : Pattern (Fin 2)) :
    Observes Cmp z ({leftPow w m, compPow w 1} : Set Code) P ↔
    Observes Cmp' z' ({leftPow w m, compPow w 1} : Set Code) P := by
  refine two_invariant_leftPow_vs_compPow_of_secondZeroBit z z' w m 1 le_rfl ?_ P
  rw [index_rightIter_three z]
  refine (secondZeroBit_eq_iff (m + 1) 4).mpr ?_
  rcases hmod with h | h | h | h
  · exact ⟨3, by omega, h⟩
  · exact ⟨2, by omega, h⟩
  · exact ⟨1, by omega, h⟩
  · exact ⟨0, by omega, h⟩

/-- **Explicit Infinite Arithmetic Progression (`r = 2`, `κ₀`-coincidence)**:
    for every `w : Code` and every `m : ℕ` with `(m + 1) % 32 = 15` (`m ≡ 14 (mod 32)`),
    `{leftPow w m, compPow w 2}` (`{leftPow w m, w ∘ (w ∘ w)}`) is unconditionally
    `Fin 2`-invariant. -/
theorem two_invariant_leftPow_vs_compPow_two_of_mod_thirty_two (z : Self ho) (z' : Self ho')
    (w : Code) (m : ℕ) (hmod : (m + 1) % 32 = 15) (P : Pattern (Fin 2)) :
    Observes Cmp z ({leftPow w m, compPow w 2} : Set Code) P ↔
    Observes Cmp' z' ({leftPow w m, compPow w 2} : Set Code) P := by
  refine two_invariant_leftPow_vs_compPow_of_firstZeroBit z z' w m 2 (by omega) ?_ P
  rw [index_rightIter_three z]
  exact (firstZeroBit_eq_iff (m + 1) 4).mpr hmod

/-- **Outer `appPrefixList` Lift for `κ₀` Zero-Bit Coincidence**:
    `{appPrefixList l (leftPow w m), appPrefixList l (compPow w r)}` is unconditionally
    `Fin 2`-invariant whenever `r ≥ 1` and `firstZeroBit (m + 1) = index (levelled z) (rightIter .gen (r + 1))`. -/
theorem two_invariant_appPrefixList_leftPow_vs_compPow_of_firstZeroBit
    (z : Self ho) (z' : Self ho') (l : List Code) (w : Code) (m r : ℕ) (hr : 1 ≤ r)
    (hf : firstZeroBit (m + 1) = RealizeQiComparison.index (levelled z) (rightIter .gen (r + 1)))
    (P : Pattern (Fin 2)) :
    Observes Cmp z ({appPrefixList l (leftPow w m), appPrefixList l (compPow w r)} : Set Code) P ↔
    Observes Cmp' z' ({appPrefixList l (leftPow w m), appPrefixList l (compPow w r)} : Set Code) P := by
  have himg : ({appPrefixList l (leftPow w m), appPrefixList l (compPow w r)} : Set Code) =
      appPrefixList l '' ({leftPow w m, compPow w r} : Set Code) := by
    simp [Set.image_pair]
  rw [himg]
  exact (recover_image_appPrefixList_iff z z' l (Set.toFinite ({leftPow w m, compPow w r} : Set Code))).mpr
    (fun Q => two_invariant_leftPow_vs_compPow_of_firstZeroBit z z' w m r hr hf Q) P

/-- **Outer `appPrefixList` Lift for `κ₁` Zero-Bit Coincidence**:
    `{appPrefixList l (leftPow w m), appPrefixList l (compPow w r)}` is unconditionally
    `Fin 2`-invariant whenever `r ≥ 1` and `secondZeroBit (m + 1) = index (levelled z) (rightIter .gen (r + 2))`. -/
theorem two_invariant_appPrefixList_leftPow_vs_compPow_of_secondZeroBit
    (z : Self ho) (z' : Self ho') (l : List Code) (w : Code) (m r : ℕ) (hr : 1 ≤ r)
    (hs : secondZeroBit (m + 1) = RealizeQiComparison.index (levelled z) (rightIter .gen (r + 2)))
    (P : Pattern (Fin 2)) :
    Observes Cmp z ({appPrefixList l (leftPow w m), appPrefixList l (compPow w r)} : Set Code) P ↔
    Observes Cmp' z' ({appPrefixList l (leftPow w m), appPrefixList l (compPow w r)} : Set Code) P := by
  have himg : ({appPrefixList l (leftPow w m), appPrefixList l (compPow w r)} : Set Code) =
      appPrefixList l '' ({leftPow w m, compPow w r} : Set Code) := by
    simp [Set.image_pair]
  rw [himg]
  exact (recover_image_appPrefixList_iff z z' l (Set.toFinite ({leftPow w m, compPow w r} : Set Code))).mpr
    (fun Q => two_invariant_leftPow_vs_compPow_of_secondZeroBit z z' w m r hr hs Q) P

end UnconditionalInvariance

/-! ## Section 4. Axiom Checks -/

#print axioms act_num_gamma_zero
#print axioms act_num_gamma_one
#print axioms act_leftPow_eq_compPow_kappa_zero_iff
#print axioms act_leftPow_eq_compPow_kappa_one_iff
#print axioms two_invariant_leftPow_vs_compPow_of_firstZeroBit
#print axioms two_invariant_leftPow_vs_compPow_of_secondZeroBit
#print axioms two_invariant_leftPow_vs_compPow_one_of_mod_eight
#print axioms two_invariant_leftPow_vs_compPow_one_of_mod_thirty_two
#print axioms two_invariant_leftPow_vs_compPow_two_of_mod_thirty_two

end LogicUnity.CrossRepo.GeminiRecoverZeroBitCoinc
