import LogicUnity.CrossRepo.RealizeTapePointwiseAligned
import LogicUnity.CrossRepo.RealizeTapePointwiseTower
import LogicUnity.CrossRepo.RealizeTapePointwiseFourJump
import LogicUnity.CrossRepo.RoadMixedLeastSeven

/-!
# Unconditional non-monotonicity laws for `Triple` and predecessor barriers

This module settles the question raised in `seed-criterion/NOTE.md` (section 5)
and `ROW-11-LEAST-COPIES.md` of whether the simple monotonicity law
("a larger second entry never allows a smaller third entry") holds for `Triple`.
Previously this was known to fail only by finite-table computation in `A_22`
(`triples.log`). Here we prove general, unconditional, hypothesis-free
(`Leveled`-free) theorems in `RealizeTapePointwise`:

1. **Core predecessor barriers**:
   - `triple_pred_relative_barrier`: if `2 ∣ c`, `c + 3 < z`, `p < z - 1`,
     `Returns z p`, and `Triple c (z - 1) t`, then `2 * z < p + t`.
   - `triple_pred_tower_barrier`: if `1 ≤ k`, `tower k ∣ p`, `2 ∣ c`,
     `c + 3 < p + tower k`, and `Triple c (p + tower k - 1) t`, then
     `p + tower (k + 1) < t`.
2. **Infinite non-monotonicity families**:
   - `triple_nonmono_dyadic`: for all `n ≥ 2` and `c` with `2 ^ (n + 1) ∣ c`,
     `Triple c (c + 2 ^ n) (c + 2 ^ (n + 1))` holds, whereas every `t` with
     `Triple c (c + 2 ^ n - 1) t` satisfies `c + 2 ^ (n + 1) < t`.
   - `triple_nonmono_shifted_tower`: for all `k ≥ 1` and `p` with
     `2 * tower k ∣ p`, `Triple p (p + tower k) (p + 2 * tower k)` holds,
     whereas every `t` with `Triple p (p + tower k - 1) t` satisfies
     `p + tower (k + 1) < t`.
   - `triple_nonmono_zero_tower`: the `p = 0` specialization, giving
     `Triple 0 (tower k) (2 * tower k)` against `tower (k + 1) < t` for
     `Triple 0 (tower k - 1) t`.
3. **Concrete instances matching `triples.log` and Row 30**:
   - `triple_nonmono_zero_three_four`: `Triple 0 4 8` vs `∀ t, Triple 0 3 t → 16 < t`.
   - `triple_nonmono_four_seven_eight`: `Triple 4 8 16` vs `∀ t, Triple 4 7 t → 20 < t`.
   - `triple_nonmono_eight_eleven_twelve`: `Triple 8 12 16` vs `∀ t, Triple 8 11 t → 24 < t`.
   - `triple_nonmono_sixteen_nineteen_twenty`: `Triple 16 20 24` vs `∀ t, Triple 16 19 t → 32 < t`.
4. **General refutation and `Quad` corollaries**:
   - `triple_not_monotone_in_second`: refutes monotonicity of `Triple` in its
     second argument.
   - `quad_to_triple`, `quad_pred_relative_barrier`, `quad_pred_tower_barrier`:
     `Quad a b t s` implies `Triple b t s`, so the same predecessor barriers
     bound `s` whenever `t = z - 1`.

Not settled: whether the seed `BOGainLimit.gainLimit` has a pointwise-least
admitted chart (`∃ ys, Least seed ys`) or whether `Quad 4 256 t s` is monotone
in `t`.
-/

namespace LogicUnity.CrossRepo.GeminiMixedTripleNonMono

open LogicUnity.TrackA LaverFBridge AppFiniteCriticalAction
open RealizeTapePointwise RoadMixedMinima RoadMixedLeastSeven

/-! ## Section 1: Transporting `Triple c (c + 1) (c + 2)` across a predecessor -/

/-- Any even `c` starts a unit triple `c ↦ c + 1 ↦ c + 2`. -/
theorem triple_even_unit {c : ℕ} (hc : 2 ∣ c) : Triple c (c + 1) (c + 2) := by
  have hs : Slide c (2 ^ 1) := Slide.divides (by simpa using hc)
  have h0 : Triple 0 1 2 := by simpa using jump_pow 0
  simpa using hs.triple h0 (by decide) (by decide) (by decide)

/-- If `2 ∣ c`, `c + 3 < z`, and `Triple c (z - 1) t`, then there is a level `M`
and a word `g` with `sigN M g = z - 1` and `actN M g z < t` (with `t < M`). -/
private theorem exists_pred_word {c z t : ℕ}
    (hc : 2 ∣ c) (hcz : c + 3 < z) (ht : Triple c (z - 1) t) :
    ∃ (M : ℕ) (g : LTerm),
      t < M ∧ sigN M g = z - 1 ∧ actN M g z < t := by
  have hlt : z - 1 < t := by
    have hgap := RealizeTapeGaps.triple (by omega : c < z - 1) ht
    omega
  obtain ⟨f, hf_sig, hf_c, hf_z1⟩ :=
    (triple_iff (N := t + 1) (by omega) (by omega) (Nat.lt_succ_self t)).mp ht
  have hf_lt1 : z - 1 < actN (t + 1) f (c + 1) := by
    rw [← hf_c]
    exact actN_strict_active (by omega : c < c + 1) (by omega)
  have hf_lt2 : actN (t + 1) f (c + 1) < actN (t + 1) f (c + 2) :=
    actN_strict_active (by omega : c + 1 < c + 2)
      ((actN_mono (t + 1) f (by omega : c + 1 ≤ z - 1)).trans_lt (by omega))
  have hf_lt3 : actN (t + 1) f (c + 2) < t := by
    have h := actN_strict_active (by omega : c + 2 < z - 1)
      ((actN_mono (t + 1) f (by omega : c + 2 ≤ z - 1)).trans_lt (by omega))
    rwa [hf_z1] at h
  have htr : Triple (z - 1) (actN (t + 1) f (c + 1)) (actN (t + 1) f (c + 2)) := by
    have h := (triple_even_unit hc).transport (f := f) (N := t + 1)
      (by omega) (by omega) (by omega) (by omega)
    rwa [hf_c] at h
  obtain ⟨g, hg_sig, _, hg_hi⟩ :=
    (triple_iff (N := t + 1) (by omega) (by omega) (by omega)).mp htr
  have hgz : actN (t + 1) g z ≤ actN (t + 1) f (c + 2) := by
    rw [← hg_hi]
    exact actN_mono (t + 1) g (by omega : z ≤ actN (t + 1) f (c + 1))
  exact ⟨t + 1, g, Nat.lt_succ_self t, hg_sig, lt_of_le_of_lt hgz hf_lt3⟩

/-! ## Section 2: General predecessor barriers -/

/-- **Relative predecessor barrier**: if `Returns z p` holds and `c` is even with
`c + 3 < z`, then any `Triple c (z - 1) t` must clear `2 * z - p` strictly. -/
theorem triple_pred_relative_barrier {c z p t : ℕ}
    (hc : 2 ∣ c) (hcz : c + 3 < z) (hret : Returns z p)
    (ht : Triple c (z - 1) t) :
    2 * z < p + t := by
  obtain ⟨M, g, htM, hg_sig, hgz⟩ := exists_pred_word hc hcz ht
  have hrel := hret.relative g (by omega : sigN M g < z) (hgz.trans htM)
  omega

/-- **Shifted tower predecessor barrier**: if `1 ≤ k`, `tower k ∣ p`, `2 ∣ c`,
and `c + 3 < p + tower k`, then any `Triple c (p + tower k - 1) t` satisfies
`p + tower (k + 1) < t`. -/
theorem triple_pred_tower_barrier {p c k t : ℕ}
    (hk : 1 ≤ k) (hp : tower k ∣ p) (hc : 2 ∣ c) (hcz : c + 3 < p + tower k)
    (ht : Triple c (p + tower k - 1) t) :
    p + tower (k + 1) < t := by
  have htk : 4 ≤ tower k := by
    have h1 : 2 ≤ 2 ^ k := by
      have := Nat.pow_le_pow_right (by decide : 0 < 2) hk
      simpa using this
    have := Nat.pow_le_pow_right (by decide : 0 < 2) h1
    simpa [tower] using this
  obtain ⟨M, g, htM, hg_sig, hgz⟩ := exists_pred_word hc hcz ht
  have hs : Slide p (2 ^ (2 ^ k)) := Slide.divides (by simpa [tower] using hp)
  have hp_fix : actN M g p = p := actN_fix (by omega : p < sigN M g)
  have hsq : p + 2 ^ (2 ^ k) * 2 ^ (2 ^ k) ≤ actN M g (p + 2 ^ (2 ^ k)) :=
    hs.square (returns_tower k) g
      (by change sigN M g < p + tower k; omega)
      (by rw [hp_fix]; change p < p + tower k; omega)
      (by change actN M g (p + tower k) < M; exact hgz.trans htM)
  change p + tower k * tower k ≤ actN M g (p + tower k) at hsq
  rw [tower_succ]
  omega

/-! ## Section 3: Infinite families of `Triple` non-monotonicity -/

/-- **Dyadic non-monotonicity family**: for every `n ≥ 2` and `c` divisible by
`2 ^ (n + 1)`, the larger second entry `c + 2 ^ n` achieves `c + 2 ^ (n + 1)`,
whereas the smaller second entry `c + 2 ^ n - 1` forces `t > c + 2 ^ (n + 1)`. -/
theorem triple_nonmono_dyadic {c n : ℕ} (hn : 2 ≤ n) (hc : 2 ^ (n + 1) ∣ c) :
    Triple c (c + 2 ^ n) (c + 2 ^ (n + 1)) ∧
    ∀ t, Triple c (c + 2 ^ n - 1) t → c + 2 ^ (n + 1) < t := by
  have hpow2 : 4 ≤ 2 ^ n := by
    have := Nat.pow_le_pow_right (by decide : 0 < 2) hn
    simpa using this
  have h2c : 2 ∣ c := dvd_trans (by rw [← pow_one 2]; exact pow_dvd_pow 2 (by omega)) hc
  have h2nc : 2 ^ n ∣ c := dvd_trans (pow_dvd_pow 2 (Nat.le_succ n)) hc
  constructor
  · have hs : Slide c (2 ^ (n + 1)) := Slide.divides hc
    have htr := hs.triple (jump_pow n) (Nat.two_pow_pos n)
      (Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self n)) le_rfl
    simpa only [Nat.add_zero] using htr
  · intro t ht
    have hret : Returns (c + 2 ^ n) c := returns_interval_iff.mpr h2nc
    have hbar := triple_pred_relative_barrier h2c (by omega) hret ht
    rw [pow_succ, Nat.mul_two]
    omega

/-- **Shifted tower non-monotonicity family**: for every `k ≥ 1` and `p` divisible
by `2 * tower k`, `Triple p (p + tower k) (p + 2 * tower k)` holds, while every
`Triple p (p + tower k - 1) t` satisfies `p + tower (k + 1) < t` (a quadratic
jump above `p`). -/
theorem triple_nonmono_shifted_tower {p k : ℕ} (hk : 1 ≤ k) (hp : 2 * tower k ∣ p) :
    Triple p (p + tower k) (p + 2 * tower k) ∧
    ∀ t, Triple p (p + tower k - 1) t → p + tower (k + 1) < t := by
  have hpow_eq : 2 * tower k = 2 ^ (2 ^ k + 1) := by
    rw [tower, pow_succ, Nat.mul_comm]
  have hp_pow : 2 ^ (2 ^ k + 1) ∣ p := by rwa [← hpow_eq]
  have hp_tk : tower k ∣ p := dvd_trans (dvd_mul_left (tower k) 2) hp
  have h2p : 2 ∣ p := dvd_trans (dvd_mul_right 2 (tower k)) hp
  have htk : 4 ≤ tower k := by
    have h1 : 2 ≤ 2 ^ k := by
      have := Nat.pow_le_pow_right (by decide : 0 < 2) hk
      simpa using this
    have := Nat.pow_le_pow_right (by decide : 0 < 2) h1
    simpa [tower] using this
  constructor
  · have hs : Slide p (2 ^ (2 ^ k + 1)) := Slide.divides hp_pow
    have htr := hs.triple (jump_pow (2 ^ k)) (Nat.two_pow_pos _)
      (Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self _)) le_rfl
    simpa only [Nat.add_zero, ← hpow_eq, tower] using htr
  · intro t ht
    exact triple_pred_tower_barrier hk hp_tk h2p (by omega) ht

/-- **Zero-based tower non-monotonicity**: for every `k ≥ 1`,
`Triple 0 (tower k) (2 * tower k)` holds, while every `Triple 0 (tower k - 1) t`
satisfies `tower (k + 1) < t`. -/
theorem triple_nonmono_zero_tower {k : ℕ} (hk : 1 ≤ k) :
    Triple 0 (tower k) (2 * tower k) ∧
    ∀ t, Triple 0 (tower k - 1) t → tower (k + 1) < t := by
  simpa using triple_nonmono_shifted_tower (p := 0) hk (dvd_zero _)

/-! ## Section 4: Concrete instances matching `triples.log` and Row 30 -/

/-- `0 ↦ 4 ↦ 8` vs `0 ↦ 3 ↦ t` forcing `16 < t`. -/
theorem triple_nonmono_zero_three_four :
    Triple 0 4 8 ∧ ∀ t, Triple 0 3 t → 16 < t := by
  have h := triple_nonmono_zero_tower (k := 1) le_rfl
  simpa [tower] using h

/-- Exact Row 30 instance: `4 ↦ 8 ↦ 16` vs `4 ↦ 7 ↦ t` forcing `20 < t`. -/
theorem triple_nonmono_four_seven_eight :
    Triple 4 8 16 ∧ ∀ t, Triple 4 7 t → 20 < t := by
  constructor
  · exact Four.jump.square
  · intro t ht
    have h := triple_pred_tower_barrier (p := 4) (c := 4) (k := 1) (t := t)
      le_rfl (by decide) (by decide) (by decide) ht
    simpa [tower] using h

/-- `8 ↦ 12 ↦ 16` vs `8 ↦ 11 ↦ t` forcing `24 < t`. -/
theorem triple_nonmono_eight_eleven_twelve :
    Triple 8 12 16 ∧ ∀ t, Triple 8 11 t → 24 < t := by
  have h := triple_nonmono_shifted_tower (p := 8) (k := 1) le_rfl (by decide)
  simpa [tower] using h

/-- `16 ↦ 20 ↦ 24` vs `16 ↦ 19 ↦ t` forcing `32 < t`. -/
theorem triple_nonmono_sixteen_nineteen_twenty :
    Triple 16 20 24 ∧ ∀ t, Triple 16 19 t → 32 < t := by
  have h := triple_nonmono_shifted_tower (p := 16) (k := 1) le_rfl (by decide)
  simpa [tower] using h

/-- **Unconditional refutation of `Triple` monotonicity in the second entry.** -/
theorem triple_not_monotone_in_second :
    ¬ (∀ c e₁ e₂ t₂, c < e₁ → e₁ < e₂ → Triple c e₂ t₂ →
        ∃ t₁, t₁ ≤ t₂ ∧ Triple c e₁ t₁) := by
  intro hmono
  obtain ⟨h48, h3⟩ := triple_nonmono_zero_three_four
  obtain ⟨t₁, ht₁_le, ht₁⟩ := hmono 0 3 4 8 (by decide) (by decide) h48
  have h16 := h3 t₁ ht₁
  omega

/-! ## Section 5: `Quad` projection and predecessor barriers -/

/-- Any `Quad a b t s` with `b < t < s` projects to `Triple b t s` via `.dot g g`. -/
theorem quad_to_triple {a b t s : ℕ} (h : Quad a b t s) (hbt : b < t) (hts : t < s) :
    Triple b t s := by
  obtain ⟨N, g, hsN, hg_sig, hg_a, hg_b, hg_t⟩ := h
  refine (triple_iff (N := N) (by omega) (by omega) hsN).mpr ⟨.dot g g, ?_, ?_, ?_⟩
  · rw [sigN_app, hg_sig, hg_a]
  · have h1 := actN_app N g g a
    rw [hg_a, hg_b] at h1
    exact h1
  · have h2 := actN_app N g g b
    rw [hg_b, hg_t] at h2
    exact h2

/-- Predecessor relative barrier lifted to `Quad a b (z - 1) s`. -/
theorem quad_pred_relative_barrier {a b z p s : ℕ}
    (hb : 2 ∣ b) (hbz : b + 3 < z) (hret : Returns z p)
    (hq : Quad a b (z - 1) s) (hzs : z - 1 < s) :
    2 * z < p + s :=
  triple_pred_relative_barrier hb hbz hret (quad_to_triple hq (by omega) hzs)

/-- Predecessor tower barrier lifted to `Quad a b (p + tower k - 1) s`. -/
theorem quad_pred_tower_barrier {a b p k s : ℕ}
    (hk : 1 ≤ k) (hp : tower k ∣ p) (hb : 2 ∣ b) (hbz : b + 3 < p + tower k)
    (hq : Quad a b (p + tower k - 1) s) (hzs : p + tower k - 1 < s) :
    p + tower (k + 1) < s :=
  triple_pred_tower_barrier hk hp hb hbz (quad_to_triple hq (by omega) hzs)

end LogicUnity.CrossRepo.GeminiMixedTripleNonMono

#print axioms LogicUnity.CrossRepo.GeminiMixedTripleNonMono.triple_pred_relative_barrier
#print axioms LogicUnity.CrossRepo.GeminiMixedTripleNonMono.triple_pred_tower_barrier
#print axioms LogicUnity.CrossRepo.GeminiMixedTripleNonMono.triple_nonmono_dyadic
#print axioms LogicUnity.CrossRepo.GeminiMixedTripleNonMono.triple_nonmono_shifted_tower
#print axioms LogicUnity.CrossRepo.GeminiMixedTripleNonMono.triple_nonmono_zero_tower
#print axioms LogicUnity.CrossRepo.GeminiMixedTripleNonMono.triple_nonmono_zero_three_four
#print axioms LogicUnity.CrossRepo.GeminiMixedTripleNonMono.triple_nonmono_four_seven_eight
#print axioms LogicUnity.CrossRepo.GeminiMixedTripleNonMono.triple_nonmono_eight_eleven_twelve
#print axioms LogicUnity.CrossRepo.GeminiMixedTripleNonMono.triple_nonmono_sixteen_nineteen_twenty
#print axioms LogicUnity.CrossRepo.GeminiMixedTripleNonMono.triple_not_monotone_in_second
#print axioms LogicUnity.CrossRepo.GeminiMixedTripleNonMono.quad_to_triple
#print axioms LogicUnity.CrossRepo.GeminiMixedTripleNonMono.quad_pred_relative_barrier
#print axioms LogicUnity.CrossRepo.GeminiMixedTripleNonMono.quad_pred_tower_barrier
