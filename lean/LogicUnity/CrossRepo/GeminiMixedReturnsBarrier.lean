import LogicUnity.CrossRepo.RealizeTapePointwiseExpand
import LogicUnity.CrossRepo.RoadStem256

/-!
# Exact classification of `Returns y 1` and double-exponential barrier on `Returns y 4`

Row 11 / Row 30 (`MIXED-MINIMA`, `BLOCKED-OPUS56.md`):
`GeminiSeedTransport.no_least_of_returns` gives a conditional refutation of a pointwise-least
admitted chart for the seed `BOGainLimit.gainLimit` from any `y` satisfying `512 ≤ y ≤ actN (v + 1) u 8`
and `Returns y 4`.

This module proves unconditionally (without `Leveled` or any large-cardinal hypothesis):

1. **Exact classification of `Returns y 1` (`returns_one_iff`):**
   `Returns y 1 ↔ ∃ k : ℕ, y = 2 ^ (2 ^ k)`, matching `RealizeTapePointwise.returns_iff`
   (`Returns y 0 ↔ ∃ n : ℕ, y = 2 ^ n`).
   Along the way we obtain `triple_one_double_exp`: `∀ k ≥ 1, Triple 1 (2 ^ (2 ^ k)) (2 ^ (2 ^ (k + 1)))`.
2. **General square barrier (`Returns.square_barrier`):**
   For every `n c y : ℕ`, if `Returns (2 ^ n) 1`, `0 < c < 2 ^ n < y`, and `Returns y c`,
   then `2 ^ n * 2 ^ n ≤ y`.
3. **Consequences for `Returns y 4` and `GeminiSeedTransport.no_least_of_returns`:**
   - `returns_256_four`: `Returns 256 4` holds unconditionally (combining `RoadStem256.top_row`
     with the lifted power-of-two chain at `256`).
   - `returns_gt_16_double_exp`: for any `0 < c < 16 < y`, `Returns y c → ∃ k ≥ 3, y = 2 ^ (2 ^ k)`.
   - `not_returns_four_between_256_65536` and `not_returns_512_four`: `¬ Returns y 4` for all
     `256 < y < 65536`; in particular `¬ Returns 512 4`.
   - `returns_four_ge_65536`: any `y ≥ 512` with `Returns y 4` must satisfy `65536 ≤ y` and
     `∃ k ≥ 4, y = 2 ^ (2 ^ k)`. Thus the `512 ≤ y` lower bound in `GeminiSeedTransport.no_least_of_returns`
     cannot be realized below `65536`, and any instantiation requires `65536 ≤ actN (v + 1) u 8`.

**Honest scope:** This module does **not** decide `∃ ys, Least BOGainLimit.gainLimit ys`, does not
decide whether `Returns 65536 4` holds, and does not compute any open critical value (`v, w, x, y, z`).
-/

namespace LogicUnity.CrossRepo.GeminiMixedReturnsBarrier

open LogicUnity.TrackA LaverFBridge AppFiniteCriticalAction
open RealizeTapePointwise RealizeTapePointwise.Width

/-! ## Section 1: Power-of-two return chains and `Returns (2 ^ (2 ^ k)) 1` -/

/-- A chain of `Triple`s ending at `2 ^ n`, stepping only through powers of two `2 ^ j` (`j < n`),
starting from `2 ^ a` and reaching `2 ^ (n - 1)`. -/
inductive PowChain (n : ℕ) : ℕ → Prop
  | top : PowChain n (n - 1)
  | step {a b : ℕ} : a < b → b < n → Triple (2 ^ a) (2 ^ b) (2 ^ n) →
      PowChain n b → PowChain n a

/-- Every `PowChain n a` (`1 ≤ n`) yields `Returns (2 ^ n) (2 ^ a)`. -/
theorem PowChain.toReturns {n a : ℕ} (hn : 1 ≤ n) (h : PowChain n a) :
    Returns (2 ^ n) (2 ^ a) := by
  induction h with
  | top =>
    have heq : 2 ^ n = 2 * 2 ^ (n - 1) := by
      have : n = (n - 1) + 1 := by omega
      conv_lhs => rw [this, pow_succ, Nat.mul_comm]
    rw [heq]
    exact (returns_pow (n - 1)).upper
  | step hab _ htr _ ih =>
    exact .step (Nat.pow_lt_pow_right (by decide) hab) htr ih

/-- Exact action of `pairWord 1 (2 ^ m)` on all powers of two `2 ^ j` (`j ≤ m`) at `level (2 ^ m)`. -/
theorem pair_square_pow_act {m : ℕ} (hm : 1 ≤ m) (hr : Returns (2 ^ m) 1) :
    ∀ j ≤ m, actN (Width.level (2 ^ m)) (pairWord 1 (2 ^ m)) (2 ^ j) = 2 ^ (m + j) := by
  set q := 2 ^ m
  set f := pairWord 1 q
  set N := Width.level q
  have hq2 : 2 ≤ q := by
    have := Nat.pow_le_pow_right (by decide : 1 ≤ 2) hm
    simpa [q] using this
  have hsq := Width.pair_square ⟨m, rfl⟩ hr
  have hs : sigN N f = 1 := hsq.1
  have h1 : actN N f 1 = q := hsq.2.1
  have hq : actN N f q = q * q := hsq.2.2
  have h0 : actN N f 0 = 0 := actN_fix (by rw [hs]; decide)
  have hqqN : q * q < N := Nat.lt_succ_self (q * q)
  have hstep : ∀ j < m, 2 * actN N f (2 ^ j) ≤ actN N f (2 ^ (j + 1)) := by
    intro j hj
    have hpow_le : 2 ^ (j + 1) ≤ q := Nat.pow_le_pow_right (by decide) hj
    have hact_lt : actN N f (2 ^ (j + 1)) < N :=
      (actN_mono N f hpow_le).trans_lt (hq.trans_lt hqqN)
    have hltN : 2 ^ (j + 1) < N :=
      hpow_le.trans_lt (lt_of_lt_of_le (by nlinarith) hqqN.le)
    have htr := (jump_pow j).transport (Nat.two_pow_pos j)
      (Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self j)) hltN hact_lt
    rw [h0] at htr
    have hpos : 0 < actN N f (2 ^ j) := by
      have h1le : 1 ≤ 2 ^ j := Nat.one_le_two_pow
      have := actN_mono N f h1le
      rw [h1] at this
      omega
    have hgap := RealizeTapeGaps.triple hpos htr
    omega
  have hlo : ∀ j ≤ m, q * 2 ^ j ≤ actN N f (2 ^ j) := by
    intro j
    induction j with
    | zero =>
      intro _
      simpa [Nat.mul_one] using h1.ge
    | succ j ih =>
      intro hj
      have hprev := ih (by omega)
      have hst := hstep j (by omega)
      have hmul : q * 2 ^ (j + 1) = 2 * (q * 2 ^ j) := by
        rw [pow_succ]; ring
      omega
  have hhi : ∀ d ≤ m, actN N f (2 ^ (m - d)) ≤ q * 2 ^ (m - d) := by
    intro d
    induction d with
    | zero =>
      intro _
      simpa [q] using hq.le
    | succ d ih =>
      intro hd
      have hprev := ih (by omega)
      have hsub : m - (d + 1) + 1 = m - d := by omega
      have hst := hstep (m - (d + 1)) (by omega)
      rw [hsub] at hst
      have hmul : q * 2 ^ (m - d) = 2 * (q * 2 ^ (m - (d + 1))) := by
        rw [← hsub, pow_succ]; ring
      omega
  intro j hj
  have h1' := hlo j hj
  have h2' := hhi (m - j) (by omega)
  rw [Nat.sub_sub_self hj] at h2'
  have heq : actN N f (2 ^ j) = q * 2 ^ j := le_antisymm h2' h1'
  rw [heq, pow_add]

/-- Transporting a `PowChain m a` by `pairWord 1 (2 ^ m)` yields `PowChain (2 * m) (m + a)`. -/
theorem PowChain.transport_square {m a : ℕ} (hm : 1 ≤ m) (hr : Returns (2 ^ m) 1)
    (h : PowChain m a) : PowChain (2 * m) (m + a) := by
  have hact := pair_square_pow_act hm hr
  set q := 2 ^ m
  set N := Width.level q
  have hq2 : 2 ≤ q := by
    have := Nat.pow_le_pow_right (by decide : 1 ≤ 2) hm
    simpa [q] using this
  have hqqN : 2 ^ (2 * m) < N := by
    have : 2 ^ (2 * m) = q * q := by rw [two_mul, pow_add]
    rw [this]
    exact Nat.lt_succ_self (q * q)
  have hqN : 2 ^ m < N := (by nlinarith : q < q * q).trans (Nat.lt_succ_self (q * q))
  induction h with
  | top =>
    have heq : m + (m - 1) = 2 * m - 1 := by omega
    rw [heq]
    exact .top
  | @step a b hab hbm htr _ ih =>
    have htr' := htr.transport (Nat.pow_lt_pow_right (by decide) hab)
      (Nat.pow_lt_pow_right (by decide) hbm) hqN
      (by rw [hact m le_rfl, ← two_mul]; exact hqqN)
    rw [hact a (by omega), hact b (by omega), hact m le_rfl, ← two_mul] at htr'
    exact .step (by omega) (by omega) htr' ih

/-- Lifting `PowChain m 0` to `PowChain (2 * m) 0`. -/
theorem PowChain.lift {m : ℕ} (hm : 1 ≤ m) (h : PowChain m 0) : PowChain (2 * m) 0 := by
  have hr : Returns (2 ^ m) 1 := by simpa using h.toReturns hm
  have hsq : Triple (2 ^ 0) (2 ^ m) (2 ^ (2 * m)) := by
    have ht := square_jump ⟨m, rfl⟩ hr
    have heq : 2 ^ m * 2 ^ m = 2 ^ (2 * m) := by rw [two_mul, pow_add]
    simpa [heq] using ht
  have hrest : PowChain (2 * m) m := by
    simpa using h.transport_square hm hr
  exact .step (by omega) (by omega) hsq hrest

/-- Every `k ≥ 1` admits a power-of-two return chain from `1` to `2 ^ (2 ^ k)`. -/
theorem powChain_two_pow : ∀ k : ℕ, 1 ≤ k → PowChain (2 ^ k) 0
  | 0, hk => by omega
  | 1, _ => .step (by decide : 0 < 1) (by decide : 1 < 2) gen_triple .top
  | k + 2, _ => by
    have ih := powChain_two_pow (k + 1) (by omega)
    have hm : 1 ≤ 2 ^ (k + 1) := Nat.one_le_two_pow
    have hl := ih.lift hm
    rwa [show 2 * 2 ^ (k + 1) = 2 ^ (k + 2) by ring] at hl

/-- Unconditional double-exponential returns from `1`: `Returns (2 ^ (2 ^ k)) 1` for all `k : ℕ`. -/
theorem returns_one_of_double_exp : ∀ k : ℕ, Returns (2 ^ (2 ^ k)) 1
  | 0 => .last
  | k + 1 => by
    simpa using (powChain_two_pow (k + 1) (by omega)).toReturns Nat.one_le_two_pow

/-- Unconditional double-exponential jump triples from `1`:
`Triple 1 (2 ^ (2 ^ k)) (2 ^ (2 ^ (k + 1)))` for all `k : ℕ`. -/
theorem triple_one_double_exp (k : ℕ) :
    Triple 1 (2 ^ (2 ^ k)) (2 ^ (2 ^ (k + 1))) := by
  have ht := square_jump ⟨2 ^ k, rfl⟩ (returns_one_of_double_exp k)
  have heq : 2 ^ (2 ^ k) * 2 ^ (2 ^ k) = 2 ^ (2 ^ (k + 1)) := by
    rw [← pow_add, ← two_mul, Nat.mul_comm, ← pow_succ]
  rwa [heq] at ht

/-! ## Section 2: General square barrier and exact classification of `Returns y 1` -/

/-- **General square barrier (unconditional):**
if `Returns (2 ^ n) 1` and `0 < c < 2 ^ n < y`, then `Returns y c` forces `2 ^ n * 2 ^ n ≤ y`. -/
theorem Returns.square_barrier {n c y : ℕ} (hq : Returns (2 ^ n) 1)
    (hc : 0 < c) (hcq : c < 2 ^ n) (hqy : 2 ^ n < y) (hy : Returns y c) :
    2 ^ n * 2 ^ n ≤ y := by
  induction hy with
  | @last c => omega
  | @step c x y hcx htr hrest ih =>
    rcases lt_or_ge x (2 ^ n) with hx | hx
    · exact ih (hc.trans hcx) hx hqy
    · let N := y + 1
      have hyN : y < N := Nat.lt_succ_self y
      have hxN : x < N := hrest.lt.trans hyN
      have hcN : c < N := hcx.trans hxN
      obtain ⟨w, hw_sig, _, hw_x⟩ := (triple_iff hcN hxN hyN).mp htr
      have hw0 : actN N w 0 = 0 := actN_fix (by omega)
      have hwq_le : actN N w (2 ^ n) ≤ y := (actN_mono N w hx).trans_eq hw_x
      have hsq := (Slide.zero (2 ^ n)).square hq w
        (by rw [Nat.zero_add, hw_sig]; exact hcq)
        (by rw [Nat.zero_add, hw0]; exact Nat.two_pow_pos n)
        (by rw [Nat.zero_add]; exact hwq_le.trans_lt hyN)
      rw [Nat.zero_add, Nat.zero_add] at hsq
      exact hsq.trans hwq_le

/-- Every `y ≥ 2` lies in a unique double-exponential bracket `[2 ^ (2 ^ k), 2 ^ (2 ^ (k + 1)))`. -/
private theorem exists_double_exp_bracket {y : ℕ} (hy : 2 ≤ y) :
    ∃ k : ℕ, 2 ^ (2 ^ k) ≤ y ∧ y < 2 ^ (2 ^ (k + 1)) := by
  have hex : ∃ m : ℕ, y < 2 ^ (2 ^ m) := by
    refine ⟨y, ?_⟩
    have h1 : y < 2 ^ y := Nat.lt_two_pow_self
    have h2 : 2 ^ y ≤ 2 ^ (2 ^ y) := Nat.pow_le_pow_right (by decide) (Nat.le_of_lt h1)
    exact h1.trans_le h2
  classical
  let m := Nat.find hex
  have hm : y < 2 ^ (2 ^ m) := Nat.find_spec hex
  have hm_pos : 0 < m := by
    by_contra h0
    have : m = 0 := by omega
    rw [this] at hm
    omega
  refine ⟨m - 1, ?_, ?_⟩
  · by_contra hlt
    exact Nat.find_min hex (show m - 1 < m by omega) (by omega)
  · rwa [Nat.sub_add_cancel hm_pos]

/-- **Exact classification of `Returns y 1` (unconditional, no `Leveled`):**
`Returns y 1` holds if and only if `y = 2 ^ (2 ^ k)` for some `k : ℕ`. -/
theorem returns_one_iff {y : ℕ} : Returns y 1 ↔ ∃ k : ℕ, y = 2 ^ (2 ^ k) := by
  constructor
  · intro hy
    have hy2 : 2 ≤ y := hy.lt
    obtain ⟨k, hlo, hhi⟩ := exists_double_exp_bracket hy2
    rcases hlo.eq_or_lt with rfl | hlt
    · exact ⟨k, rfl⟩
    · exfalso
      cases k with
      | zero =>
        have hcross := hy.no_cross (returns_pow 1) (by decide : 1 < 2 ^ 1) hlt
        omega
      | succ k =>
        have h1lt : 1 < 2 ^ (2 ^ (k + 1)) := by
          have : 4 ≤ 2 ^ (2 ^ (k + 1)) := by
            have h2 : 2 ≤ 2 ^ (k + 1) := by
              have := Nat.pow_le_pow_right (by decide : 1 ≤ 2) (show 1 ≤ k + 1 by omega)
              simpa using this
            exact (by decide : 4 = 2 ^ 2).le.trans (Nat.pow_le_pow_right (by decide) h2)
          omega
        have hbar := Returns.square_barrier (returns_one_of_double_exp (k + 1))
          (by decide) h1lt hlt hy
        have heq : 2 ^ (2 ^ (k + 1)) * 2 ^ (2 ^ (k + 1)) = 2 ^ (2 ^ (k + 1 + 1)) := by
          rw [← pow_add, ← two_mul, Nat.mul_comm, ← pow_succ]
        rw [heq] at hbar
        exact absurd hbar (not_le.mpr hhi)
  · rintro ⟨k, rfl⟩
    exact returns_one_of_double_exp k

/-! ## Section 3: Consequences for `Returns y 4` and Row 11 / Row 30 (`MIXED-MINIMA`) -/

/-- Unconditional `Triple 4 16 256`, extracted directly from `RoadStem256.top_row`. -/
theorem triple_four_16_256 : Triple 4 16 256 := by
  obtain ⟨_, h4, h16, _⟩ := RoadStem256.top_row
  have heq : RoadStem256.W 65520 = pairWord 4 16 := rfl
  have hsig : sigN 257 (RoadStem256.W 65520) = 4 := by
    rw [heq]
    exact (pair_actions (show 4 < 16 by decide) (by decide)).1
  exact (triple_iff (N := 257) (by decide) (by decide) (by decide)).mpr
    ⟨RoadStem256.W 65520, hsig, h4, h16⟩

/-- `Returns 256 4` holds unconditionally. -/
theorem returns_256_four : Returns 256 4 := by
  have h16 : Returns 256 16 := by
    have hc4 : PowChain 4 0 := powChain_two_pow 2 (by decide)
    have hr16 : Returns (2 ^ 4) 1 := by simpa using hc4.toReturns (by decide)
    have hc8 : PowChain 8 4 := by
      simpa using hc4.transport_square (by decide) hr16
    simpa using hc8.toReturns (by decide)
  exact .step (by decide : 4 < 16) triple_four_16_256 h16

/-- **Double-exponential restriction above `16`:**
for any `0 < c < 16 < y`, `Returns y c` forces `y = 2 ^ (2 ^ k)` with `k ≥ 3` (`256, 65536, …`). -/
theorem returns_gt_16_double_exp {c y : ℕ} (hc : 0 < c) (hc16 : c < 16) (hy16 : 16 < y)
    (hy : Returns y c) : ∃ k : ℕ, 3 ≤ k ∧ y = 2 ^ (2 ^ k) := by
  obtain ⟨k, hlo, hhi⟩ := exists_double_exp_bracket (by omega : 2 ≤ y)
  have hk2 : 2 ≤ k := by
    by_contra hlt
    rcases show k = 0 ∨ k = 1 by omega with rfl | rfl <;> omega
  rcases hlo.eq_or_lt with rfl | hlt
  · have hk3 : 3 ≤ k := by
      by_contra hlt'
      have : k = 2 := by omega
      subst this
      omega
    exact ⟨k, hk3, rfl⟩
  · exfalso
    have hc_lt : c < 2 ^ (2 ^ k) := by
      have h16_le : 16 ≤ 2 ^ (2 ^ k) := by
        have h4 : 4 ≤ 2 ^ k := by
          have := Nat.pow_le_pow_right (by decide : 1 ≤ 2) hk2
          simpa using this
        exact (by decide : 16 = 2 ^ 4).le.trans (Nat.pow_le_pow_right (by decide) h4)
      omega
    have hbar := Returns.square_barrier (returns_one_of_double_exp k) hc hc_lt hlt hy
    have heq : 2 ^ (2 ^ k) * 2 ^ (2 ^ k) = 2 ^ (2 ^ (k + 1)) := by
      rw [← pow_add, ← two_mul, Nat.mul_comm, ← pow_succ]
    rw [heq] at hbar
    omega

/-- No `y` strictly between `16` and `256` satisfies `Returns y 4`. -/
theorem not_returns_four_between_16_256 {y : ℕ} (h1 : 16 < y) (h2 : y < 256) :
    ¬ Returns y 4 := by
  intro hy
  obtain ⟨k, hk3, rfl⟩ := returns_gt_16_double_exp (by decide) (by decide) h1 hy
  have h256 : 256 ≤ 2 ^ (2 ^ k) := by
    have h8 : 8 ≤ 2 ^ k := by
      have := Nat.pow_le_pow_right (by decide : 1 ≤ 2) hk3
      simpa using this
    exact (by decide : 256 = 2 ^ 8).le.trans (Nat.pow_le_pow_right (by decide) h8)
  omega

/-- No `y` strictly between `256` and `65536` satisfies `Returns y 4`. -/
theorem not_returns_four_between_256_65536 {y : ℕ} (h1 : 256 < y) (h2 : y < 65536) :
    ¬ Returns y 4 := by
  intro hy
  have hbar := Returns.square_barrier (returns_one_of_double_exp 3) (by decide) (by decide) h1 hy
  omega

/-- In particular, `y = 512` does not satisfy `Returns 512 4`. -/
theorem not_returns_512_four : ¬ Returns 512 4 :=
  not_returns_four_between_256_65536 (by decide) (by decide)

/-- Any `y ≥ 512` satisfying `Returns y 4` must be at least `65536` and of the form `2 ^ (2 ^ k)`
with `k ≥ 4`. In particular, any instantiation of `GeminiSeedTransport.no_least_of_returns`
requires `65536 ≤ y ≤ actN (v + 1) u 8`. -/
theorem returns_four_ge_65536 {y : ℕ} (h512 : 512 ≤ y) (hy : Returns y 4) :
    65536 ≤ y ∧ ∃ k : ℕ, 4 ≤ k ∧ y = 2 ^ (2 ^ k) := by
  obtain ⟨k, hk3, rfl⟩ := returns_gt_16_double_exp (by decide) (by decide) (by omega) hy
  have hk4 : 4 ≤ k := by
    by_contra hlt
    have : k = 3 := by omega
    subst this
    omega
  have h65536 : 65536 ≤ 2 ^ (2 ^ k) := by
    have h16 : 16 ≤ 2 ^ k := by
      have := Nat.pow_le_pow_right (by decide : 1 ≤ 2) hk4
      simpa using this
    exact (by decide : 65536 = 2 ^ 16).le.trans (Nat.pow_le_pow_right (by decide) h16)
  exact ⟨h65536, k, hk4, rfl⟩

end LogicUnity.CrossRepo.GeminiMixedReturnsBarrier

#print axioms LogicUnity.CrossRepo.GeminiMixedReturnsBarrier.PowChain.toReturns
#print axioms LogicUnity.CrossRepo.GeminiMixedReturnsBarrier.pair_square_pow_act
#print axioms LogicUnity.CrossRepo.GeminiMixedReturnsBarrier.PowChain.lift
#print axioms LogicUnity.CrossRepo.GeminiMixedReturnsBarrier.returns_one_of_double_exp
#print axioms LogicUnity.CrossRepo.GeminiMixedReturnsBarrier.triple_one_double_exp
#print axioms LogicUnity.CrossRepo.GeminiMixedReturnsBarrier.Returns.square_barrier
#print axioms LogicUnity.CrossRepo.GeminiMixedReturnsBarrier.returns_one_iff
#print axioms LogicUnity.CrossRepo.GeminiMixedReturnsBarrier.triple_four_16_256
#print axioms LogicUnity.CrossRepo.GeminiMixedReturnsBarrier.returns_256_four
#print axioms LogicUnity.CrossRepo.GeminiMixedReturnsBarrier.returns_gt_16_double_exp
#print axioms LogicUnity.CrossRepo.GeminiMixedReturnsBarrier.not_returns_four_between_16_256
#print axioms LogicUnity.CrossRepo.GeminiMixedReturnsBarrier.not_returns_four_between_256_65536
#print axioms LogicUnity.CrossRepo.GeminiMixedReturnsBarrier.not_returns_512_four
#print axioms LogicUnity.CrossRepo.GeminiMixedReturnsBarrier.returns_four_ge_65536
