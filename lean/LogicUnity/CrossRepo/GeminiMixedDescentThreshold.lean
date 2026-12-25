import LogicUnity.CrossRepo.RoadMixedSeedCriterion
import LogicUnity.CrossRepo.GeminiSeedTransport
import LogicUnity.CrossRepo.RealizeTapePointwiseExpand
import LogicUnity.CrossRepo.RoadStem256

/-!
# Exact square-crossing law for `Returns` and sharp `b = 16` threshold on `Returns`-descent

Row 11 / Row 30 (`MIXED-MINIMA`, `BLOCKED-OPUS56.md`):
`GeminiSeedTransport.no_least_of_returns` refutes a pointwise-least admitted chart for the seed
`BOGainLimit.gainLimit` under `Leveled` given a witness `u` of `Triple 4 256 v`, a word `h` with
`h(0) = 4`, `h(4) = 8`, `h(m) ≤ 256` (`m > 8`), and a `y` with `Returns y 4` and
`512 ≤ y ≤ actN (v + 1) u 8`. Since `Returns y 4` fails for all `256 < y < 65536`, any
instantiation requires `65536 ≤ y ≤ actN (v + 1) u 8`.

This module proves unconditionally (without `Leveled` or any large-cardinal hypothesis):

1. **Exact square-crossing law for `Returns` (`triple_strict_square_barrier`,
   `Returns.square_exact_crossing`):**
   For any `q = 2 ^ n` with `Returns q 1` and any `0 < c < q`:
   - Any `Triple i j y` with `0 < i < q < j` satisfies the strict inequality `q * q < y`.
   - Consequently, any chain witnessing `Returns (q * q) c` must cross `q` at `q` itself:
     `∃ i, c ≤ i ∧ i < q ∧ Triple i q (q * q)`.
   - Specializing to `q = 256, c = 4` (with `four_far_256` ruling out `i = 4`):
     `Returns 65536 4 → ∃ i, 4 < i ∧ i < 256 ∧ Triple i 256 65536`.
   - Specializing to `q = 4, c = 2` (with `RoadStem256.stem_least` ruling out `i = 2`):
     `Returns 16 2 → Triple 3 4 16`.
2. **Sharp `b = 16` threshold on `Returns`-descent for the seed (`triple_witness_act_ge_sq`,
   `triple_seed_act_16_ge_65536`, `word_0_c_ge_q_act_ge_sq`, `no_descent_word_ge_q`,
   `no_descent_word_ge_16`):**
   - **Positive side:** For every witness `u` of `Triple 4 256 z` (`256 < z`), we have
     `512 ≤ actN (z + 1) u 8` and `65536 ≤ actN (z + 1) u 16` unconditionally (via transporting
     `Triple 0 4 8` and `Triple 1 4 16` by `u` and applying `Slide.square` at `256`).
   - **Negative side (general law):** For any `q = 2 ^ n` with `Returns q 1`, any `0 < c < q`,
     any `b ≥ q`, and any word `h` with `actN N h 0 = c` and `actN N h c = b`, if
     `q * q < N` then `q * q ≤ actN N h b` (when `actN N h b < N`) and `q * q < actN N h m`
     for every `m > b`.
   - **Seed specialization:** For `b ≥ 16` and `256 < N`, no word `h` with `actN N h 0 = 4`
     and `actN N h 4 = b` can satisfy `actN N h m ≤ 256` for any `m > b`. Thus the
     `65536 ≤ actN (v + 1) u 8` obstacle in `GeminiSeedTransport.no_least_of_returns` cannot
     be bypassed by raising `h(4)` to `b ≥ 16`.

**Honest scope:** This module does **not** decide `∃ ys, Least BOGainLimit.gainLimit ys`, does not
decide whether `Returns 65536 4` holds, and does not compute any open critical value (`v, w, x, y, z`).
-/

namespace LogicUnity.CrossRepo.GeminiMixedDescentThreshold

open LogicUnity.TrackA LaverFBridge AppFiniteCriticalAction
open RealizeTapePointwise RealizeTapePointwise.Width
open RoadMixedLeastSix GeminiSeedTransport

/-! ## Helper: `Returns 256 1` (unconditional) -/

/-- Exact action of `pairWord 1 16` on `1, 2, 4, 8, 16` at level `257`, yielding `Returns 256 1`. -/
theorem returns_256_one : Returns 256 1 := by
  have hr16 : Returns 16 1 := returns_sixteen (square_jump ⟨2, rfl⟩ returns_four)
  have hsq := Width.pair_square (q := 16) ⟨4, rfl⟩ hr16
  set f := pairWord 1 16
  set N := Width.level 16
  have hs : sigN N f = 1 := hsq.1
  have h1 : actN N f 1 = 16 := hsq.2.1
  have h16 : actN N f 16 = 256 := hsq.2.2
  have h0 : actN N f 0 = 0 := actN_fix (by rw [hs]; decide)
  have hstep : ∀ j < 4, 2 * actN N f (2 ^ j) ≤ actN N f (2 ^ (j + 1)) := by
    intro j hj
    have hpow : 2 ^ (j + 1) ≤ 16 := by
      have := Nat.pow_le_pow_right (by decide : 1 ≤ 2) hj
      simpa using this
    have hact_lt : actN N f (2 ^ (j + 1)) < N :=
      (actN_mono N f hpow).trans_lt (h16.trans_lt (by decide : 256 < N))
    have hltN : 2 ^ (j + 1) < N := hpow.trans_lt (by decide : 16 < N)
    have htr := (jump_pow j).transport (Nat.two_pow_pos j)
      (Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self j)) hltN hact_lt
    rw [h0] at htr
    have hpos : 0 < actN N f (2 ^ j) := by
      have := actN_mono N f (Nat.one_le_two_pow (n := j))
      rw [h1] at this
      omega
    have hgap := RealizeTapeGaps.triple hpos htr
    omega
  have s0 := hstep 0 (by decide)
  have s1 := hstep 1 (by decide)
  have s2 := hstep 2 (by decide)
  have s3 := hstep 3 (by decide)
  have hN257 : N = 257 := rfl
  rw [hN257] at s0 s1 s2 s3 h1 h16
  norm_num at s0 s1 s2 s3
  rw [h1] at s0
  rw [h16] at s3
  have h4 : actN N f 4 = 64 := by rw [hN257]; omega
  have h8 : actN N f 8 = 128 := by rw [hN257]; omega
  rw [← hN257] at h1 h16
  have ht1 : Triple 1 4 16 := square_jump ⟨2, rfl⟩ returns_four
  have ht2 : Triple 4 8 16 := Four.jump.square
  have htr16_64 : Triple 16 64 256 := by
    have t := ht1.transport (by decide) (by decide) (by decide : 16 < N)
      (by rw [h16]; decide)
    rwa [h1, h4, h16] at t
  have htr64_128 : Triple 64 128 256 := by
    have t := ht2.transport (by decide) (by decide) (by decide : 16 < N)
      (by rw [h16]; decide)
    rwa [h4, h8, h16] at t
  have hr256_128 : Returns 256 128 := (returns_pow 7).upper
  exact .step (by decide : 1 < 16) jump16
    (.step (by decide : 16 < 64) htr16_64
      (.step (by decide : 64 < 128) htr64_128 hr256_128))

/-! ## Section 1: Exact square-crossing law for `Returns` -/

/-- **Strict square barrier for triples crossing `2 ^ n` strictly:**
if `Returns (2 ^ n) 1` and `0 < i < 2 ^ n < j`, then `Triple i j y` forces `2 ^ n * 2 ^ n < y`. -/
theorem triple_strict_square_barrier {n i j y : ℕ} (hq : Returns (2 ^ n) 1)
    (hi0 : 0 < i) (hiq : i < 2 ^ n) (hqj : 2 ^ n < j) (htr : Triple i j y) :
    2 ^ n * 2 ^ n < y := by
  have hij : i < j := hiq.trans hqj
  have hjy : j < y := by
    have := RealizeTapeGaps.triple hij htr
    omega
  let N := y + 1
  have hyN : y < N := Nat.lt_succ_self y
  have hjN : j < N := hjy.trans hyN
  have hiN : i < N := hij.trans hjN
  obtain ⟨w, hw_sig, _, hw_j⟩ := (triple_iff hiN hjN hyN).mp htr
  have hw0 : actN N w 0 = 0 := actN_fix (by omega)
  have hwq_lt : actN N w (2 ^ n) < y := by
    have hle : actN N w (2 ^ n) < N := (actN_mono N w hqj.le).trans_lt (hw_j.trans_lt hyN)
    have hst := actN_strict_active hqj hle
    rwa [hw_j] at hst
  have hsq := (Slide.zero (2 ^ n)).square hq w
    (by rw [Nat.zero_add, hw_sig]; exact hiq)
    (by rw [Nat.zero_add, hw0]; exact Nat.two_pow_pos n)
    (by rw [Nat.zero_add]; exact hwq_lt.trans hyN)
  rw [Nat.zero_add, Nat.zero_add] at hsq
  exact hsq.trans_lt hwq_lt

/-- **Exact square-crossing theorem (unconditional):**
if `Returns (2 ^ n) 1` and `0 < c < 2 ^ n`, then any return chain `Returns (2 ^ n * 2 ^ n) c`
must cross `2 ^ n` at `2 ^ n` itself (`∃ i, c ≤ i ∧ i < 2 ^ n ∧ Triple i (2 ^ n) (2 ^ n * 2 ^ n)`). -/
theorem Returns.square_exact_crossing {n c : ℕ} (hq : Returns (2 ^ n) 1)
    (hc0 : 0 < c) (hcq : c < 2 ^ n) (hret : Returns (2 ^ n * 2 ^ n) c) :
    ∃ i, c ≤ i ∧ i < 2 ^ n ∧ Triple i (2 ^ n) (2 ^ n * 2 ^ n) := by
  have haux : ∀ {y c : ℕ}, Returns y c → y = 2 ^ n * 2 ^ n → 0 < c → c < 2 ^ n →
      ∃ i, c ≤ i ∧ i < 2 ^ n ∧ Triple i (2 ^ n) (2 ^ n * 2 ^ n) := by
    intro y c hr
    induction hr with
    | @last c =>
      intro hy _ hcq'
      have h2 : 2 ≤ 2 ^ n := hq.lt
      nlinarith
    | @step c x y hcx htr hrest ih =>
      intro hy hc0' hcq'
      subst hy
      rcases lt_trichotomy x (2 ^ n) with hx | rfl | hx
      · obtain ⟨i, hxi, hiq, hti⟩ := ih rfl (hc0'.trans hcx) hx
        exact ⟨i, hcx.le.trans hxi, hiq, hti⟩
      · exact ⟨c, le_rfl, hcq', htr⟩
      · exact absurd (triple_strict_square_barrier hq hc0' hcq' hx htr) (lt_irrefl _)
  exact haux hret rfl hc0 hcq

/-- `Returns 65536 4` requires a triple `Triple i 256 65536` with `4 < i < 256`
(`i = 4` is excluded by `four_far_256`). -/
theorem returns_65536_four_requires_triple_at_256 (h : Returns 65536 4) :
    ∃ i, 4 < i ∧ i < 256 ∧ Triple i 256 65536 := by
  obtain ⟨i, h4i, hi256, htr⟩ :=
    Returns.square_exact_crossing (n := 8) (c := 4) returns_256_one (by decide) (by decide) h
  rcases h4i.eq_or_lt with rfl | hgt
  · exfalso
    have hfar : 2 ^ (2 ^ 2059) ≤ 65536 := four_far_ge le_rfl htr
    have hbig : 65536 < 2 ^ (2 ^ 2059) := by
      have h16 : 16 < 2 ^ 2059 := by
        have h1 : 16 < 2 ^ 5 := by decide
        exact h1.trans_le (Nat.pow_le_pow_right Nat.one_lt_two.le (by decide : 5 ≤ 2059))
      have h65536 : 65536 = 2 ^ 16 := by decide
      rw [h65536]
      exact Nat.pow_lt_pow_right Nat.one_lt_two h16
    exact absurd hfar (not_le.mpr hbig)
  · exact ⟨i, hgt, hi256, htr⟩

/-- `Triple 2 4 t` forces `256 ≤ t` (unconditional, from `RoadStem256.stem_least`). -/
theorem triple_two_four_ge_256 {t : ℕ} (htr : Triple 2 4 t) : 256 ≤ t := by
  have h4t : 4 < t := by
    have := RealizeTapeGaps.triple (by decide : 2 < 4) htr
    omega
  let N := t + 9
  obtain ⟨v, sv, v2, v4⟩ := (triple_iff (N := N) (by omega) (by omega) (by omega)).mp htr
  obtain ⟨W, W0, p0, p1, p2⟩ := RoadMixedSeedCriterion.pull (by omega : 9 ≤ N) (by decide) sv v2
  rw [v4] at p2
  have st := RoadStem256.stem_least.1
  have hle : List.Forall₂ (· ≤ ·) [0, 1, 2, 4, 256] [0, 1, 2, 4, t] := by
    refine RoadStem256.stem_least.2 [0, 1, 2, 4, t] ?_
    refine ⟨st.valid, rfl, by simp; omega, ?_⟩
    intro r m
    have hstem : BOPath.Above.Product.stem =
        [([0, 1, 2], 1), ([0, 1, 2, 3], 1), ([0, 1, 2, 3, 4], 2)] := by decide
    rw [hstem] at m
    simp only [List.mem_cons, List.not_mem_nil, or_false] at m
    rcases m with rfl | rfl | rfl
    · exact st.rows ([0, 1, 2], 1) (by decide)
    · exact st.rows ([0, 1, 2, 3], 1) (by decide)
    · refine (RealizeFiniteOrbits.witness_at (N := N)
        (by simp [RealizeTapeRecognition.read]; omega) _).mpr
        ⟨W, ⟨by simp [RealizeTapeRecognition.read], W0⟩, ?_⟩
      intro i l
      simp only [List.map, List.length_cons, List.length_nil] at l
      rcases show i = 0 ∨ i = 1 ∨ i = 2 by omega with rfl | rfl | rfl
      · exact p0
      · exact p1
      · exact p2
  simp only [List.forall₂_cons] at hle
  exact hle.2.2.2.2.1

/-- `Returns 16 2` requires `Triple 3 4 16` (`i = 2` is excluded by `triple_two_four_ge_256`). -/
theorem returns_16_two_requires_triple_3_4_16 (h : Returns 16 2) : Triple 3 4 16 := by
  obtain ⟨i, h2i, hi4, htr⟩ :=
    Returns.square_exact_crossing (n := 2) (c := 2) returns_four (by decide) (by decide) h
  rcases show i = 2 ∨ i = 3 by omega with rfl | rfl
  · exact absurd (triple_two_four_ge_256 htr) (by decide)
  · exact htr

/-! ## Section 2: Sharp `b = 16` threshold on `Returns`-descent for the seed -/

/-- **General lower bound on intermediate images of a `Triple c e z` witness (positive side):**
if `e = 2 ^ n`, `Returns e 1`, `1 < c < e`, `q < e`, and `Triple 1 c q`, then any witness `u`
of `Triple c e z` (`e < z`) satisfies `e * e ≤ actN (z + 1) u q`. -/
theorem triple_witness_act_ge_sq {n c e q z : ℕ} {u : LTerm}
    (he : e = 2 ^ n) (hret_e : Returns e 1) (hc1 : 1 < c) (hce : c < e)
    (hqe : q < e) (hz : e < z) (htr1 : Triple 1 c q)
    (su : sigN (z + 1) u = c) (uc : actN (z + 1) u c = e) (ue : actN (z + 1) u e = z) :
    e * e ≤ actN (z + 1) u q := by
  let N := z + 1
  have hzN : z < N := Nat.lt_succ_self z
  have hu1 : actN N u 1 = 1 := actN_fix (by rw [su]; exact hc1)
  have huq_lt : actN N u q < z := by
    have hle : actN N u q < N := (actN_mono N u hqe.le).trans_lt (ue.trans_lt hzN)
    have hst := actN_strict_active hqe hle
    rwa [ue] at hst
  have hcq : c < q := by
    have := RealizeTapeGaps.triple hc1 htr1
    omega
  have htr_img : Triple 1 e (actN N u q) := by
    have t := htr1.transport hc1 hcq (hqe.trans (hz.trans hzN)) (huq_lt.trans hzN)
    rwa [hu1, uc] at t
  have he_lt_uq : e < actN N u q := by
    have := RealizeTapeGaps.triple (hc1.trans hce) htr_img
    omega
  obtain ⟨w, sw, _, we⟩ :=
    (triple_iff (N := N) (by omega) (hz.trans hzN) (huq_lt.trans hzN)).mp htr_img
  have hw0 : actN N w 0 = 0 := actN_fix (by omega)
  subst he
  have hsq := (Slide.zero (2 ^ n)).square hret_e w
    (by rw [Nat.zero_add, sw]; exact hret_e.lt)
    (by rw [Nat.zero_add, hw0]; exact Nat.two_pow_pos n)
    (by rw [Nat.zero_add, we]; exact huq_lt.trans hzN)
  rw [Nat.zero_add, Nat.zero_add, we] at hsq
  exact hsq

/-- For every witness `u` of `Triple 4 256 z` (`256 < z`), `512 ≤ actN (z + 1) u 8`. -/
theorem triple_seed_act_8_ge_512 {z : ℕ} {u : LTerm}
    (hz : 256 < z) (su : sigN (z + 1) u = 4) (u4 : actN (z + 1) u 4 = 256)
    (u256 : actN (z + 1) u 256 = z) :
    512 ≤ actN (z + 1) u 8 := by
  let N := z + 1
  have hzN : z < N := Nat.lt_succ_self z
  have hu0 : actN N u 0 = 0 := actN_fix (by rw [su]; decide)
  have hu8_lt : actN N u 8 < N :=
    (actN_mono N u (by decide : 8 ≤ 256)).trans_lt (u256.trans_lt hzN)
  have htr : Triple 0 256 (actN N u 8) := by
    have t := triple_zero_four_eight.transport (by decide) (by decide) (by omega : 8 < N) hu8_lt
    rwa [hu0, u4] at t
  have hgap := RealizeTapeGaps.triple (by decide : 0 < 256) htr
  dsimp only [N] at hgap
  omega

/-- **Positive side at `b = 16`:** for every witness `u` of `Triple 4 256 z` (`256 < z`),
`65536 ≤ actN (z + 1) u 16` unconditionally (without `Leveled`). -/
theorem triple_seed_act_16_ge_65536 {z : ℕ} {u : LTerm}
    (hz : 256 < z) (su : sigN (z + 1) u = 4) (u4 : actN (z + 1) u 4 = 256)
    (u256 : actN (z + 1) u 256 = z) :
    65536 ≤ actN (z + 1) u 16 := by
  have h := triple_witness_act_ge_sq (n := 8) (e := 256) (by decide) returns_256_one
    (by decide) (by decide) (by decide) hz (square_jump ⟨2, rfl⟩ returns_four) su u4 u256
  exact h

/-- **Negative side (general law):** for any `q = 2 ^ n` with `Returns q 1`, any `0 < c < q`,
any `b ≥ q`, and any word `h` with `actN N h 0 = c`, `actN N h c = b`, and `actN N h b < N`,
we have `q * q ≤ actN N h b`. -/
theorem word_0_c_ge_q_act_ge_sq {N n c b : ℕ} {h : LTerm}
    (hq : Returns (2 ^ n) 1) (hc0 : 0 < c) (hcq : c < 2 ^ n) (hqb : 2 ^ n ≤ b)
    (h0 : actN N h 0 = c) (hc : actN N h c = b) (hbN : actN N h b < N) :
    2 ^ n * 2 ^ n ≤ actN N h b := by
  have sh : sigN N h = 0 := by
    by_contra hne
    have hfix := actN_fix (N := N) (a := h) (Nat.pos_of_ne_zero hne)
    omega
  let f := LTerm.dot h h
  have sf : sigN N f = c := by rw [sigN_app, sh, h0]
  have f0 : actN N f 0 = 0 := actN_fix (by rw [sf]; exact hc0)
  have fb : actN N f b = actN N h b := by
    have i := actN_app N h h c
    rwa [hc] at i
  have fq_le : actN N f (2 ^ n) ≤ actN N h b :=
    (actN_mono N f hqb).trans_eq fb
  have hsq := (Slide.zero (2 ^ n)).square hq f
    (by rw [Nat.zero_add, sf]; exact hcq)
    (by rw [Nat.zero_add, f0]; exact Nat.two_pow_pos n)
    (by rw [Nat.zero_add]; exact fq_le.trans_lt hbN)
  rw [Nat.zero_add, Nat.zero_add] at hsq
  exact hsq.trans fq_le

/-- **General impossibility of descent words with `b ≥ 2 ^ n`:**
under the hypotheses of `word_0_c_ge_q_act_ge_sq` and `2 ^ n * 2 ^ n < N`, every `m > b`
satisfies `2 ^ n * 2 ^ n < actN N h m`. -/
theorem no_descent_word_ge_q {N n c b m : ℕ} {h : LTerm}
    (hq : Returns (2 ^ n) 1) (hc0 : 0 < c) (hcq : c < 2 ^ n) (hqb : 2 ^ n ≤ b)
    (hN : 2 ^ n * 2 ^ n < N) (h0 : actN N h 0 = c) (hc : actN N h c = b) (hbm : b < m) :
    2 ^ n * 2 ^ n < actN N h m := by
  rcases lt_or_ge (actN N h m) N with hmN | hmN
  · have hbN : actN N h b < N := (actN_mono N h hbm.le).trans_lt hmN
    have hlt : actN N h b < actN N h m := actN_strict_active hbm hbN
    exact (word_0_c_ge_q_act_ge_sq hq hc0 hcq hqb h0 hc hbN).trans_lt hlt
  · exact hN.trans_le hmN

/-- **Sharp `b = 16` barrier for `GeminiSeedTransport.no_least_of_returns`:**
for `256 < N` and any `b ≥ 16`, no word `h` with `actN N h 0 = 4` and `actN N h 4 = b`
can satisfy `actN N h m ≤ 256` for any `m > b`. -/
theorem no_descent_word_ge_16 {N b m : ℕ} {h : LTerm}
    (hN : 256 < N) (hb : 16 ≤ b)
    (h0 : actN N h 0 = 4) (h4 : actN N h 4 = b) (hbm : b < m) :
    ¬ actN N h m ≤ 256 := by
  have hr16 : Returns 16 1 := returns_sixteen (square_jump ⟨2, rfl⟩ returns_four)
  have hgt := no_descent_word_ge_q (n := 4) hr16 (by decide) (by decide) hb hN h0 h4 hbm
  omega

end LogicUnity.CrossRepo.GeminiMixedDescentThreshold

#print axioms LogicUnity.CrossRepo.GeminiMixedDescentThreshold.returns_256_one
#print axioms LogicUnity.CrossRepo.GeminiMixedDescentThreshold.triple_strict_square_barrier
#print axioms LogicUnity.CrossRepo.GeminiMixedDescentThreshold.Returns.square_exact_crossing
#print axioms LogicUnity.CrossRepo.GeminiMixedDescentThreshold.returns_65536_four_requires_triple_at_256
#print axioms LogicUnity.CrossRepo.GeminiMixedDescentThreshold.triple_two_four_ge_256
#print axioms LogicUnity.CrossRepo.GeminiMixedDescentThreshold.returns_16_two_requires_triple_3_4_16
#print axioms LogicUnity.CrossRepo.GeminiMixedDescentThreshold.triple_witness_act_ge_sq
#print axioms LogicUnity.CrossRepo.GeminiMixedDescentThreshold.triple_seed_act_8_ge_512
#print axioms LogicUnity.CrossRepo.GeminiMixedDescentThreshold.triple_seed_act_16_ge_65536
#print axioms LogicUnity.CrossRepo.GeminiMixedDescentThreshold.word_0_c_ge_q_act_ge_sq
#print axioms LogicUnity.CrossRepo.GeminiMixedDescentThreshold.no_descent_word_ge_q
#print axioms LogicUnity.CrossRepo.GeminiMixedDescentThreshold.no_descent_word_ge_16
