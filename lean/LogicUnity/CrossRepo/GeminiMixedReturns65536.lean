import LogicUnity.CrossRepo.RoadMixedLeastSix
import LogicUnity.CrossRepo.GeminiSeedTransport
import LogicUnity.CrossRepo.RealizeTapePointwiseExpand
import LogicUnity.CrossRepo.GeminiWitnessForwardFirstCase

/-!
# General `Returns`-Descent Sig-Preservation Law and Unconditional Refutation of `Returns 65536 4`

Row 11 / Row 30 (`MIXED-MINIMA`, `BLOCKED-OPUS56.md`):
Settles the open question whether `Returns 65536 4` holds (equivalently, whether
`Triple i 256 65536` is realizable for any `4 ≤ i < 256`) in the **negative**, unconditionally
in finite Laver tables (without `Leveled` or any large-cardinal hypothesis).

## General Laws
1. **`Returns.descend_preserving_sig`**: For any `Returns q c` (`q < N`) and any word `f` with
   `c ≤ sigN N f`, `sigN N f < q`, and `actN N f q < N`, iterating `Returns.cross` preserves
   `c ≤ sigN N f` at every step (since `c ≤ i₀ ≤ actN N f i₀ = sigN N (f · g)`), yielding a
   word `f'` with `sigN N f' = c`, `q ≤ actN N f' c`, and `actN N f' q ≤ actN N f q`.
2. **`triple_at_power_gt_square`**: If `q = 2 ^ n` satisfies `Returns q 1`, `Returns q c`,
   `Triple 1 c p` (`1 < c < p ≤ q`), and `∀ t, Triple c q t → q * q < t`, then for **every**
   `i` with `c ≤ i < q` and every `y`, `Triple i q y → q * q < y`.
3. **`returns_cross_gt_square`** & **`not_returns_square`**: Under the same hypotheses,
   every `y > q` with `Returns y c` satisfies `q * q < y`; in particular `¬ Returns (q * q) c`.

## Concrete Seed Specializations (`q = 256, c = 4, p = 16`)
4. **`returns_256_four`**: `Returns 256 4` (via `4 ↦ 16 ↦ 64 ↦ 128 ↦ 256`).
5. **`triple_at_256_gt_65536`** & **`not_triple_at_256_65536`**: For every `4 ≤ i < 256` and
   every `y`, `Triple i 256 y → 65536 < y`; hence `¬ Triple i 256 65536`.
6. **`returns_four_gt_65536`** & **`not_returns_65536_four`**: Every `y > 256` with
   `Returns y 4` satisfies `65536 < y`; in particular `¬ Returns 65536 4`.

**Honest scope:** Settles `¬ Returns 65536 4` and excludes `Triple i 256 65536` for all
`4 ≤ i < 256` unconditionally, pushing the `Returns y 4` lower bound for
`GeminiSeedTransport.no_least_of_returns` strictly past `65536`. Does not decide
`∃ ys, Least BOGainLimit.gainLimit ys` (Row 11 overall).
-/

namespace LogicUnity.CrossRepo.GeminiMixedReturns65536

open Proofs.III25 LogicUnity.TrackA LaverFBridge AppFiniteCriticalAction
open AppSingleLevelQiEvaluator (finite_gap)
open RealizeTapePointwise RealizeTapePointwise.Width
open RoadMixedLeastSix GeminiSeedTransport GeminiWitnessForwardFirstCase

/-! ## Section 1: `Returns`-Descent Preserving `c ≤ sigN N f` -/

private theorem le_actN_of_lt {N x : ℕ} {f : LTerm} (hx : x < N) (hfx : actN N f x < N) :
    x ≤ actN N f x := by
  rcases lt_or_ge x (sigN N f) with hlt | hge
  · rw [actN_fix hlt]
  · have hsig : sigN N f < N := hge.trans_lt hx
    have hmoves := actN_moves hsig
    have hgap := finite_gap f hge hfx
    omega

/-- **Sig-preserving `Returns`-descent (unconditional):**
Given `h : Returns q c` with `q < N` and any word `f` satisfying `c ≤ sigN N f`, `sigN N f < q`,
and `actN N f q < N`, there exists `f'` with `sigN N f' = c`, `q ≤ actN N f' c`, and
`actN N f' q ≤ actN N f q`. -/
theorem Returns.descend_preserving_sig {q c N : ℕ} (h : Returns q c) (hqN : q < N)
    (f : LTerm) (hcs : c ≤ sigN N f) (hsq : sigN N f < q) (hfq : actN N f q < N) :
    ∃ f', sigN N f' = c ∧ q ≤ actN N f' c ∧ actN N f' q ≤ actN N f q := by
  have haux : ∀ k (f : LTerm), 2 ^ N - evalL N f = k →
      c ≤ sigN N f → sigN N f < q → actN N f q < N →
      ∃ f', sigN N f' = c ∧ q ≤ actN N f' c ∧ actN N f' q ≤ actN N f q := by
    intro k
    induction k using Nat.strongRecOn with
    | ind k ih =>
      intro f hk hcs' hsq' hfq'
      rcases lt_or_ge (actN N f c) q with hfc | hfc
      · obtain ⟨i₀, j₀, hci₀, hi₀j₀, hj₀q, hfi₀, hfj₀, htr⟩ := h.cross hqN hsq' hfc
        obtain ⟨g, hgsig, _, hgj₀⟩ :=
          (triple_iff (hi₀j₀.trans (hj₀q.trans hqN)) (hj₀q.trans hqN) hqN).mp htr
        let f₁ := LTerm.dot f g
        have hsig₁ : sigN N f₁ = actN N f i₀ := by rw [sigN_app, hgsig]
        have hcs₁ : c ≤ sigN N f₁ := by
          rw [hsig₁]
          exact hci₀.trans (le_actN_of_lt (hi₀j₀.trans (hj₀q.trans hqN)) (hfi₀.trans hqN))
        have hsq₁ : sigN N f₁ < q := hsig₁ ▸ hfi₀
        have hfq₁_le : actN N f₁ q ≤ actN N f q := by
          have hm := actN_mono N f₁ hfj₀
          rwa [actN_app, hgj₀] at hm
        have hfq₁ : actN N f₁ q < N := hfq₁_le.trans_lt hfq'
        obtain ⟨fp, fb⟩ := evalL_range N f
        obtain ⟨gp, gb⟩ := evalL_range N g
        have hf_ne : evalL N f ≠ 2 ^ N :=
          mt (sigN_zero f le_rfl).mp (by omega)
        have hlt_eval : evalL N f < evalL N f₁ :=
          (value_range fp fb gp gb).2.2 (lt_of_le_of_ne fb hf_ne)
        have hfb₁ : evalL N f₁ ≤ 2 ^ N := (evalL_range N f₁).2
        have hdec : 2 ^ N - evalL N f₁ < k := by omega
        obtain ⟨f', hf's, hf'c, hf'q⟩ := ih (2 ^ N - evalL N f₁) hdec f₁ rfl hcs₁ hsq₁ hfq₁
        exact ⟨f', hf's, hf'c, hf'q.trans hfq₁_le⟩
      · have hsig_eq : sigN N f = c := by
          by_contra hne
          have hlt : c < sigN N f := lt_of_le_of_ne hcs' (Ne.symm hne)
          have hfix : actN N f c = c := actN_fix hlt
          have hcq : c < q := h.lt
          omega
        exact ⟨f, hsig_eq, hfc, le_rfl⟩
  exact haux (2 ^ N - evalL N f) f rfl hcs hsq hfq

/-! ## Section 2: General Square-Return Obstruction -/

/-- Strict square barrier for triples crossing `2 ^ n` strictly (unconditional). -/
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

/-- **General triple barrier at `q = 2 ^ n` (unconditional):**
If `Returns (2 ^ n) 1`, `Returns (2 ^ n) c`, `Triple 1 c p` (`1 < c < p ≤ 2 ^ n`), and every
`Triple c (2 ^ n) t` satisfies `2 ^ n * 2 ^ n < t`, then for **every** `i` with `c ≤ i < 2 ^ n`
and every `y`, `Triple i (2 ^ n) y` forces `2 ^ n * 2 ^ n < y`. -/
theorem triple_at_power_gt_square {n c p i y : ℕ}
    (hq : Returns (2 ^ n) 1)
    (hc1 : 1 < c) (hcp : c < p) (hpq : p ≤ 2 ^ n)
    (hret_qc : Returns (2 ^ n) c)
    (htr1 : Triple 1 c p)
    (hno : ∀ t, Triple c (2 ^ n) t → 2 ^ n * 2 ^ n < t)
    (hci : c ≤ i) (hiq : i < 2 ^ n) (htr : Triple i (2 ^ n) y) :
    2 ^ n * 2 ^ n < y := by
  by_contra hle
  have hle : y ≤ 2 ^ n * 2 ^ n := Nat.le_of_not_lt hle
  have hqy : 2 ^ n < y := by
    have := RealizeTapeGaps.triple hiq htr
    omega
  let N := 2 ^ n * 2 ^ n + 1
  have hyN : y < N := Nat.lt_succ_of_le hle
  have hqN : 2 ^ n < N := hqy.trans hyN
  have hiN : i < N := hiq.trans hqN
  obtain ⟨f, hfsig, _, hfq⟩ := (triple_iff hiN hqN hyN).mp htr
  obtain ⟨f', hf'sig, hf'c, hf'q⟩ :=
    Returns.descend_preserving_sig hret_qc hqN f (hfsig ▸ hci) (hfsig ▸ hiq) (hfq.trans_lt hyN)
  have hf'q_le : actN N f' (2 ^ n) ≤ 2 ^ n * 2 ^ n := hf'q.trans (hfq.le.trans hle)
  have hf'q_ltN : actN N f' (2 ^ n) < N := Nat.lt_succ_of_le hf'q_le
  rcases hf'c.eq_or_lt with heq | hgt
  · have hcN : c < N := (hci.trans_lt hiq).trans hqN
    have htr_c : Triple c (2 ^ n) (actN N f' (2 ^ n)) :=
      (triple_iff hcN hqN hf'q_ltN).mpr ⟨f', hf'sig, heq.symm, rfl⟩
    have := hno _ htr_c
    omega
  · have hpN : p < N := hpq.trans_lt hqN
    have hf'p_le : actN N f' p ≤ actN N f' (2 ^ n) := actN_mono N f' hpq
    have hf'p_ltN : actN N f' p < N := hf'p_le.trans_lt hf'q_ltN
    have hf'1 : actN N f' 1 = 1 := actN_fix (hf'sig.symm ▸ hc1)
    have htrans := htr1.transport hc1 hcp hpN hf'p_ltN
    rw [hf'1] at htrans
    have hbar := triple_strict_square_barrier hq (by decide : 0 < 1) (hc1.trans (hcp.trans_le hpq))
      hgt htrans
    omega

/-- **General `Returns` barrier past `q * q` (unconditional):**
Under the same hypotheses, every `y > 2 ^ n` with `Returns y c` satisfies `2 ^ n * 2 ^ n < y`. -/
theorem returns_cross_gt_square {n c p y : ℕ}
    (hq : Returns (2 ^ n) 1)
    (hc1 : 1 < c) (hcp : c < p) (hpq : p ≤ 2 ^ n)
    (hret_qc : Returns (2 ^ n) c)
    (htr1 : Triple 1 c p)
    (hno : ∀ t, Triple c (2 ^ n) t → 2 ^ n * 2 ^ n < t)
    (hy : 2 ^ n < y) (hret : Returns y c) :
    2 ^ n * 2 ^ n < y := by
  have haux : ∀ {a y : ℕ}, Returns y a → 2 ^ n < y → c ≤ a → a < 2 ^ n → 2 ^ n * 2 ^ n < y := by
    intro a y hr
    induction hr with
    | @last a =>
      intro hy' _ haq
      omega
    | @step a x y hax htr hrest ih =>
      intro hy' hca haq
      rcases lt_trichotomy x (2 ^ n) with hlt | rfl | hgt
      · exact ih hy' (hca.trans hax.le) hlt
      · exact triple_at_power_gt_square hq hc1 hcp hpq hret_qc htr1 hno hca haq htr
      · exact triple_strict_square_barrier hq (by omega) haq hgt htr
  exact haux hret hy le_rfl (hcp.trans_le hpq)

/-- **General square-return refutation (unconditional):** `¬ Returns (2 ^ n * 2 ^ n) c`. -/
theorem not_returns_square {n c p : ℕ}
    (hq : Returns (2 ^ n) 1)
    (hc1 : 1 < c) (hcp : c < p) (hpq : p ≤ 2 ^ n)
    (hret_qc : Returns (2 ^ n) c)
    (htr1 : Triple 1 c p)
    (hno : ∀ t, Triple c (2 ^ n) t → 2 ^ n * 2 ^ n < t) :
    ¬ Returns (2 ^ n * 2 ^ n) c := by
  intro hret
  have h2 : 2 ≤ 2 ^ n := hq.lt
  have hlt : 2 ^ n < 2 ^ n * 2 ^ n := by nlinarith
  exact (lt_irrefl _) (returns_cross_gt_square hq hc1 hcp hpq hret_qc htr1 hno hlt hret)

/-! ## Section 3: Concrete Seed Specializations (`q = 256, c = 4, p = 16`) -/

/-- Exact `Returns 256 1` and `Returns 256 4` (unconditional). -/
theorem returns_256_one_and_four : Returns 256 1 ∧ Returns 256 4 := by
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
  have hr256_16 : Returns 256 16 :=
    .step (by decide : 16 < 64) htr16_64
      (.step (by decide : 64 < 128) htr64_128 (returns_pow 7).upper)
  exact ⟨.step (by decide : 1 < 16) jump16 hr256_16,
    .step (by decide : 4 < 16) triple_4_16_256 hr256_16⟩

private theorem lt_two_pow_2059 : 16 < 2 ^ 2059 := by
  have h1 : 16 < 2 ^ 5 := by decide
  have h2 : 5 ≤ 2059 := by decide
  exact Nat.lt_of_lt_of_le h1 (Nat.pow_le_pow_right Nat.zero_lt_two h2)

private theorem triple_4_256_gt_65536 (t : ℕ) (htr : Triple 4 256 t) : 65536 < t := by
  have h65536 : 65536 = 2 ^ 16 := by decide
  have hbig : 65536 < 2 ^ (2 ^ 2059) := by
    rw [h65536]
    exact Nat.pow_lt_pow_right Nat.one_lt_two lt_two_pow_2059
  exact hbig.trans_le (four_far_ge le_rfl htr)

/-- For **every** `i` with `4 ≤ i < 256` and every `y`, `Triple i 256 y` forces `65536 < y`. -/
theorem triple_at_256_gt_65536 {i y : ℕ} (h4i : 4 ≤ i) (hi256 : i < 256)
    (htr : Triple i 256 y) : 65536 < y :=
  triple_at_power_gt_square (n := 8) (c := 4) (p := 16)
    returns_256_one_and_four.1 (by decide) (by decide) (by decide)
    returns_256_one_and_four.2 (square_jump ⟨2, rfl⟩ returns_four)
    triple_4_256_gt_65536 h4i hi256 htr

/-- No `4 ≤ i < 256` realizes `Triple i 256 65536`. -/
theorem not_triple_at_256_65536 {i : ℕ} (h4i : 4 ≤ i) (hi256 : i < 256) :
    ¬ Triple i 256 65536 :=
  fun h => (lt_irrefl 65536) (triple_at_256_gt_65536 h4i hi256 h)

/-- Every `y > 256` with `Returns y 4` satisfies `65536 < y` (unconditional). -/
theorem returns_four_gt_65536 {y : ℕ} (hy : 256 < y) (hret : Returns y 4) : 65536 < y :=
  returns_cross_gt_square (n := 8) (c := 4) (p := 16)
    returns_256_one_and_four.1 (by decide) (by decide) (by decide)
    returns_256_one_and_four.2 (square_jump ⟨2, rfl⟩ returns_four)
    triple_4_256_gt_65536 hy hret

/-- **Refutation of `Returns 65536 4` (unconditional, no `Leveled`).** -/
theorem not_returns_65536_four : ¬ Returns 65536 4 :=
  not_returns_square (n := 8) (c := 4) (p := 16)
    returns_256_one_and_four.1 (by decide) (by decide) (by decide)
    returns_256_one_and_four.2 (square_jump ⟨2, rfl⟩ returns_four)
    triple_4_256_gt_65536

end LogicUnity.CrossRepo.GeminiMixedReturns65536

#print axioms LogicUnity.CrossRepo.GeminiMixedReturns65536.Returns.descend_preserving_sig
#print axioms LogicUnity.CrossRepo.GeminiMixedReturns65536.triple_strict_square_barrier
#print axioms LogicUnity.CrossRepo.GeminiMixedReturns65536.triple_at_power_gt_square
#print axioms LogicUnity.CrossRepo.GeminiMixedReturns65536.returns_cross_gt_square
#print axioms LogicUnity.CrossRepo.GeminiMixedReturns65536.not_returns_square
#print axioms LogicUnity.CrossRepo.GeminiMixedReturns65536.returns_256_one_and_four
#print axioms LogicUnity.CrossRepo.GeminiMixedReturns65536.triple_at_256_gt_65536
#print axioms LogicUnity.CrossRepo.GeminiMixedReturns65536.not_triple_at_256_65536
#print axioms LogicUnity.CrossRepo.GeminiMixedReturns65536.returns_four_gt_65536
#print axioms LogicUnity.CrossRepo.GeminiMixedReturns65536.not_returns_65536_four
