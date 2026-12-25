import LogicUnity.CrossRepo.RealizeTapePointwiseExpand
import LogicUnity.CrossRepo.RoadStem256
import LogicUnity.CrossRepo.RoadMixedLeastSix

/-!
# Strict-Step Square-Return Barrier and Unconditional Refutation of `Returns 65536 2` and `Returns 65536 3`

Row 11 / Row 30 (`MIXED-MINIMA`, `BLOCKED-OPUS56.md`, `ROW-11-LEAST-COPIES.md`).

## General Laws (Unconditional, no `Leveled` or `I3`)
1. **`triple_gt_square_of_step`**: If `Returns (2 ^ n) 1`, `1 < c < p < 2 ^ n`, and
   `Triple 1 c p`, then every `Triple c (2 ^ n) y` satisfies `2 ^ n * 2 ^ n < y`.
   (Transporting `Triple 1 c p` by the witness of `Triple c (2 ^ n) y` yields
   `Triple 1 (2 ^ n) (f p)` with `f p < f (2 ^ n) = y`, and `(Slide.zero (2 ^ n)).square`
   forces `2 ^ n * 2 ^ n ≤ f p < y`.)
2. **`triple_at_power_gt_square_of_step`**, **`returns_cross_gt_square_of_step`**,
   **`not_returns_square_of_step`**: Combining (1) with sig-preserving `Returns`-descent
   (`Returns.descend_preserving_sig`) eliminates the external `hno` lower-bound hypothesis
   whenever `p < 2 ^ n`: if `Returns (2 ^ n) 1`, `Returns (2 ^ n) c`, `1 < c < p < 2 ^ n`,
   and `Triple 1 c p`, then:
   - for all `c ≤ i < 2 ^ n` and all `y`, `Triple i (2 ^ n) y → 2 ^ n * 2 ^ n < y`;
   - for all `y > 2 ^ n`, `Returns y c → 2 ^ n * 2 ^ n < y`;
   - `¬ Returns (2 ^ n * 2 ^ n) c`.
3. **Tower laws (`triple_gt_square_of_tower`, `not_returns_square_of_tower`)**:
   Whenever `1 ≤ k`, `2 * k < n`, `Returns (2 ^ k) 1`, and `Returns (2 ^ n) 1`,
   `Triple (2 ^ k) (2 ^ n) y → 2 ^ n * 2 ^ n < y`; if also `Returns (2 ^ n) (2 ^ k)`,
   then `¬ Returns (2 ^ n * 2 ^ n) (2 ^ k)`.

## Concrete Specializations
4. **`triple_two_16_gt_256`**: `Triple 2 16 y → 256 < y`.
5. **`triple_at_256_ge_two_gt_65536`** & **`not_triple_at_256_ge_two_65536`**:
   For every `2 ≤ i < 256` and every `y`, `Triple i 256 y → 65536 < y`; hence
   `¬ Triple i 256 65536` (extending `4 ≤ i < 256` down to `i = 2, 3` without `four_far`).
6. **`returns_ge_two_gt_65536`**, **`not_returns_65536_two`**,
   **`not_returns_65536_three`**, **`not_returns_65536_four`**.
7. **`returns_two_le_65536_iff`**: For all `y ≤ 65536`, `Returns y 2 ↔ y = 3 ∨ y = 4 ∨ y = 256`.
-/

namespace LogicUnity.CrossRepo.GeminiMixedReturnsTwoBarrier

open Proofs.III25 LogicUnity.TrackA LaverFBridge AppFiniteCriticalAction
open AppSingleLevelQiEvaluator (finite_gap)
open RealizeTapePointwise RealizeTapePointwise.Width
open RoadStem256 RoadMixedMinima

/-! ## Section 1: Sig-Preserving `Returns`-Descent -/

private theorem le_actN_of_lt {N x : ℕ} {f : LTerm} (hx : x < N) (hfx : actN N f x < N) :
    x ≤ actN N f x := by
  rcases lt_or_ge x (sigN N f) with hlt | hge
  · rw [actN_fix hlt]
  · have hsig : sigN N f < N := hge.trans_lt hx
    have hmoves := actN_moves hsig
    have hgap := finite_gap f hge hfx
    omega

/-- **Sig-preserving `Returns`-descent (unconditional):**
given `h : Returns q c` with `q < N` and any word `f` satisfying `c ≤ sigN N f`, `sigN N f < q`,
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

/-! ## Section 2: General Strict-Step Square Barrier -/

/-- Strict square barrier for a `Triple` crossing `2 ^ n` strictly (unconditional). -/
theorem triple_strict_square_barrier {n i j y : ℕ} (hq : Returns (2 ^ n) 1)
    (hi0 : 0 < i) (hiq : i < 2 ^ n) (hqj : 2 ^ n < j) (htr : Triple i j y) :
    2 ^ n * 2 ^ n < y := by
  have hjy : j < y := by
    have := RealizeTapeGaps.triple (hiq.trans hqj) htr
    omega
  let N := y + 1
  have hyN : y < N := Nat.lt_succ_self y
  have hjN : j < N := hjy.trans hyN
  have hiN : i < N := (hiq.trans hqj).trans hjN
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

/-- **General strict-step square barrier (unconditional):**
if `Returns (2 ^ n) 1`, `1 < c < p < 2 ^ n`, and `Triple 1 c p`, then every
`Triple c (2 ^ n) y` satisfies `2 ^ n * 2 ^ n < y`. -/
theorem triple_gt_square_of_step {n c p y : ℕ}
    (hq : Returns (2 ^ n) 1)
    (hc1 : 1 < c) (hcp : c < p) (hpq : p < 2 ^ n)
    (htr1 : Triple 1 c p) (htr : Triple c (2 ^ n) y) :
    2 ^ n * 2 ^ n < y := by
  have hcq : c < 2 ^ n := hcp.trans hpq
  have hqy : 2 ^ n < y := by
    have := RealizeTapeGaps.triple hcq htr
    omega
  let N := y + 1
  have hyN : y < N := Nat.lt_succ_self y
  have hqN : 2 ^ n < N := hqy.trans hyN
  have hcN : c < N := hcq.trans hqN
  have hpN : p < N := hpq.trans hqN
  obtain ⟨f, hfsig, hfc, hfq⟩ := (triple_iff hcN hqN hyN).mp htr
  have hfp_lt_y : actN N f p < y := by
    have hle : actN N f p < N := (actN_mono N f hpq.le).trans_lt (hfq.trans_lt hyN)
    have hst := actN_strict_active hpq hle
    rwa [hfq] at hst
  have hf1 : actN N f 1 = 1 := actN_fix (hfsig.symm ▸ hc1)
  have htrans := htr1.transport hc1 hcp hpN (hfp_lt_y.trans hyN)
  rw [hf1, hfc] at htrans
  obtain ⟨w, hwsig, _, hwq⟩ :=
    (triple_iff (by omega : 1 < N) hqN (hfp_lt_y.trans hyN)).mp htrans
  have hw0 : actN N w 0 = 0 := actN_fix (by rw [hwsig]; decide)
  have hsq := (Slide.zero (2 ^ n)).square hq w
    (by rw [Nat.zero_add, hwsig]; exact hc1.trans hcq)
    (by rw [Nat.zero_add, hw0]; exact Nat.two_pow_pos n)
    (by rw [Nat.zero_add, hwq]; exact hfp_lt_y.trans hyN)
  rw [Nat.zero_add, Nat.zero_add, hwq] at hsq
  exact hsq.trans_lt hfp_lt_y

/-- **General interval triple barrier at `2 ^ n` (unconditional, no external `hno`):**
if `Returns (2 ^ n) 1`, `Returns (2 ^ n) c`, `1 < c < p < 2 ^ n`, and `Triple 1 c p`,
then for every `i` with `c ≤ i < 2 ^ n` and every `y`, `Triple i (2 ^ n) y → 2 ^ n * 2 ^ n < y`. -/
theorem triple_at_power_gt_square_of_step {n c p i y : ℕ}
    (hq : Returns (2 ^ n) 1)
    (hc1 : 1 < c) (hcp : c < p) (hpq : p < 2 ^ n)
    (hret_qc : Returns (2 ^ n) c)
    (htr1 : Triple 1 c p)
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
    have := triple_gt_square_of_step hq hc1 hcp hpq htr1 htr_c
    omega
  · have hpN : p < N := hpq.trans hqN
    have hf'p_le : actN N f' p ≤ actN N f' (2 ^ n) := actN_mono N f' hpq.le
    have hf'p_ltN : actN N f' p < N := hf'p_le.trans_lt hf'q_ltN
    have hf'1 : actN N f' 1 = 1 := actN_fix (hf'sig.symm ▸ hc1)
    have htrans := htr1.transport hc1 hcp hpN hf'p_ltN
    rw [hf'1] at htrans
    have hbar := triple_strict_square_barrier hq (by decide : 0 < 1)
      (hc1.trans (hcp.trans hpq)) hgt htrans
    omega

/-- **General `Returns` barrier past `2 ^ n * 2 ^ n` (unconditional, no external `hno`):**
for any `a` with `c ≤ a < 2 ^ n` and `y > 2 ^ n`, `Returns y a → 2 ^ n * 2 ^ n < y`. -/
theorem returns_cross_gt_square_of_step {n c p a y : ℕ}
    (hq : Returns (2 ^ n) 1)
    (hc1 : 1 < c) (hcp : c < p) (hpq : p < 2 ^ n)
    (hret_qc : Returns (2 ^ n) c)
    (htr1 : Triple 1 c p)
    (hca : c ≤ a) (haq : a < 2 ^ n)
    (hy : 2 ^ n < y) (hret : Returns y a) :
    2 ^ n * 2 ^ n < y := by
  induction hret with
  | last => omega
  | @step a x y hax htr _ ih =>
    rcases lt_trichotomy x (2 ^ n) with hlt | rfl | hgt
    · exact ih (hca.trans hax.le) hlt hy
    · exact triple_at_power_gt_square_of_step hq hc1 hcp hpq hret_qc htr1 hca haq htr
    · exact triple_strict_square_barrier hq (by omega) haq hgt htr

/-- **General square-return refutation (unconditional):**
`¬ Returns (2 ^ n * 2 ^ n) a` for every `c ≤ a < 2 ^ n`. -/
theorem not_returns_square_of_step {n c p a : ℕ}
    (hq : Returns (2 ^ n) 1)
    (hc1 : 1 < c) (hcp : c < p) (hpq : p < 2 ^ n)
    (hret_qc : Returns (2 ^ n) c)
    (htr1 : Triple 1 c p)
    (hca : c ≤ a) (haq : a < 2 ^ n) :
    ¬ Returns (2 ^ n * 2 ^ n) a := by
  intro hret
  have h2 : 2 ≤ 2 ^ n := hq.lt
  have hlt : 2 ^ n < 2 ^ n * 2 ^ n := by nlinarith
  exact (lt_irrefl _)
    (returns_cross_gt_square_of_step hq hc1 hcp hpq hret_qc htr1 hca haq hlt hret)

/-- **Tower strict-step triple barrier (unconditional):**
if `1 ≤ k`, `2 * k < n`, `Returns (2 ^ k) 1`, and `Returns (2 ^ n) 1`, then
every `Triple (2 ^ k) (2 ^ n) y` satisfies `2 ^ n * 2 ^ n < y`. -/
theorem triple_gt_square_of_tower {n k y : ℕ}
    (hk : 1 ≤ k) (hkn : 2 * k < n)
    (hc : Returns (2 ^ k) 1) (hq : Returns (2 ^ n) 1)
    (htr : Triple (2 ^ k) (2 ^ n) y) :
    2 ^ n * 2 ^ n < y := by
  have hc1 : 1 < 2 ^ k := by
    have := Nat.pow_le_pow_right (by decide : 1 ≤ 2) hk
    omega
  have hcp : 2 ^ k < 2 ^ k * 2 ^ k := by nlinarith
  have hpq : 2 ^ k * 2 ^ k < 2 ^ n := by
    rw [← Nat.pow_add, show k + k = 2 * k by omega]
    exact Nat.pow_lt_pow_right (by decide : 1 < 2) hkn
  exact triple_gt_square_of_step hq hc1 hcp hpq (square_jump ⟨k, rfl⟩ hc) htr

/-- **Tower square-return refutation (unconditional):**
if `1 ≤ k`, `2 * k < n`, `Returns (2 ^ k) 1`, `Returns (2 ^ n) 1`, and `Returns (2 ^ n) (2 ^ k)`,
then `¬ Returns (2 ^ n * 2 ^ n) a` for every `2 ^ k ≤ a < 2 ^ n`. -/
theorem not_returns_square_of_tower {n k a : ℕ}
    (hk : 1 ≤ k) (hkn : 2 * k < n)
    (hc : Returns (2 ^ k) 1) (hq : Returns (2 ^ n) 1)
    (hret : Returns (2 ^ n) (2 ^ k))
    (hca : 2 ^ k ≤ a) (haq : a < 2 ^ n) :
    ¬ Returns (2 ^ n * 2 ^ n) a := by
  have hc1 : 1 < 2 ^ k := by
    have := Nat.pow_le_pow_right (by decide : 1 ≤ 2) hk
    omega
  have hcp : 2 ^ k < 2 ^ k * 2 ^ k := by nlinarith
  have hpq : 2 ^ k * 2 ^ k < 2 ^ n := by
    rw [← Nat.pow_add, show k + k = 2 * k by omega]
    exact Nat.pow_lt_pow_right (by decide : 1 < 2) hkn
  exact not_returns_square_of_step hq hc1 hcp hpq hret (square_jump ⟨k, rfl⟩ hc) hca haq

/-! ## Section 3: Concrete Refutations at `16 → 256` and `256 → 65536`, and Exact `Returns y 2` through `65536` -/

/-- At `q = 16`, every `Triple 2 16 y` satisfies `256 < y` (unconditional). -/
theorem triple_two_16_gt_256 {y : ℕ} (htr : Triple 2 16 y) : 256 < y :=
  triple_gt_square_of_tower (n := 4) (k := 1) (by decide) (by decide)
    .last (returns_sixteen Four.jump) htr

/-- Unconditional `Triple 2 3 4`, `Returns 4 2`, `Returns 4 1`. -/
private theorem triple_two_three_four : Triple 2 3 4 := by
  have hs : Slide 2 (2 ^ 1) := Slide.divides (by decide)
  have h0 : Triple 0 1 2 := by simpa using jump_pow 0
  simpa using hs.triple h0 (by decide) (by decide) (by decide)

private theorem returns_four_two : Returns 4 2 :=
  .step (by decide : 2 < 3) triple_two_three_four .last

private theorem returns_four_one : Returns 4 1 :=
  .step (by decide : 1 < 2) gen_triple returns_four_two

private theorem triple_four_16_256 : Triple 4 16 256 := by
  obtain ⟨_, h4, h16, _⟩ := RoadStem256.top_row
  have heq : RoadStem256.W 65520 = pairWord 4 16 := rfl
  have hsig : sigN 257 (RoadStem256.W 65520) = 4 := by
    rw [heq]
    exact (pair_actions (show 4 < 16 by decide) (by decide)).1
  exact (triple_iff (N := 257) (by decide) (by decide) (by decide)).mpr
    ⟨RoadStem256.W 65520, hsig, h4, h16⟩

/-- Exact `Returns 256 1`, `Returns 256 4`, and `Returns 256 2` (unconditional). -/
theorem returns_256_all : Returns 256 1 ∧ Returns 256 2 ∧ Returns 256 4 := by
  have hr16 : Returns 16 1 := returns_sixteen Four.jump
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
  have ht1 : Triple 1 4 16 := Four.jump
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
  have hr256_4 : Returns 256 4 :=
    .step (by decide : 4 < 16) triple_four_16_256 hr256_16
  have hr256_2 : Returns 256 2 :=
    .step (by decide : 2 < 4) RoadStem256.triple_two_four hr256_4
  have hr256_1 : Returns 256 1 :=
    .step (by decide : 1 < 16) jump16 hr256_16
  exact ⟨hr256_1, hr256_2, hr256_4⟩

/-- **All-`i` barrier at `256` from `i = 2` up (unconditional, no `four_far`):**
for every `2 ≤ i < 256` and every `y`, `Triple i 256 y` forces `65536 < y`. -/
theorem triple_at_256_ge_two_gt_65536 {i y : ℕ} (h2i : 2 ≤ i) (hi256 : i < 256)
    (htr : Triple i 256 y) : 65536 < y :=
  triple_at_power_gt_square_of_step (n := 8) (c := 2) (p := 4)
    returns_256_all.1 (by decide) (by decide) (by decide)
    returns_256_all.2.1 gen_triple h2i hi256 htr

/-- No `2 ≤ i < 256` realizes `Triple i 256 65536`. -/
theorem not_triple_at_256_ge_two_65536 {i : ℕ} (h2i : 2 ≤ i) (hi256 : i < 256) :
    ¬ Triple i 256 65536 :=
  fun h => (lt_irrefl 65536) (triple_at_256_ge_two_gt_65536 h2i hi256 h)

/-- Every `y > 256` with `Returns y a` (`2 ≤ a < 256`) satisfies `65536 < y` (unconditional). -/
theorem returns_ge_two_gt_65536 {a y : ℕ} (h2a : 2 ≤ a) (ha256 : a < 256)
    (hy : 256 < y) (hret : Returns y a) : 65536 < y :=
  returns_cross_gt_square_of_step (n := 8) (c := 2) (p := 4)
    returns_256_all.1 (by decide) (by decide) (by decide)
    returns_256_all.2.1 gen_triple h2a ha256 hy hret

/-- **Refutation of `Returns 65536 2` (unconditional, no `Leveled`).** -/
theorem not_returns_65536_two : ¬ Returns 65536 2 :=
  not_returns_square_of_tower (n := 8) (k := 1) (a := 2)
    (by decide) (by decide) .last returns_256_all.1 returns_256_all.2.1 (by decide) (by decide)

/-- **Refutation of `Returns 65536 3` (unconditional, no `Leveled`).** -/
theorem not_returns_65536_three : ¬ Returns 65536 3 :=
  not_returns_square_of_tower (n := 8) (k := 1) (a := 3)
    (by decide) (by decide) .last returns_256_all.1 returns_256_all.2.1 (by decide) (by decide)

/-- **Refutation of `Returns 65536 4` without `four_far` (unconditional, no `Leveled`).** -/
theorem not_returns_65536_four : ¬ Returns 65536 4 :=
  not_returns_square_of_tower (n := 8) (k := 2) (a := 4)
    (by decide) (by decide) returns_four_one returns_256_all.1 returns_256_all.2.2
    (by decide) (by decide)

private theorem returns_square_barrier {n c y : ℕ} (hq : Returns (2 ^ n) 1)
    (hc0 : 0 < c) (hcq : c < 2 ^ n) (hqy : 2 ^ n < y) (hy : Returns y c) :
    2 ^ n * 2 ^ n ≤ y := by
  induction hy with
  | last => omega
  | @step c x y hcx htr hrest ih =>
    rcases lt_or_ge x (2 ^ n) with hx | hx
    · exact ih (hc0.trans hcx) hx hqy
    · let N := y + 1
      have hyN : y < N := Nat.lt_succ_self y
      have hxN : x < N := hrest.lt.trans hyN
      have hcN : c < N := hcx.trans hxN
      obtain ⟨w, hws, _, hwx⟩ := (triple_iff hcN hxN hyN).mp htr
      have hw0 : actN N w 0 = 0 := actN_fix (by omega)
      have hwq_le : actN N w (2 ^ n) ≤ y := (actN_mono N w hx).trans_eq hwx
      have hsq := (Slide.zero (2 ^ n)).square hq w
        (by rw [Nat.zero_add, hws]; exact hcq)
        (by rw [Nat.zero_add, hw0]; exact Nat.two_pow_pos n)
        (by rw [Nat.zero_add]; exact hwq_le.trans_lt hyN)
      rw [Nat.zero_add, Nat.zero_add] at hsq
      exact hsq.trans hwq_le

private theorem triple_compose_left {c i e t : ℕ}
    (hci : c < i) (hie : i < e)
    (h1 : Triple c i e) (h2 : Triple i e t) : Triple c e t := by
  have het : e < t := by
    have := RealizeTapeGaps.triple hie h2
    omega
  let N := t + 1
  have htN : t < N := Nat.lt_succ_self t
  have heN : e < N := het.trans htN
  have hiN : i < N := hie.trans heN
  have hcN : c < N := hci.trans hiN
  obtain ⟨w, hws, hwc, hwi⟩ := (triple_iff hcN hiN heN).mp h1
  obtain ⟨u, hus, hui, hue⟩ := (triple_iff hiN heN htN).mp h2
  have huc : actN N u c = c := actN_fix (by rw [hus]; exact hci)
  refine (triple_iff hcN heN htN).mpr ⟨.dot u w, ?_, ?_, ?_⟩
  · rw [sigN_app, hws, huc]
  · have h := actN_app N u w c
    rw [huc, hwc, hui] at h
    exact h
  · have h := actN_app N u w i
    rw [hui, hwi, hue] at h
    exact h

private theorem not_returns_16_two : ¬ Returns 16 2 := by
  intro h
  have haux : ∀ {a y : ℕ}, Returns y a → y = 16 → 2 ≤ a → a < 4 → False := by
    intro a y hr
    induction hr with
    | last => intro hy _ ha4; omega
    | @step a x y hax htr _ ih =>
      intro hy ha2 ha4
      subst hy
      rcases lt_trichotomy x 4 with hlt | rfl | hgt
      · exact ih rfl (ha2.trans hax.le) hlt
      · rcases show a = 2 ∨ a = 3 by omega with rfl | rfl
        · have := RoadMixedMinima.triple_256 htr
          omega
        · have := RoadMixedMinima.triple_256
            (triple_compose_left (by decide) (by decide) triple_two_three_four htr)
          omega
      · have := triple_strict_square_barrier (n := 2) returns_four_one (by omega) ha4 hgt htr
        omega
  exact haux h rfl le_rfl (by decide)

/-- **Complete exact classification of `Returns y 2` through `65536` (unconditional):**
for every `y ≤ 65536`, `Returns y 2` holds if and only if `y ∈ {3, 4, 256}`. -/
theorem returns_two_le_65536_iff {y : ℕ} (hy : y ≤ 65536) :
    Returns y 2 ↔ y = 3 ∨ y = 4 ∨ y = 256 := by
  constructor
  · intro h
    have hlt := h.lt
    rcases show y = 3 ∨ y = 4 ∨ (4 < y ∧ y < 16) ∨ y = 16 ∨ (16 < y ∧ y < 256) ∨
        y = 256 ∨ (256 < y ∧ y ≤ 65536) by omega with
      rfl | rfl | ⟨h1, h2⟩ | rfl | ⟨h1, h2⟩ | rfl | ⟨h1, h2⟩
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exfalso
      have := returns_square_barrier (n := 2) returns_four_one (by decide) (by decide) h1 h
      omega
    · exact (not_returns_16_two h).elim
    · exfalso
      have := returns_square_barrier (n := 4)
        (returns_sixteen Four.jump) (by decide) (by decide) h1 h
      omega
    · exact Or.inr (Or.inr rfl)
    · exfalso
      have := returns_ge_two_gt_65536 (a := 2) (by decide) (by decide) h1 h
      omega
  · rintro (rfl | rfl | rfl)
    · exact .last
    · exact returns_four_two
    · exact returns_256_all.2.1

end LogicUnity.CrossRepo.GeminiMixedReturnsTwoBarrier

#print axioms LogicUnity.CrossRepo.GeminiMixedReturnsTwoBarrier.Returns.descend_preserving_sig
#print axioms LogicUnity.CrossRepo.GeminiMixedReturnsTwoBarrier.triple_strict_square_barrier
#print axioms LogicUnity.CrossRepo.GeminiMixedReturnsTwoBarrier.triple_gt_square_of_step
#print axioms LogicUnity.CrossRepo.GeminiMixedReturnsTwoBarrier.triple_at_power_gt_square_of_step
#print axioms LogicUnity.CrossRepo.GeminiMixedReturnsTwoBarrier.returns_cross_gt_square_of_step
#print axioms LogicUnity.CrossRepo.GeminiMixedReturnsTwoBarrier.not_returns_square_of_step
#print axioms LogicUnity.CrossRepo.GeminiMixedReturnsTwoBarrier.triple_gt_square_of_tower
#print axioms LogicUnity.CrossRepo.GeminiMixedReturnsTwoBarrier.not_returns_square_of_tower
#print axioms LogicUnity.CrossRepo.GeminiMixedReturnsTwoBarrier.triple_two_16_gt_256
#print axioms LogicUnity.CrossRepo.GeminiMixedReturnsTwoBarrier.returns_256_all
#print axioms LogicUnity.CrossRepo.GeminiMixedReturnsTwoBarrier.triple_at_256_ge_two_gt_65536
#print axioms LogicUnity.CrossRepo.GeminiMixedReturnsTwoBarrier.not_triple_at_256_ge_two_65536
#print axioms LogicUnity.CrossRepo.GeminiMixedReturnsTwoBarrier.returns_ge_two_gt_65536
#print axioms LogicUnity.CrossRepo.GeminiMixedReturnsTwoBarrier.not_returns_65536_two
#print axioms LogicUnity.CrossRepo.GeminiMixedReturnsTwoBarrier.not_returns_65536_three
#print axioms LogicUnity.CrossRepo.GeminiMixedReturnsTwoBarrier.not_returns_65536_four
#print axioms LogicUnity.CrossRepo.GeminiMixedReturnsTwoBarrier.returns_two_le_65536_iff
