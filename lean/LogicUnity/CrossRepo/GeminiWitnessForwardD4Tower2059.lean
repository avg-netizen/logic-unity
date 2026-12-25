import LogicUnity.CrossRepo.DotWitnessForkRecordBoundaryEvery
import LogicUnity.CrossRepo.RoadStem256
import LogicUnity.CrossRepo.RoadMixedMinimaResidualColumns

/-!
# WITNESSES (F): Closing the `d = 4` Raised Family and `Fork q 4` up to `2^(2^2059)`

This module advances `WITNESSES (F)` (`OPEN-TARGETS.md` §2, `BLOCKED-OPUS56.md` Rows 2, 8, 27)
by combining a zero-fixing dyadic `Scale` lift of `.gen` (`0 ↦ 1 ↦ 2 ↦ 4`) with Dougherty's
column-4 lower bound (`Chain.column_count` in `RoadMixedMinimaResidualColumns`).

## Main results

1. **`Scale0` and `quad_zero_pow`**: For every `q` with `4 ∣ q`,
   `Quad 0 (2^q) (2^(q + 1)) (2^(q + 2))` holds unconditionally (lifting `.gen` via a zero-fixing
   `Scale0 q 4` word).
2. **`d4_triple_ge_tower2059`** (unconditional, no `Leveled`): For every `q` with `8 ∣ q` and
   every `y, z` with `2^(q + 8) ≤ y < z`,
   `Triple (2^(q + 4)) y z → 2 ^ (2 ^ 2059) ≤ z`.
   (Note this applies to **all** `y ≥ 2^(q + 8)`, not only `y = 2^(q + 8)`, via `Triple.raise`.)
3. **`no_fork_d4_lt_tower2059` & `firstFork_d4_ge_tower2059`** (unconditional, no `Leveled`):
   For every `q` with `8 ∣ q` and every `n` with `q + n < 2 ^ 2059`, `¬ Fork q 4 n` holds;
   and `FirstFork q 4 z₀ → 2 ^ (2 ^ 2059) ≤ z₀`.
   In particular, `¬ Fork 0 4 n` for all `n < 2 ^ 2059`.
4. **`no_big_cross_d4_lt_tower2059`, `tight_d4_lt_tower2059`, `four_every_lt_tower2059`**:
   Under `Leveled`, for every `q, n` with `Range q 4 n` and `q + n < 2 ^ 2059`,
   `Every H q 4 n` holds. In particular, `Every H q 4 n` holds for all `Range q 4 n` with
   `q < 2 ^ 2058`, settling `d = 4` for `n = 33, 34, …` through `q + n < 2 ^ 2059`.
-/

set_option maxHeartbeats 800000

namespace LogicUnity.CrossRepo.GeminiWitnessForwardD4Tower2059

open Proofs.III25 LogicUnity.TrackA LaverFBridge AppFiniteCriticalAction AppDyadicCritical
open RealizeTapePointwise RealizeTapePointwise.Width DotWitnessRaisedBand
open RealizeCompletion RealizeCompletion.Raised
open AppSemanticCompletion RealizeQiSource RealizeQiUniversality RealizeAbstractTables
open GeminiWitnessForwardFirstCase GeminiWitnessForwardBand GeminiWitnessForwardFiveD
open DotWitnessForkRecord RoadMixedMinima

section ZeroFixingScale

/-- Dyadic scaling `2^i ↦ 2^(p + i)` (`i ≤ n`) realized by a word that also fixes `0`. -/
def Scale0 (p n : ℕ) : Prop :=
  ∀ N, 2 ^ (p + n) < N → ∃ f, actN N f 0 = 0 ∧ ∀ i ≤ n, actN N f (2 ^ i) = 2 ^ (p + i)

theorem Scale0.zero (n : ℕ) : Scale0 0 n := by
  intro N b
  obtain ⟨f, h⟩ := Slide.zero (2 ^ n) N (by simpa using b)
  refine ⟨f, by simpa using h 0 (Nat.zero_le _), fun i l => ?_⟩
  rw [h _ (Nat.pow_le_pow_right (by decide) l), Nat.zero_add, Nat.zero_add]

theorem Scale0.restrict {p n q : ℕ} (s : Scale0 p n) (l : q ≤ n) : Scale0 p q := by
  intro N b
  obtain ⟨f, hz, h⟩ := s (N + 2 ^ (p + n) + 1) (by omega)
  have hle : N ≤ N + 2 ^ (p + n) + 1 := (Nat.le_add_right _ _).trans (Nat.le_succ _)
  refine ⟨f, ?_, fun i u => ?_⟩
  · rw [actN_project hle, hz, min_eq_right (Nat.zero_le _)]
  · have d := Nat.pow_le_pow_right (n := 2) (by decide) (Nat.add_le_add_left u p)
    rw [actN_project hle, h _ (u.trans l), min_eq_right (by omega)]

theorem Scale0.add {p q n : ℕ} (s : Scale0 p (q + n)) (t : Scale0 q n) : Scale0 (p + q) n := by
  intro N b
  rw [Nat.add_assoc] at b
  obtain ⟨f, hfz, d⟩ := s N b
  have g := Nat.pow_le_pow_right (n := 2) (by decide) (Nat.le_add_left (q + n) p)
  obtain ⟨w, hwz, e⟩ := t N (g.trans_lt b)
  obtain ⟨u, h⟩ := LogicUnity.CrossRepo.AppFiniteSourceSupply.exact_composite N f w
  refine ⟨u, ?_, fun i l => ?_⟩
  · rw [h 0 (Nat.zero_le _), hwz, hfz]
  · have m := Nat.pow_le_pow_right (n := 2) (by decide) (show i ≤ q + n by omega)
    rw [h (2 ^ i) (by omega), e i l, d (q + i) (by omega), Nat.add_assoc]

theorem Scale0.pow (n : ℕ) : Scale0 (2 ^ n) (2 ^ n) := by
  intro N b
  let x := tower n
  have p : x * x < N := by unfold x tower; rw [← pow_add]; exact b
  have t : tower (n + 1) < N := (tower_succ n).trans_lt p
  have l := (tower_lt n).trans t
  obtain ⟨w, c, h, e⟩ := (triple_iff ((returns_tower n).lt.trans l) l t).mp (jump_tower n)
  have z : actN N w 0 = 0 := actN_fix (by omega)
  have u : actN N w (2 ^ (2 ^ n)) = 2 ^ (2 ^ n + 2 ^ n) := by
    rw [pow_add]; exact e.trans (tower_succ n)
  exact ⟨w, z, fun _ l => full_growth z h (u.trans_lt b) u l⟩

theorem Scale0.mul (k n : ℕ) : Scale0 (k * 2 ^ n) (2 ^ n) := by
  induction k using Nat.strong_induction_on generalizing n with
  | h k ih =>
    rcases Nat.eq_zero_or_pos k with rfl | p
    · rw [Nat.zero_mul]; exact .zero _
    have u := ih (k / 2) (by omega) (n + 1)
    have e : 2 ^ n + 2 ^ n = 2 ^ (n + 1) := by rw [pow_succ, Nat.mul_two]
    rcases show k = k / 2 * 2 ∨ k = k / 2 * 2 + 1 by omega with l | l
    · rw [show k * 2 ^ n = k / 2 * 2 ^ (n + 1) by
        conv_lhs => lhs; rw [l]
        ring]
      exact u.restrict (Nat.pow_le_pow_right (by decide) (Nat.le_succ _))
    · rw [show k * 2 ^ n = k / 2 * 2 ^ (n + 1) + 2 ^ n by
        conv_lhs => lhs; rw [l]
        ring]
      exact (u.restrict e.le).add (.pow n)

theorem Scale0.divides {p n : ℕ} (h : 2 ^ n ∣ p) : Scale0 p (2 ^ n) := by
  obtain ⟨k, rfl⟩ := h
  rw [Nat.mul_comm]
  exact .mul k n

/-- For every `q` with `4 ∣ q`, lifting `.gen` (`0 ↦ 1 ↦ 2 ↦ 4`) by `Scale0 q 4` yields
`Quad 0 (2^q) (2^(q + 1)) (2^(q + 2))`. -/
theorem quad_zero_pow {q : ℕ} (hdvd : 4 ∣ q) :
    Quad 0 (2 ^ q) (2 ^ (q + 1)) (2 ^ (q + 2)) := by
  have hs : Scale0 q (2 ^ 2) := Scale0.divides hdvd
  let N := 2 ^ (q + 4) + 9
  have hN9 : 9 ≤ N := Nat.le_add_left 9 (2 ^ (q + 4))
  have hN4 : 2 ^ (q + 4) < N := Nat.lt_add_of_pos_right (by decide : 0 < 9)
  obtain ⟨f, hfz, hf⟩ := hs N hN4
  obtain ⟨cg, g0, g1, g2, _⟩ := generator_small hN9
  have hf0 : actN N f 1 = 2 ^ q := by simpa using hf 0 (by decide)
  have hf1 : actN N f 2 = 2 ^ (q + 1) := by simpa using hf 1 (by decide)
  have hf2 : actN N f 4 = 2 ^ (q + 2) := by simpa using hf 2 (by decide)
  have hlt2 : 2 ^ (q + 2) < N := (pow_lt (by omega : q + 2 < q + 4)).trans hN4
  refine ⟨N, .dot f .gen, hlt2, ?_, ?_, ?_, ?_⟩
  · rw [sigN_app, cg, hfz]
  · have h := actN_app N f .gen 0
    rwa [hfz, g0, hf0] at h
  · have h := actN_app N f .gen 1
    rwa [hf0, g1, hf1] at h
  · have h := actN_app N f .gen 2
    rwa [hf1, g2, hf2] at h

end ZeroFixingScale

section ScaledFourFar

/-- Lifting `RoadStem256.triple_two_four : Triple 2 4 256` by `Scale q 8`. -/
theorem triple_q1_q2_q8 {q : ℕ} (hdvd : 8 ∣ q) :
    Triple (2 ^ (q + 1)) (2 ^ (q + 2)) (2 ^ (q + 8)) := by
  have hs : Scale q (2 ^ 3) := Scale.divides hdvd
  have ht : Triple (2 ^ 1) (2 ^ 2) (2 ^ 8) := by
    simpa using RoadStem256.triple_two_four
  simpa using hs.triple ht (by decide) (by decide) le_rfl

/-- Unconditional scaled `four_far`: for every `q` with `8 ∣ q` and every `y, z` with
`2^(q + 8) ≤ y < z`, any `Triple (2^(q + 4)) y z` satisfies `2 ^ (2 ^ 2059) ≤ z`. -/
theorem d4_triple_ge_tower2059 {q y z : ℕ} (hdvd : 8 ∣ q)
    (hy : 2 ^ (q + 8) ≤ y) (hyz : y < z)
    (htr : Triple (2 ^ (q + 4)) y z) :
    2 ^ (2 ^ 2059) ≤ z := by
  let N := z + 1
  have hzN : z < N := Nat.lt_succ_self z
  have hyN : y < N := hyz.trans hzN
  have hlt12 : 2 ^ (q + 1) < 2 ^ (q + 2) := pow_lt (by omega)
  have hlt24 : 2 ^ (q + 2) < 2 ^ (q + 4) := pow_lt (by omega)
  have hlt48 : 2 ^ (q + 4) < 2 ^ (q + 8) := pow_lt (by omega)
  have hlt28 : 2 ^ (q + 2) < 2 ^ (q + 8) := pow_lt (by omega)
  have hlt4y : 2 ^ (q + 4) < y := hlt48.trans_le hy
  have hlt2y : 2 ^ (q + 2) < y := hlt28.trans_le hy
  -- Step 1: Raise `Fork q 2 8` (`2^(q+2) ↦ 2^(q+4) ↦ 2^(q+8)`) to `y`, then transport by `htr`
  have hfork2 : Triple (2 ^ (q + 2)) (2 ^ (q + 4)) (2 ^ (q + 8)) := by
    simpa [Fork] using fork_d2_of_dvd hdvd
  have hfork2y : Triple (2 ^ (q + 2)) (2 ^ (q + 4)) y := hfork2.raise hlt24 hlt48 hy
  obtain ⟨u, husig, hu1, hu2⟩ := (triple_iff (hlt4y.trans hyN) hyN hzN).mp htr
  have hu2fix : actN N u (2 ^ (q + 2)) = 2 ^ (q + 2) := actN_fix (hlt24.trans_eq husig.symm)
  have htr2 : Triple (2 ^ (q + 2)) y z := by
    have h := hfork2y.transport hlt24 hlt4y hyN (hu2.trans_lt hzN)
    rwa [hu2fix, hu1, hu2] at h
  -- Step 2: Raise `triple_q1_q2_q8` (`2^(q+1) ↦ 2^(q+2) ↦ 2^(q+8)`) to `y`, then transport by `htr2`
  have hq1y : Triple (2 ^ (q + 1)) (2 ^ (q + 2)) y :=
    (triple_q1_q2_q8 hdvd).raise hlt12 hlt28 hy
  obtain ⟨v, hvsig, hv1, hv2⟩ := (triple_iff (hlt2y.trans hyN) hyN hzN).mp htr2
  have hv1fix : actN N v (2 ^ (q + 1)) = 2 ^ (q + 1) := actN_fix (hlt12.trans_eq hvsig.symm)
  have htr1 : Triple (2 ^ (q + 1)) y z := by
    have h := hq1y.transport hlt12 hlt2y hyN (hv2.trans_lt hzN)
    rwa [hv1fix, hv1, hv2] at h
  -- Step 3: Build length-2 column-4 chain from `2^(q+1) ↦ 2^(q+2)` through `y` to `z`
  have ch : Chain (2 ^ (q + 1)) (2 ^ (q + 2)) 2 z :=
    .snoc (.snoc (.nil hlt12) hlt2y hq1y) hyz htr1
  have hdvd4 : 4 ∣ q := dvd_trans (by decide : 4 ∣ 8) hdvd
  have hquad : Quad 0 (2 ^ q) (2 ^ (q + 1)) (2 ^ (q + 2)) := quad_zero_pow hdvd4
  have hjump : Triple 0 (2 ^ q) (2 ^ (q + 1)) := by
    simpa [pow_succ, Nat.mul_two] using jump_pow q
  have h0q : 0 < 2 ^ q := Nat.two_pow_pos q
  have hq1 : 2 ^ q < 2 ^ (q + 1) := pow_lt (by omega)
  have cnt := ch.column_count hjump hquad h0q hq1 hlt12
  have hC2 : C2 (2 ^ 2) = 2059 := by decide
  rw [hC2, tower, Nat.zero_add] at cnt
  exact cnt

/-- Unconditionally for every `q` with `8 ∣ q`, any `Fork q 4 n` forces `2 ^ 2059 ≤ q + n`. -/
theorem fork_d4_ge_tower2059 {q n : ℕ} (hdvd : 8 ∣ q) (hf : Fork q 4 n) :
    2 ^ 2059 ≤ q + n := by
  have htr : Triple (2 ^ (q + 4)) (2 ^ (q + 8)) (2 ^ (q + n)) := by
    simpa [Fork] using hf
  have hlt : 2 ^ (q + 8) < 2 ^ (q + n) := by
    let N := max (2 ^ (q + 8)) (2 ^ (q + n)) + 1
    have h48 : 2 ^ (q + 4) < 2 ^ (q + 8) := pow_lt (by omega)
    have h8N : 2 ^ (q + 8) < N := Nat.lt_succ_of_le (le_max_left _ _)
    have hnN : 2 ^ (q + n) < N := Nat.lt_succ_of_le (le_max_right _ _)
    obtain ⟨f, _, hf1, hf2⟩ := (triple_iff (h48.trans h8N) h8N hnN).mp htr
    have hst := actN_strict_active (a := f) h48 (hf1.trans_lt h8N)
    omega
  exact exp_le (d4_triple_ge_tower2059 hdvd le_rfl hlt htr)

/-- Unconditionally for every `q` with `8 ∣ q` and every `n` with `q + n < 2 ^ 2059`:
`¬ Fork q 4 n`. -/
theorem no_fork_d4_lt_tower2059 {q n : ℕ} (hdvd : 8 ∣ q) (hqn : q + n < 2 ^ 2059) :
    ¬ Fork q 4 n :=
  fun hf => hqn.not_ge (fork_d4_ge_tower2059 hdvd hf)

/-- Unconditionally for `q = 0`, `¬ Fork 0 4 n` for all `n < 2 ^ 2059`. -/
theorem no_fork_0_d4_lt_tower2059 {n : ℕ} (hn : n < 2 ^ 2059) : ¬ Fork 0 4 n :=
  no_fork_d4_lt_tower2059 (dvd_zero 8) (by rwa [Nat.zero_add])

/-- Unconditionally for every `q` with `8 ∣ q`: `FirstFork q 4 z₀ → 2 ^ (2 ^ 2059) ≤ z₀`. -/
theorem firstFork_d4_ge_tower2059 {q z₀ : ℕ} (hdvd : 8 ∣ q) (hf : FirstFork q 4 z₀) :
    2 ^ (2 ^ 2059) ≤ z₀ := by
  have htr : Triple (2 ^ (q + 4)) (2 ^ (q + 8)) z₀ := by
    simpa using hf.1.2
  have hlt : 2 ^ (q + 8) < z₀ := by
    let N := max (2 ^ (q + 8)) z₀ + 1
    have h48 : 2 ^ (q + 4) < 2 ^ (q + 8) := pow_lt (by omega)
    have h8N : 2 ^ (q + 8) < N := Nat.lt_succ_of_le (le_max_left _ _)
    have hzN : z₀ < N := Nat.lt_succ_of_le (le_max_right _ _)
    obtain ⟨f, _, hf1, hf2⟩ := (triple_iff (h48.trans h8N) h8N hzN).mp htr
    have hst := actN_strict_active (a := f) h48 (hf1.trans_lt h8N)
    omega
  exact d4_triple_ge_tower2059 hdvd le_rfl hlt htr

end ScaledFourFar

section CloseD4Tower2059

/-- At `d = 4` (for any `q` with `8 ∣ q`), every large-source crossing of `2^(q + 8)` ends
at or above `2 ^ (2 ^ 2059)`. -/
theorem big_cross_d4_ge_tower2059 {q z : ℕ} (hdvd : 8 ∣ q)
    (hc : Cross (4 * 2 ^ (q + 4)) (2 ^ (q + 8)) z) :
    2 ^ (2 ^ 2059) ≤ z := by
  rcases hc with ⟨c, cb, cr, y, ry, yz, t⟩
  have e6 : 2 ^ (q + 6) = 4 * 2 ^ (q + 4) := by
    rw [show q + 6 = q + 4 + 2 by omega, pow_add]; norm_num; ring
  let b := c.log2
  have c0 : 0 < c := (Nat.mul_pos (by decide) (Nat.two_pow_pos _)).trans_le cb
  have bl : 2 ^ b ≤ c := Nat.log2_self_le c0.ne'
  have bu : c < 2 ^ (b + 1) := Nat.lt_log2_self
  have blo : q + 6 ≤ b := by have u := exp_lt ((e6.trans_le cb).trans_lt bu); omega
  have bhi : b < q + 8 := exp_lt (bl.trans_lt cr)
  have bb : 2 ^ b + 2 ^ b ≤ y := by
    rw [← Nat.mul_two, ← pow_succ]
    exact (pow_le (by omega : b + 1 ≤ q + 8)).trans ry
  have bt : Triple (2 ^ b) y z :=
    t.back_interval (dvd_refl _) bl (by rw [← Nat.mul_two, ← pow_succ]; exact bu) bb yz
  have hdvd4 : 4 ∣ q := dvd_trans (by decide : 4 ∣ 8) hdvd
  have hdvd2 : 2 ^ 1 ∣ q + 6 := dvd_add (dvd_trans (by decide : 2 ^ 1 ∣ 4) hdvd4) (by decide)
  have t6 : Triple (2 ^ (q + 6)) y z :=
    bt.back_exp (p := q + 6) hdvd2 blo (by omega) ((pow_le (by omega : q + 6 + 2 ^ 1 ≤ q + 8)).trans ry) yz
  -- Raise `Scale (q + 4) 4`'s `jump` (`2^(q+4) ↦ 2^(q+6) ↦ 2^(q+8)`) to `y`, then transport by `t6`
  have hj : Triple (2 ^ (q + 4)) (2 ^ (q + 6)) (2 ^ (q + 8)) := by
    have s : Scale (q + 4) (2 ^ 2) := Scale.divides (dvd_add hdvd4 (dvd_refl 4))
    simpa [show q + 4 + 2 = q + 6 by omega, show q + 4 + 4 = q + 8 by omega] using s.jump
  have hlt46 : 2 ^ (q + 4) < 2 ^ (q + 6) := pow_lt (by omega)
  have hlt68 : 2 ^ (q + 6) < 2 ^ (q + 8) := pow_lt (by omega)
  have hlt6y : 2 ^ (q + 6) < y := hlt68.trans_le ry
  have hjy : Triple (2 ^ (q + 4)) (2 ^ (q + 6)) y := hj.raise hlt46 hlt68 ry
  let N := z + 1
  have hzN : z < N := Nat.lt_succ_self z
  have hyN : y < N := yz.trans hzN
  obtain ⟨w, hwsig, hw1, hw2⟩ := (triple_iff (hlt6y.trans hyN) hyN hzN).mp t6
  have hw4 : actN N w (2 ^ (q + 4)) = 2 ^ (q + 4) := actN_fix (hlt46.trans_eq hwsig.symm)
  have t4 : Triple (2 ^ (q + 4)) y z := by
    have tr := hjy.transport hlt46 hlt6y hyN (hw2.trans_lt hzN)
    rwa [hw4, hw1, hw2] at tr
  exact d4_triple_ge_tower2059 hdvd ry yz t4

/-- At `d = 4` (for any `q` with `8 ∣ q`), no large-source crossing of `2^(q + 8)` can end
strictly below `2 ^ (2 ^ 2059)`. -/
theorem no_big_cross_d4_lt_tower2059 {q z : ℕ} (hdvd : 8 ∣ q) (hz : z < 2 ^ (2 ^ 2059)) :
    ¬ Cross (4 * 2 ^ (q + 4)) (2 ^ (q + 8)) z :=
  fun hc => hz.not_ge (big_cross_d4_ge_tower2059 hdvd hc)

/-- Any non-tight hold at `d = 4` with `16 ≤ n` forces `2 ^ (2 ^ 2059) ≤ 2 ^ (q + n)`. -/
theorem not_tight_d4_ge_tower2059 {q n : ℕ} {H : Leveled} {f : (initial H).A}
    (h : Range q 4 n) (w : Holds H q 4 n f) (n16 : 16 ≤ n) (bad : ¬ Tight H q 4 f) :
    2 ^ (2 ^ 2059) ≤ 2 ^ (q + n) := by
  let A := 2 ^ q
  let J := 2 ^ (q + 2)
  let B := 2 ^ (q + 4)
  let R := 2 ^ (q + 8)
  let Z := 2 ^ (q + n)
  have q16 : 16 ≤ q := by have := h.top; omega
  have hdvd8 : 8 ∣ q := by
    obtain ⟨a, ha⟩ := h.base
    rw [ha]
    exact pow_dvd_pow 2 (exp_le (by rw [← ha]; omega : 2 ^ 3 ≤ 2 ^ a))
  have hdvd4 : 4 ∣ q := dvd_trans (by decide : 4 ∣ 8) hdvd8
  have hdvd2 : 2 ^ 1 ∣ q + 2 := dvd_add (dvd_trans (by decide : 2 ^ 1 ∣ 4) hdvd4) (dvd_refl 2)
  have JB : J < B := pow_lt (by omega)
  have hB : (initial H).act f A = B := w.first
  have hZ : (initial H).act f B = Z := w.endpt
  have jGrow : 4 * B ≤ (initial H).act f J := by
    have p4 : 2 ^ (q + 2) = 4 * A := by dsimp [A]; rw [pow_add]; norm_num; ring
    have e4 : 2 ^ (q + 4 + 2) = 4 * B := by dsimp [B]; rw [pow_add]; norm_num; ring
    have t := growth w.zero w.first 2
    rw [p4, e4] at t
    exact t.trans_eq (by dsimp [J]; rw [p4])
  have tail : Returns B J := by
    have t : Returns (2 ^ (q + 2 + 2 ^ 1)) J := (Scale.divides hdvd2).returns
    simpa [B, show q + 2 + 2 ^ 1 = q + 4 by omega] using t
  have first : Triple A J B := by
    have s : Scale q (2 ^ 2) := Scale.divides hdvd4
    simpa [A, J, B] using s.jump
  rcases lt_or_ge ((initial H).act f (B - 1)) R with small | large
  · have small' : (initial H).act f (2 ^ (q + 4) - 1) < 2 ^ (q + (4 + 4)) := by
      simpa only [R, show 4 + 4 = 8 by decide] using small
    obtain ⟨z, u, cross⟩ := no_hit_bad_large w (by decide) small' bad
    have cr : Cross (4 * B) R z := by
      simpa only [B, R, show 4 + 4 = 8 by decide] using cross
    exact (big_cross_d4_ge_tower2059 hdvd8 cr).trans (u.trans_eq hZ).le
  rcases lt_or_ge ((initial H).act f J) R with low | high
  · have cr := cross_from tail low large
    have c : Cross (4 * B) R Z := by
      have t := cr.lower jGrow
      rwa [hZ] at t
    exact big_cross_d4_ge_tower2059 hdvd8 c
  · have tr := carry_triple first f
    rw [hB, hZ] at tr
    have yZ : (initial H).act f J < Z := ((initial H).act_strictMono f JB).trans_eq hZ
    exact d4_triple_ge_tower2059 hdvd8 high yZ tr

/-- Every actual hold at `d = 4` with `q + n < 2 ^ 2059` is tight. -/
theorem tight_d4_lt_tower2059 {q n : ℕ} {H : Leveled} {f : (initial H).A}
    (h : Range q 4 n) (w : Holds H q 4 n f) (hqn : q + n < 2 ^ 2059) :
    Tight H q 4 f := by
  rcases lt_or_ge n 16 with n16 | n16
  · exact w.four h.toFrame (by omega)
  by_contra! bad
  exact (pow_lt hqn).not_ge (not_tight_d4_ge_tower2059 h w n16 bad)

/-- **Main theorem**: Under `Leveled`, forward minimal-witness preservation `Every H q 4 n`
holds for `d = 4` whenever `q + n < 2 ^ 2059`. -/
theorem four_every_lt_tower2059 {q n : ℕ} (h : Range q 4 n) (H : Leveled)
    (hqn : q + n < 2 ^ 2059) :
    Every H q 4 n := by
  have tight := tight_d4_lt_tower2059 h (h.winner_ok H) hqn
  intro L pr nonempty
  exact (h.all_hits H pr nonempty).mpr fun i mem => tight i (pr.2 i mem).2

/-- Corollary: Under `Leveled`, `Every H q 4 n` holds for every `Range q 4 n` with `q < 2 ^ 2058`
(since `n ≤ q` implies `q + n < 2 ^ 2059`). -/
theorem four_every_of_base_lt_pow2058 {q n : ℕ} (h : Range q 4 n) (H : Leveled)
    (hq : q < 2 ^ 2058) :
    Every H q 4 n := by
  have hnq : n ≤ q := Nat.le_of_lt (Nat.lt_of_succ_lt h.top)
  have hqn : q + n < 2 ^ 2059 := by
    have hpow : 2 ^ 2059 = 2 * 2 ^ 2058 := by rw [pow_succ, Nat.mul_comm]
    calc
      q + n ≤ q + q := Nat.add_le_add_left hnq q
      _ = 2 * q := (Nat.two_mul q).symm
      _ < 2 * 2 ^ 2058 := Nat.mul_lt_mul_of_pos_left hq (by decide)
      _ = 2 ^ 2059 := hpow.symm
  exact four_every_lt_tower2059 h H hqn

end CloseD4Tower2059

end LogicUnity.CrossRepo.GeminiWitnessForwardD4Tower2059

#print axioms LogicUnity.CrossRepo.GeminiWitnessForwardD4Tower2059.Scale0.divides
#print axioms LogicUnity.CrossRepo.GeminiWitnessForwardD4Tower2059.quad_zero_pow
#print axioms LogicUnity.CrossRepo.GeminiWitnessForwardD4Tower2059.triple_q1_q2_q8
#print axioms LogicUnity.CrossRepo.GeminiWitnessForwardD4Tower2059.d4_triple_ge_tower2059
#print axioms LogicUnity.CrossRepo.GeminiWitnessForwardD4Tower2059.fork_d4_ge_tower2059
#print axioms LogicUnity.CrossRepo.GeminiWitnessForwardD4Tower2059.no_fork_d4_lt_tower2059
#print axioms LogicUnity.CrossRepo.GeminiWitnessForwardD4Tower2059.no_fork_0_d4_lt_tower2059
#print axioms LogicUnity.CrossRepo.GeminiWitnessForwardD4Tower2059.firstFork_d4_ge_tower2059
#print axioms LogicUnity.CrossRepo.GeminiWitnessForwardD4Tower2059.big_cross_d4_ge_tower2059
#print axioms LogicUnity.CrossRepo.GeminiWitnessForwardD4Tower2059.no_big_cross_d4_lt_tower2059
#print axioms LogicUnity.CrossRepo.GeminiWitnessForwardD4Tower2059.not_tight_d4_ge_tower2059
#print axioms LogicUnity.CrossRepo.GeminiWitnessForwardD4Tower2059.tight_d4_lt_tower2059
#print axioms LogicUnity.CrossRepo.GeminiWitnessForwardD4Tower2059.four_every_lt_tower2059
#print axioms LogicUnity.CrossRepo.GeminiWitnessForwardD4Tower2059.four_every_of_base_lt_pow2058
