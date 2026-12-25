import LogicUnity.CrossRepo.RealizeTapePointwiseExpand
import LogicUnity.CrossRepo.RoadMixedSeedCriterion

/-!
# Left-Composition Law for `Triple` and `Returns`, Refutation of `Returns 16 2`, and Seed-Chain Lower Bounds at `256`

Row 11 / Row 30 (`MIXED-MINIMA`, `BLOCKED-OPUS56.md`, `ROW-11-LEAST-COPIES.md`).

This module establishes a general, unconditional (no `Leveled`, no `I3`) left-composition law for
finite-table `Triple` witnesses and iterates it along `TripleChain` and `Returns` chains:

1. **General left-composition laws** (unconditional):
   - `Triple.compose_left`: for all `c < i < e`, `Triple c i e → Triple i e t → Triple c e t`.
   - `TripleChain`: a finite chain of `Triple` steps from `c` to `x` with common target `e`.
   - `TripleChain.compose_triple`: `TripleChain e c x → x < e → Triple x e t → Triple c e t`.
   - `Returns.compose_triple`: `Returns e c → Triple (e - 1) e t → Triple c e t`.
   - `tripleChain_pow`: for every `n : ℕ` and `k ≤ n`, `TripleChain (2 ^ n) 0 (2 ^ n - 2 ^ k)`.
2. **Exact classification of `Returns y 2` below `65536` and refutation of `Returns 16 2`, `Returns 16 3`**
   (unconditional):
   - `triple_three_four_to_two_four`: `Triple 3 4 t → Triple 2 4 t`, hence `triple_three_four_ge_256`:
     `Triple 3 4 t → 256 ≤ t` (improving the `t ≥ 17` finite-table computation to the sharp `256`).
   - `not_returns_16_two` and `not_returns_16_three`: `¬ Returns 16 2` and `¬ Returns 16 3`.
   - `returns_two_lt_65536_iff`: for all `y < 65536`, `Returns y 2 ↔ y = 3 ∨ y = 4 ∨ y = 256`,
     proving that `16` is the first missing double-exponential tower value in `Returns y 2`.
3. **Seed-chain lower bounds at `256` and crossing obstructions for `Returns 65536 4`**:
   - For every node `u` of the canonical `Returns 256 4` chain
     (`u ∈ {4, 16, 64, 128, 192, 224, 240, 248, 252, 254, 255}`):
     - `triple_seed_chain_to_four`: `Triple u 256 t → Triple 4 256 t` (unconditional).
     - `triple_seed_chain_ge_tower`: `Triple u 256 t → 2 ^ (2 ^ 2059) ≤ t` (unconditional).
     - `not_triple_seed_chain_65536`: `¬ Triple u 256 65536` (unconditional).
     - `triple_seed_chain_ge_greedy`: for any `Greedy v w x y z` (no `Leveled` needed),
       `Triple u 256 t → v ≤ t`.

**Honest scope:** Does not decide `Returns 65536 4` (for arbitrary `4 < i < 256` outside the
canonical `Returns 256 4` chain), does not determine `v`, and does not decide whether
`BOGainLimit.gainLimit` has a pointwise-least admitted chart.
-/

namespace LogicUnity.CrossRepo.GeminiMixedTripleCompose

open LogicUnity.TrackA LaverFBridge AppFiniteCriticalAction
open RealizeTapePointwise RealizeTapePointwise.Width
open RoadMixedMinima RoadMixedLeastSix RoadMixedSeedCriterion RoadStem256

/-! ## Section 1. General Left-Composition Laws for `Triple`, `TripleChain`, and `Returns` -/

/-- **Left-composition law for `Triple` (unconditional):**
if `c < i < e`, `Triple c i e`, and `Triple i e t`, then `Triple c e t`. -/
theorem Triple.compose_left {c i e t : ℕ}
    (hci : c < i) (hie : i < e)
    (h1 : Triple c i e) (h2 : Triple i e t) : Triple c e t := by
  have het : e < t := by
    have hgap := RealizeTapeGaps.triple hie h2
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

/-- A finite chain of `Triple` steps with common endpoint `e`, starting at `c` and reaching `x`. -/
inductive TripleChain (e : ℕ) : ℕ → ℕ → Prop
  | refl {c : ℕ} : TripleChain e c c
  | step {c i x : ℕ} : c < i → Triple c i e → TripleChain e i x → TripleChain e c x

theorem TripleChain.le {e c x : ℕ} (h : TripleChain e c x) : c ≤ x := by
  induction h with
  | refl => exact le_rfl
  | step hci _ _ ih => exact hci.le.trans ih

theorem TripleChain.trans {e c x y : ℕ}
    (h1 : TripleChain e c x) (h2 : TripleChain e x y) : TripleChain e c y := by
  induction h1 with
  | refl => exact h2
  | step hci htr _ ih => exact .step hci htr (ih h2)

/-- Iterated left-composition along any `TripleChain` ending at `e`. -/
theorem TripleChain.compose_triple {e c x t : ℕ}
    (hch : TripleChain e c x) (hxe : x < e) (htr : Triple x e t) : Triple c e t := by
  induction hch with
  | refl => exact htr
  | step hci h1 hrest ih =>
    exact Triple.compose_left hci (hrest.le.trans_lt hxe) h1 (ih hxe htr)

/-- Transporting a `TripleChain` along a finite-table word `f`. -/
theorem TripleChain.transport {N e c x : ℕ} {f : LTerm}
    (hch : TripleChain e c x) (hxe : x < e) (heN : e < N) (hfN : actN N f e < N) :
    TripleChain (actN N f e) (actN N f c) (actN N f x) := by
  induction hch with
  | refl => exact .refl
  | @step c i x hci htr hrest ih =>
    have hie : i < e := hrest.le.trans_lt hxe
    have hfc : actN N f c < N := (actN_mono N f (hci.trans hie).le).trans_lt hfN
    exact .step (actN_strict_active hci hfc)
      (htr.transport hci hie heN hfN) (ih hxe)

/-- Every `Returns e c` witness yields a `TripleChain e c (e - 1)`. -/
theorem Returns.toTripleChain {e c : ℕ} (h : Returns e c) : TripleChain e c (e - 1) := by
  induction h with
  | @last c =>
    rw [Nat.add_sub_cancel]
    exact .refl
  | @step c x y hcx htr _ ih =>
    exact .step hcx htr ih

/-- **Left-composition law for `Returns` (unconditional):**
any `Returns e c` chain transfers a triple `Triple (e - 1) e t` back to `Triple c e t`. -/
theorem Returns.compose_triple {e c t : ℕ}
    (h : Returns e c) (htr : Triple (e - 1) e t) : Triple c e t :=
  (Returns.toTripleChain h).compose_triple (by have := h.lt; omega) htr

/-- Canonical `TripleChain` nodes inside `Returns (2 ^ n) 0`:
for all `n : ℕ` and `k ≤ n`, `TripleChain (2 ^ n) 0 (2 ^ n - 2 ^ k)`. -/
theorem tripleChain_pow : ∀ (n k : ℕ), k ≤ n → TripleChain (2 ^ n) 0 (2 ^ n - 2 ^ k)
  | 0, k, hk => by
    have : k = 0 := by omega
    subst this
    simpa using (TripleChain.refl (e := 1) (c := 0))
  | n + 1, k, hk => by
    rcases hk.eq_or_lt with rfl | hlt
    · simpa using (TripleChain.refl (e := 2 ^ (n + 1)) (c := 0))
    · have hk' : k ≤ n := by omega
      have ih := tripleChain_pow n k hk'
      have hpow_pos : 0 < 2 ^ k := Nat.two_pow_pos k
      have hpow_le : 2 ^ k ≤ 2 ^ n := Nat.pow_le_pow_right (by decide) hk'
      have hsub_lt : 2 ^ n - 2 ^ k < 2 ^ n := by omega
      have hact := (returns_pow n).actions
      set N := 2 * 2 ^ n + 1
      set f := jumpWord (2 ^ n)
      have h0 : actN N f 0 = 2 ^ n := hact.2.1
      have hy : actN N f (2 ^ n) = 2 * 2 ^ n := hact.2.2
      have hshift : actN N f (2 ^ n - 2 ^ k) = 2 ^ n + (2 ^ n - 2 ^ k) :=
        shift_interval h0 hy (Nat.lt_succ_self _) hsub_lt.le
      have htr := ih.transport (N := N) (f := f) hsub_lt (by omega) (by rw [hy]; omega)
      rw [h0, hy, hshift] at htr
      have he1 : 2 * 2 ^ n = 2 ^ (n + 1) := by rw [pow_succ, Nat.mul_comm]
      have he2 : 2 ^ n + (2 ^ n - 2 ^ k) = 2 ^ (n + 1) - 2 ^ k := by omega
      rw [he1, he2] at htr
      exact .step (Nat.two_pow_pos n) (jump_pow n) htr

/-! ## Section 2. Refutation of `Returns 16 2`, `Returns 16 3` and Exact `Returns y 2` below `65536` -/

/-- Unconditional unit triple `2 ↦ 3 ↦ 4`, obtained by sliding `0 ↦ 1 ↦ 2` by `2`. -/
theorem triple_two_three_four : Triple 2 3 4 := by
  have hs : Slide 2 (2 ^ 1) := Slide.divides (by decide)
  have h0 : Triple 0 1 2 := by simpa using jump_pow 0
  simpa using hs.triple h0 (by decide) (by decide) (by decide)

/-- Unconditional `Returns 4 2`. -/
theorem returns_four_two : Returns 4 2 :=
  .step (by decide : 2 < 3) triple_two_three_four .last

/-- Unconditional `Returns 4 1`. -/
theorem returns_four_one : Returns 4 1 :=
  .step (by decide : 1 < 2) gen_triple returns_four_two

/-- Every triple `3 ↦ 4 ↦ t` composes with `2 ↦ 3 ↦ 4` to give `2 ↦ 4 ↦ t`. -/
theorem triple_three_four_to_two_four {t : ℕ} (h : Triple 3 4 t) : Triple 2 4 t :=
  Triple.compose_left (by decide) (by decide) triple_two_three_four h

/-- **Sharp unconditional lower bound on `Triple 3 4 t`:** every `t` with `Triple 3 4 t`
satisfies `256 ≤ t`. -/
theorem triple_three_four_ge_256 {t : ℕ} (h : Triple 3 4 t) : 256 ≤ t :=
  RoadMixedMinima.triple_256 (triple_three_four_to_two_four h)

/-- In particular, `Triple 3 4 16` is impossible. -/
theorem not_triple_three_four_16 : ¬ Triple 3 4 16 := by
  intro h
  have := triple_three_four_ge_256 h
  omega

/-- Strict square barrier for a single `Triple` crossing a `Returns (2 ^ n) 1` power of two. -/
theorem triple_strict_square_barrier {n i j y : ℕ} (hq : Returns (2 ^ n) 1)
    (hi0 : 0 < i) (hiq : i < 2 ^ n) (hqj : 2 ^ n < j) (htr : Triple i j y) :
    2 ^ n * 2 ^ n < y := by
  have hjy : j < y := by
    have hgap := RealizeTapeGaps.triple (hiq.trans hqj) htr
    omega
  let N := y + 1
  have hyN : y < N := Nat.lt_succ_self y
  have hjN : j < N := hjy.trans hyN
  have hiN : i < N := (hiq.trans hqj).trans hjN
  obtain ⟨w, hws, _, hwj⟩ := (triple_iff hiN hjN hyN).mp htr
  have hw0 : actN N w 0 = 0 := actN_fix (by omega)
  have hwq_lt_y : actN N w (2 ^ n) < y := by
    rw [← hwj]
    exact actN_strict_active hqj ((actN_mono N w hqj.le).trans_lt (hwj.trans_lt hyN))
  have hsq := (Slide.zero (2 ^ n)).square hq w
    (by rw [Nat.zero_add, hws]; exact hiq)
    (by rw [Nat.zero_add, hw0]; exact Nat.two_pow_pos n)
    (by rw [Nat.zero_add]; exact hwq_lt_y.trans hyN)
  rw [Nat.zero_add, Nat.zero_add] at hsq
  exact lt_of_le_of_lt hsq hwq_lt_y

/-- General square barrier for `Returns y c` crossing `2 ^ n`. -/
theorem returns_square_barrier {n c y : ℕ} (hq : Returns (2 ^ n) 1)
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

/-- Exact square-crossing law: `Returns (2 ^ n * 2 ^ n) c` (`0 < c < 2 ^ n`) must cross `2 ^ n`
via an exact `Triple i (2 ^ n) (2 ^ n * 2 ^ n)` with `c ≤ i < 2 ^ n`. -/
theorem returns_square_exact_crossing {n c : ℕ} (hq : Returns (2 ^ n) 1)
    (hc0 : 0 < c) (hcq : c < 2 ^ n) (hy : Returns (2 ^ n * 2 ^ n) c) :
    ∃ i, c ≤ i ∧ i < 2 ^ n ∧ Triple i (2 ^ n) (2 ^ n * 2 ^ n) := by
  generalize hY : 2 ^ n * 2 ^ n = Y at hy
  induction hy with
  | @last c =>
    have h2 : 2 ≤ 2 ^ n := by omega
    nlinarith
  | @step c x Y hcx htr hrest ih =>
    subst hY
    rcases lt_trichotomy x (2 ^ n) with hx | rfl | hx
    · obtain ⟨i, hxi, hiq, htri⟩ := ih (hc0.trans hcx) hx rfl
      exact ⟨i, hcx.le.trans hxi, hiq, htri⟩
    · exact ⟨c, le_rfl, hcq, htr⟩
    · exfalso
      have hlt := triple_strict_square_barrier hq hc0 hcq hx htr
      omega

/-- **`Returns 16 2` is false (unconditional, no computation).** -/
theorem not_returns_16_two : ¬ Returns 16 2 := by
  intro h
  obtain ⟨i, hi2, hi4, htr⟩ :=
    returns_square_exact_crossing (n := 2) (c := 2) returns_four_one (by decide) (by decide) h
  rcases show i = 2 ∨ i = 3 by omega with rfl | rfl
  · have := RoadMixedMinima.triple_256 htr
    omega
  · exact not_triple_three_four_16 htr

/-- **`Returns 16 3` is false (unconditional, no computation).** -/
theorem not_returns_16_three : ¬ Returns 16 3 := by
  intro h
  obtain ⟨i, hi3, hi4, htr⟩ :=
    returns_square_exact_crossing (n := 2) (c := 3) returns_four_one (by decide) (by decide) h
  have : i = 3 := by omega
  subst this
  exact not_triple_three_four_16 htr

/-! ## Section 3. Canonical `Returns 256 4` Chain, Exact `Returns y 2` below `65536`, and Seed-Chain Lower Bounds -/

/-- Unconditional `Triple 4 16 256`, extracted from `RoadStem256.top_row`. -/
theorem triple_four_16_256 : Triple 4 16 256 := by
  obtain ⟨_, h4, h16, _⟩ := RoadStem256.top_row
  have heq : RoadStem256.W 65520 = pairWord 4 16 := rfl
  have hsig : sigN 257 (RoadStem256.W 65520) = 4 := by
    rw [heq]
    exact (pair_actions (show 4 < 16 by decide) (by decide)).1
  exact (triple_iff (N := 257) (by decide) (by decide) (by decide)).mpr
    ⟨RoadStem256.W 65520, hsig, h4, h16⟩

/-- Action of `pairWord 1 4` on `1, 2, 4` at level `17` (`1 ↦ 4, 2 ↦ 8, 4 ↦ 16`). -/
private theorem pairWord_1_4_act :
    actN 17 (pairWord 1 4) 1 = 4 ∧
    actN 17 (pairWord 1 4) 2 = 8 ∧
    actN 17 (pairWord 1 4) 4 = 16 := by
  have hsq := Width.pair_square (q := 4) ⟨2, rfl⟩ returns_four_one
  have hs : sigN 17 (pairWord 1 4) = 1 := hsq.1
  have h1 : actN 17 (pairWord 1 4) 1 = 4 := hsq.2.1
  have h4 : actN 17 (pairWord 1 4) 4 = 16 := hsq.2.2
  have h0 : actN 17 (pairWord 1 4) 0 = 0 := actN_fix (by rw [hs]; decide)
  have hstep1 : 8 ≤ actN 17 (pairWord 1 4) 2 := by
    have h012 : Triple 0 1 2 := by simpa using jump_pow 0
    have htr := h012.transport (f := pairWord 1 4) (N := 17)
      (by decide) (by decide) (by decide)
      ((actN_mono 17 (pairWord 1 4) (by decide : 2 ≤ 4)).trans_lt (by rw [h4]; decide))
    rw [h0, h1] at htr
    have hgap := RealizeTapeGaps.triple (by decide : 0 < 4) htr
    omega
  have hstep2 : 2 * actN 17 (pairWord 1 4) 2 ≤ 16 := by
    have h024 : Triple 0 2 4 := by simpa using jump_pow 1
    have htr := h024.transport (f := pairWord 1 4) (N := 17)
      (by decide) (by decide) (by decide) (by rw [h4]; decide)
    rw [h0, h4] at htr
    have hpos : 0 < actN 17 (pairWord 1 4) 2 := by omega
    have hgap := RealizeTapeGaps.triple hpos htr
    omega
  exact ⟨h1, by omega, h4⟩

/-- Unconditional `Triple 4 8 16`, obtained by transporting `Triple 1 2 4` via `pairWord 1 4`. -/
theorem triple_four_8_16 : Triple 4 8 16 := by
  obtain ⟨h1, h2, h4⟩ := pairWord_1_4_act
  have htr := gen_triple.transport (f := pairWord 1 4) (N := 17)
    (by decide) (by decide) (by decide) (by rw [h4]; decide)
  rwa [h1, h2, h4] at htr

/-- Action of `pairWord 1 16` on `1, 2, 4, 8, 16` at level `257` (`2^j ↦ 16 * 2^j`). -/
private theorem pairWord_1_16_act :
    actN 257 (pairWord 1 16) 1 = 16 ∧
    actN 257 (pairWord 1 16) 4 = 64 ∧
    actN 257 (pairWord 1 16) 8 = 128 ∧
    actN 257 (pairWord 1 16) 16 = 256 := by
  have hr16 : Returns 16 1 := returns_sixteen Four.jump
  have hsq := Width.pair_square (q := 16) ⟨4, rfl⟩ hr16
  have hs : sigN 257 (pairWord 1 16) = 1 := hsq.1
  have h1 : actN 257 (pairWord 1 16) 1 = 16 := hsq.2.1
  have h16 : actN 257 (pairWord 1 16) 16 = 256 := hsq.2.2
  have h0 : actN 257 (pairWord 1 16) 0 = 0 := actN_fix (by rw [hs]; decide)
  have hstep : ∀ j < 4, 2 * actN 257 (pairWord 1 16) (2 ^ j) ≤
      actN 257 (pairWord 1 16) (2 ^ (j + 1)) := by
    intro j hj
    have hle : 2 ^ (j + 1) ≤ 16 :=
      (Nat.pow_le_pow_right (by decide) hj).trans (by decide)
    have hlt : actN 257 (pairWord 1 16) (2 ^ (j + 1)) < 257 :=
      (actN_mono 257 (pairWord 1 16) hle).trans_lt (by rw [h16]; decide)
    have htr := (jump_pow j).transport (f := pairWord 1 16) (N := 257)
      (Nat.two_pow_pos j) (Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self j))
      (by omega) hlt
    rw [h0] at htr
    have hpos : 0 < actN 257 (pairWord 1 16) (2 ^ j) := by
      have := actN_mono 257 (pairWord 1 16) (Nat.one_le_two_pow (n := j))
      rw [h1] at this
      omega
    have hgap := RealizeTapeGaps.triple hpos htr
    omega
  have s0 := hstep 0 (by decide)
  have s1 := hstep 1 (by decide)
  have s2 := hstep 2 (by decide)
  have s3 := hstep 3 (by decide)
  norm_num at s0 s1 s2 s3
  rw [h1] at s0
  rw [h16] at s3
  exact ⟨h1, by omega, by omega, h16⟩

/-- Unconditional `Triple 16 64 256`. -/
theorem triple_16_64_256 : Triple 16 64 256 := by
  obtain ⟨h1, h4, _, h16⟩ := pairWord_1_16_act
  have htr := Four.jump.transport (f := pairWord 1 16) (N := 257)
    (by decide) (by decide) (by decide) (by rw [h16]; decide)
  rwa [h1, h4, h16] at htr

/-- Unconditional `Triple 64 128 256`. -/
theorem triple_64_128_256 : Triple 64 128 256 := by
  obtain ⟨_, h4, h8, h16⟩ := pairWord_1_16_act
  have htr := triple_four_8_16.transport (f := pairWord 1 16) (N := 257)
    (by decide) (by decide) (by decide) (by rw [h16]; decide)
  rwa [h4, h8, h16] at htr

/-- Unconditional `Returns 256 16`, `Returns 256 4`, `Returns 256 2`, and `Returns 256 1`. -/
theorem returns_256_16 : Returns 256 16 :=
  .step (by decide : 16 < 64) triple_16_64_256
    (.step (by decide : 64 < 128) triple_64_128_256 (by simpa using (returns_pow 7).upper))

theorem returns_256_four : Returns 256 4 :=
  .step (by decide : 4 < 16) triple_four_16_256 returns_256_16

theorem returns_256_two : Returns 256 2 :=
  .step (by decide : 2 < 4) RoadStem256.triple_two_four returns_256_four

theorem returns_256_one : Returns 256 1 :=
  .step (by decide : 1 < 16)
    (by simpa using square_jump (q := 16) ⟨4, rfl⟩ (returns_sixteen Four.jump))
    returns_256_16

/-- **Exact classification of `Returns y 2` below `65536` (unconditional):**
for every `y < 65536`, `Returns y 2` holds if and only if `y ∈ {3, 4, 256}`. -/
theorem returns_two_lt_65536_iff {y : ℕ} (hy : y < 65536) :
    Returns y 2 ↔ y = 3 ∨ y = 4 ∨ y = 256 := by
  constructor
  · intro h
    have hlt := h.lt
    rcases show y = 3 ∨ y = 4 ∨ (4 < y ∧ y < 16) ∨ y = 16 ∨ (16 < y ∧ y < 256) ∨
        y = 256 ∨ (256 < y ∧ y < 65536) by omega with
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
      have := returns_square_barrier (n := 8) returns_256_one (by decide) (by decide) h1 h
      omega
  · rintro (rfl | rfl | rfl)
    · exact .last
    · exact returns_four_two
    · exact returns_256_two

/-- Canonical `TripleChain 256 128 (256 - 2 ^ k)` for all `k ≤ 7`
(`128, 192, 224, 240, 248, 252, 254, 255`). -/
theorem tripleChain_256_128_nodes {k : ℕ} (hk : k ≤ 7) :
    TripleChain 256 128 (256 - 2 ^ k) := by
  have hch := tripleChain_pow 7 k hk
  have hpow_le : 2 ^ k ≤ 128 := (Nat.pow_le_pow_right (by decide) hk).trans (by decide)
  have hpow_pos : 0 < 2 ^ k := Nat.two_pow_pos k
  have hsub_lt : 128 - 2 ^ k < 128 := by omega
  have hact := (returns_pow 7).actions
  have h0 : actN 257 (jumpWord 128) 0 = 128 := by simpa using hact.2.1
  have hy : actN 257 (jumpWord 128) 128 = 256 := by simpa using hact.2.2
  have hshift : actN 257 (jumpWord 128) (128 - 2 ^ k) = 128 + (128 - 2 ^ k) :=
    shift_interval h0 hy (by decide) hsub_lt.le
  have htr := hch.transport (N := 257) (f := jumpWord 128) (by simp)
    (by decide) (by rw [show (2 ^ 7 : ℕ) = 128 by decide, hy]; decide)
  rw [show (2 ^ 7 : ℕ) = 128 by decide, h0, hy, hshift] at htr
  have heq : 128 + (128 - 2 ^ k) = 256 - 2 ^ k := by omega
  rwa [heq] at htr

/-- The 11 canonical nodes of the `Returns 256 4` chain:
`4, 16, 64, 128, 192, 224, 240, 248, 252, 254, 255`. -/
def IsSeedChainNode (u : ℕ) : Prop :=
  u = 4 ∨ u = 16 ∨ u = 64 ∨ ∃ k ≤ 7, u = 256 - 2 ^ k

theorem IsSeedChainNode.lt_256 {u : ℕ} (hu : IsSeedChainNode u) : u < 256 := by
  rcases hu with rfl | rfl | rfl | ⟨k, hk, rfl⟩
  · decide
  · decide
  · decide
  · have := Nat.two_pow_pos k
    omega

/-- Every canonical `Returns 256 4` chain node is reached from `4` by a `TripleChain` at `256`. -/
theorem tripleChain_256_four_of_node {u : ℕ} (hu : IsSeedChainNode u) :
    TripleChain 256 4 u := by
  have h4_16 : TripleChain 256 4 16 := .step (by decide) triple_four_16_256 .refl
  have h16_64 : TripleChain 256 16 64 := .step (by decide) triple_16_64_256 .refl
  have h64_128 : TripleChain 256 64 128 := .step (by decide) triple_64_128_256 .refl
  rcases hu with rfl | rfl | rfl | ⟨k, hk, rfl⟩
  · exact .refl
  · exact h4_16
  · exact h4_16.trans h16_64
  · exact (h4_16.trans (h16_64.trans h64_128)).trans (tripleChain_256_128_nodes hk)

/-- **Seed-chain triple transfer (unconditional):**
for every node `u ∈ {4, 16, 64, 128, 192, 224, 240, 248, 252, 254, 255}`,
`Triple u 256 t` implies `Triple 4 256 t`. -/
theorem triple_seed_chain_to_four {u t : ℕ} (hu : IsSeedChainNode u)
    (htr : Triple u 256 t) : Triple 4 256 t :=
  (tripleChain_256_four_of_node hu).compose_triple hu.lt_256 htr

/-- **Seed-chain double-exponential lower bound (unconditional, no `Leveled`):**
for every canonical `Returns 256 4` chain node `u`, `Triple u 256 t` forces `2 ^ (2 ^ 2059) ≤ t`. -/
theorem triple_seed_chain_ge_tower {u t : ℕ} (hu : IsSeedChainNode u)
    (htr : Triple u 256 t) : 2 ^ (2 ^ 2059) ≤ t :=
  four_far RoadStem256.triple_two_four (triple_seed_chain_to_four hu htr)

private theorem lt_two_pow_two_pow_of_four_lt {m : ℕ} (hm : 4 < m) :
    65536 < 2 ^ (2 ^ m) := by
  have h1 : 16 < 2 ^ m :=
    lt_of_eq_of_lt (rfl : (16 : ℕ) = 2 ^ 4) (Nat.pow_lt_pow_right (by decide : 1 < 2) hm)
  exact lt_of_eq_of_lt (rfl : (65536 : ℕ) = 2 ^ 16) (Nat.pow_lt_pow_right (by decide : 1 < 2) h1)

/-- **Obstruction to `Returns 65536 4` on all 11 canonical `Returns 256 4` nodes (unconditional):**
no `u ∈ {4, 16, 64, 128, 192, 224, 240, 248, 252, 254, 255}` satisfies `Triple u 256 65536`. -/
theorem not_triple_seed_chain_65536 {u : ℕ} (hu : IsSeedChainNode u) :
    ¬ Triple u 256 65536 := by
  intro htr
  exact not_le_of_gt (lt_two_pow_two_pow_of_four_lt (by decide : 4 < 2059))
    (triple_seed_chain_ge_tower hu htr)

/-- For any `Greedy v w x y z` chart of the seed (no `Leveled` hypothesis needed),
every triple `Triple u 256 t` from a canonical `Returns 256 4` chain node `u`
is bounded below by the greedy sixth entry `v`. -/
theorem triple_seed_chain_ge_greedy {v w x y z u t : ℕ}
    (g : Greedy v w x y z) (hu : IsSeedChainNode u)
    (htr : Triple u 256 t) : v ≤ t :=
  g.six_le t (triple_seed_chain_to_four hu htr)

end LogicUnity.CrossRepo.GeminiMixedTripleCompose

#print axioms LogicUnity.CrossRepo.GeminiMixedTripleCompose.Triple.compose_left
#print axioms LogicUnity.CrossRepo.GeminiMixedTripleCompose.TripleChain.compose_triple
#print axioms LogicUnity.CrossRepo.GeminiMixedTripleCompose.Returns.compose_triple
#print axioms LogicUnity.CrossRepo.GeminiMixedTripleCompose.tripleChain_pow
#print axioms LogicUnity.CrossRepo.GeminiMixedTripleCompose.triple_three_four_ge_256
#print axioms LogicUnity.CrossRepo.GeminiMixedTripleCompose.not_returns_16_two
#print axioms LogicUnity.CrossRepo.GeminiMixedTripleCompose.not_returns_16_three
#print axioms LogicUnity.CrossRepo.GeminiMixedTripleCompose.returns_two_lt_65536_iff
#print axioms LogicUnity.CrossRepo.GeminiMixedTripleCompose.triple_seed_chain_to_four
#print axioms LogicUnity.CrossRepo.GeminiMixedTripleCompose.triple_seed_chain_ge_tower
#print axioms LogicUnity.CrossRepo.GeminiMixedTripleCompose.not_triple_seed_chain_65536
#print axioms LogicUnity.CrossRepo.GeminiMixedTripleCompose.triple_seed_chain_ge_greedy
