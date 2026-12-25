import LogicUnity.CrossRepo.RoadStem256
import LogicUnity.CrossRepo.RoadMixedMinimaResidualColumns

/-!
# Row 11 (`MIXED-MINIMA`): Exact `Triple 3 4 t` Threshold, Proof of `Returns 256 3`, and Unconditional Classification of `Returns y 3` Below `2^(2^2059)`

Settles the open question of `Returns 256 3` in the affirmative unconditionally:

1. **Eighth left power at height 257 (`orbit8`, `triple_three_four_256`):**
   Following the `succ_act` chain of `RoadStem256.left_powers` from `W 12` down to `W 8 = shiftWord 7`
   shows `sigN 257 (W 8) = 3`, `actN 257 (W 8) 3 = 4`, and `actN 257 (W 8) 4 = 256`, witnessing
   `Triple 3 4 256`.
2. **Exact sharp threshold for `Triple 3 4 t` (`triple_three_four_iff`):**
   Combining `Triple 3 4 256` with `Triple.raise` (upper direction) and left-composition against
   `Triple 2 3 4` plus `RoadMixedMinima.triple_256` (lower direction) yields
   `Triple 3 4 t ↔ 256 ≤ t`.
3. **Unconditional proof of `Returns 256 3` (`returns_256_three`):**
   Transporting `Returns 16 1` along `pairWord 1 16` yields `Returns 256 16`; prepending
   `Triple 4 16 256` (from `RoadStem256.top_row`) yields `Returns 256 4`; prepending
   `Triple 3 4 256` yields `Returns 256 3`.
4. **Exact unconditional classification of `Returns y 3` below `2 ^ (2 ^ 2059)`
   (`returns_three_iff_lt_tower`):**
   - `y = 4` holds by `Returns.last`; `y = 256` holds by `returns_256_three`.
   - `4 < y < 16` and `16 < y < 256` are ruled out by `Returns.no_square_cross` at `2^2 = 4` and
     `2^4 = 16`.
   - `y = 16` (`not_returns_16_three`) is ruled out because any `Returns 16 3` step `3 ↦ x ↦ 16`
     must have `x = 4` (giving `Triple 3 4 16`, contradicting `256 ≤ 16`) or `4 < x` (giving
     `16 < 16` by `Slide.square` at `2^2 = 4`).
   - `256 < y < 2 ^ (2 ^ 2059)` (`returns_three_gt_256_far`) is ruled out by pulling the first
     `256`-crossing step `Triple i j y` (`3 ≤ i < 256 ≤ j`) back to either `Triple 2 x t` with
     `256 < x, t ≤ y` (case `i = 3`, feeding `Chain 2 4 2 t` into `RoadMixedMinima.Chain.column_count`)
     or `Triple 4 x t` with `256 ≤ x, t ≤ y` (case `4 ≤ i < 256`, via `returns_pullback_ge` on
     `Returns 256 4`, feeding `RoadMixedMinima.four_far`).
-/

namespace LogicUnity.CrossRepo.GeminiMixedReturnsThreeLtTower

open LogicUnity.TrackA LaverFBridge AppFiniteCriticalAction
open RealizeTapePointwise RealizeTapePointwise.Width
open RoadStem256 RoadMixedMinima

/-! ## Section 1: Eighth Left Power at Height 257 and Exact `Triple 3 4 t` Threshold -/

/-- The eighth left power `W 8 = shiftWord 7` has critical index `3` and sends `3 ↦ 4 ↦ 256`
at height `257`. -/
theorem orbit8 :
    sigN 257 (W 8) = 3 ∧ actN 257 (W 8) 3 = 4 ∧ actN 257 (W 8) 4 = 256 := by
  obtain ⟨c, g₀, g₁, g₂, _⟩ := generator_small (N := 257) (by decide)
  obtain ⟨_, o₂, o₄⟩ := RoadStem256.orbit12
  have s8 : sigN 257 (W 8) = 3 :=
    (pair_actions (N := 257) (show 3 < 4 by decide) (by decide)).1
  have p8 : actN 257 (W 8) 3 = 4 :=
    (pair_actions (N := 257) (show 3 < 4 by decide) (by decide)).2
  have x₀ : actN 257 (W 8) 0 = 0 := actN_fix (by rw [s8]; decide)
  have x₁ : actN 257 (W 8) 1 = 1 := actN_fix (by rw [s8]; decide)
  have x₂ : actN 257 (W 8) 2 = 2 := actN_fix (by rw [s8]; decide)
  have b₀ := succ_act (N := 257) (n := 8) (by decide) 0
  rw [x₀, g₀, x₁] at b₀
  have b₁ := succ_act (N := 257) (n := 8) (by decide) 1
  rw [x₁, g₁, x₂] at b₁
  have b₂ := succ_act (N := 257) (n := 8) (by decide) 2
  rw [x₂, g₂] at b₂
  have s10 := succ_sig (N := 257) (n := 9) (by decide)
  rw [c, b₀] at s10
  have d₀ : actN 257 (W 10) 0 = 0 := actN_fix (by rw [s10]; decide)
  have d₁ := succ_act (N := 257) (n := 9) (by decide) 0
  rw [b₀, g₀, b₁] at d₁
  have d₂ := succ_act (N := 257) (n := 9) (by decide) 1
  rw [b₁, g₁] at d₂
  have e₀ := succ_act (N := 257) (n := 10) (by decide) 0
  rw [d₀, g₀, d₁] at e₀
  have e₂ := succ_act (N := 257) (n := 10) (by decide) 1
  rw [d₁, g₁] at e₂
  have f₁ := succ_act (N := 257) (n := 11) (by decide) 0
  rw [e₀, o₂, g₀] at f₁
  have f₂ := succ_act (N := 257) (n := 11) (by decide) 1
  rw [← f₁, o₄, g₁] at f₂
  refine ⟨s8, p8, ?_⟩
  rw [← b₂, ← d₂, ← e₂, ← f₂]

/-- `Triple 3 4 256` holds unconditionally, witnessed by `W 8 = shiftWord 7` at height `257`. -/
theorem triple_three_four_256 : Triple 3 4 256 :=
  (triple_iff (N := 257) (by decide) (by decide) (by decide)).mpr ⟨W 8, orbit8⟩

/-- Elementary left-composition of triples: `Triple c i e` and `Triple i e t` yield `Triple c e t`. -/
theorem triple_compose_left {c i e t : ℕ}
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

/-- `Triple 2 3 4` (from `Slide.pow 1` applied to `Triple 0 1 2`). -/
private theorem triple_two_three_four : Triple 2 3 4 := by
  obtain ⟨c, g₀, g₁, _, _⟩ := generator_small (N := 9) (by decide)
  have h012 : Triple 0 1 2 :=
    (triple_iff (N := 9) (by decide) (by decide) (by decide)).mpr ⟨.gen, c, g₀, g₁⟩
  simpa using (Slide.pow 1).triple h012 (by decide)

/-- Every `t` with `Triple 3 4 t` satisfies `256 ≤ t`. -/
theorem triple_three_four_ge_256 {t : ℕ} (h : Triple 3 4 t) : 256 ≤ t :=
  RoadMixedMinima.triple_256 (triple_compose_left (by decide) (by decide) triple_two_three_four h)

/-- **Exact sharp threshold for `Triple 3 4 t` (unconditional):**
`Triple 3 4 t` holds if and only if `256 ≤ t`. -/
theorem triple_three_four_iff {t : ℕ} : Triple 3 4 t ↔ 256 ≤ t :=
  ⟨triple_three_four_ge_256,
   fun ht => triple_three_four_256.raise (by decide) (by decide) ht⟩

/-! ## Section 2: Unconditional Proof of `Returns 256 4` and `Returns 256 3` -/

/-- `Returns 256 16` holds unconditionally by transporting `Reaches 16 1 8` along
`pairWord 1 16` and finishing with `(returns_pow 7).upper : Returns 256 128`. -/
theorem returns_256_sixteen : Returns 256 16 := by
  obtain ⟨k, ek, h16⟩ := half_route 2
  have hk : k = 3 := by
    rw [tower] at ek
    have : 2 * 2 ^ k = 2 * 2 ^ 3 := ek.symm
    exact Nat.pow_right_injective (by decide) (Nat.eq_of_mul_eq_mul_left (by decide) this)
  subst hk
  have hr16 : Returns 16 1 := by simpa [tower] using returns_tower 2
  obtain ⟨c, p, q⟩ := Width.pair_square (q := 16) ⟨4, rfl⟩ hr16
  have y : 256 < Width.level 16 := by decide
  have e := half_square (x := 8) (N := Width.level 16) (f := pairWord 1 16) ⟨3, rfl⟩
    (actN_fix (by rw [c]; decide)) p q y
  have h16' : Reaches 16 1 8 := h16
  have t := h16'.transport (q.trans_lt y)
  rw [q, p, e] at t
  exact t.finish (returns_pow 7).upper

set_option exponentiation.threshold 300 in
/-- `Triple 4 16 256` extracted from `RoadStem256.top_row` (`W 65520` at height `257`). -/
theorem triple_four_sixteen_256 : Triple 4 16 256 := by
  obtain ⟨_, a4, a16, _⟩ := RoadStem256.top_row
  have hbig : 65520 ≤ 2 ^ 257 :=
    le_trans (by norm_num : 65520 ≤ 2 ^ 16)
      (Nat.pow_le_pow_right (by decide) (by decide : 16 ≤ 257))
  have hs : sigN 257 (W 65520) = 4 :=
    sig_num (N := 257) (y := 65520) ⟨by decide, hbig⟩ (by decide) (by norm_num) (by norm_num)
  exact (triple_iff (N := 257) (by decide) (by decide) (by decide)).mpr ⟨W 65520, hs, a4, a16⟩

/-- `Returns 256 4` holds unconditionally. -/
theorem returns_256_four : Returns 256 4 :=
  .step (by decide) triple_four_sixteen_256 returns_256_sixteen

/-- **`Returns 256 3` holds unconditionally.** -/
theorem returns_256_three : Returns 256 3 :=
  .step (by decide) triple_three_four_256 returns_256_four

/-! ## Section 3: Refutation of `Returns 16 3` -/

private theorem triple_strict_square_barrier {n c x y : ℕ} (hq : Returns (2 ^ n) 1)
    (hc0 : 0 < c) (hcq : c < 2 ^ n) (hqx : 2 ^ n < x) (htr : Triple c x y) :
    2 ^ n * 2 ^ n < y := by
  have hcx : c < x := hcq.trans hqx
  have hxy : x < y := by
    have := RealizeTapeGaps.triple hcx htr
    omega
  let N := y + 1
  have hyN : y < N := Nat.lt_succ_self y
  have hxN : x < N := hxy.trans hyN
  have hcN : c < N := hcx.trans hxN
  obtain ⟨w, hws, _, hwx⟩ := (triple_iff hcN hxN hyN).mp htr
  have hw0 : actN N w 0 = 0 := actN_fix (by omega)
  have hwq_lt_y : actN N w (2 ^ n) < y := by
    rw [← hwx]
    exact actN_strict_active hqx ((actN_mono N w hqx.le).trans_lt (hwx ▸ hyN))
  have hsq := (Slide.zero (2 ^ n)).square hq w
    (by rw [Nat.zero_add, hws]; exact hcq)
    (by rw [Nat.zero_add, hw0]; exact Nat.two_pow_pos n)
    (by rw [Nat.zero_add]; exact hwq_lt_y.trans hyN)
  rw [Nat.zero_add, Nat.zero_add] at hsq
  exact lt_of_le_of_lt hsq hwq_lt_y

/-- `Returns 16 3` is false unconditionally. -/
theorem not_returns_16_three : ¬ Returns 16 3 := by
  intro h
  cases h with
  | @step _ x _ h3x htr _ =>
    rcases lt_or_eq_of_le (show 4 ≤ x by omega) with hgt | rfl
    · have := triple_strict_square_barrier (n := 2) returns_four (by decide) (by decide) hgt htr
      omega
    · have := triple_three_four_ge_256 htr
      omega

/-! ## Section 4: Unconditional `2 ^ (2 ^ 2059)` Barrier for `Returns y 3` Above `256` -/

/-- Unconditional left-pullback below `b`: given `Triple a b q` and `Triple i j y` with
`a < i < b < q ≤ j`, conjugating the witness of `Triple a b q` by the witness of `Triple i j y`
at level `y + 1` produces `Triple a x t` with `q < x` and `t ≤ y`. -/
theorem triple_pullback_below {a b q i j y : ℕ}
    (hab : a < b) (hbq : b < q) (hai : a < i) (hib : i < b) (hqj : q ≤ j)
    (htr_abq : Triple a b q) (htr_ijy : Triple i j y) :
    ∃ x t, q < x ∧ t ≤ y ∧ Triple a x t := by
  have hij : i < j := (hib.trans hbq).trans_le hqj
  have hjy : j < y := by
    have := RealizeTapeGaps.triple hij htr_ijy
    omega
  let N := y + 1
  have hyN : y < N := Nat.lt_succ_self y
  have hjN : j < N := hjy.trans hyN
  have hqN : q < N := hqj.trans_lt hjN
  have hbN : b < N := hbq.trans hqN
  have hiN : i < N := hib.trans hbN
  have haN : a < N := hab.trans hbN
  obtain ⟨w, hws, hwa, hwb⟩ := (triple_iff haN hbN hqN).mp htr_abq
  obtain ⟨u, hus, hui, huj⟩ := (triple_iff hiN hjN hyN).mp htr_ijy
  have huq_le : actN N u q ≤ y := (actN_mono N u hqj).trans_eq huj
  have huq_ltN : actN N u q < N := huq_le.trans_lt hyN
  have hub_ltN : actN N u b < N := (actN_mono N u hbq.le).trans_lt huq_ltN
  have hq_lt_ub : q < actN N u b := by
    have hlt : actN N u i < actN N u b :=
      actN_strict_active hib ((actN_mono N u hib.le).trans_lt hub_ltN)
    rw [hui] at hlt
    exact hqj.trans_lt hlt
  have hua : actN N u a = a := actN_fix (by rw [hus]; exact hai)
  refine ⟨actN N u b, actN N u q, hq_lt_ub, huq_le, ?_⟩
  refine (triple_iff haN hub_ltN huq_ltN).mpr ⟨.dot u w, ?_, ?_, ?_⟩
  · rw [sigN_app, hws, hua]
  · have h := actN_app N u w a
    rw [hua, hwa] at h
    exact h
  · have h := actN_app N u w b
    rw [hwb] at h
    exact h

/-- Unconditional pullback at `b`: given `Triple a b q` and `Triple b j y` with `a < b < q ≤ j`,
conjugating gives `Triple a j t` with `t ≤ y`. -/
private theorem triple_pullback_at {a b q j y : ℕ}
    (hab : a < b) (hbq : b < q) (hqj : q ≤ j)
    (htr_abq : Triple a b q) (htr_bjy : Triple b j y) :
    ∃ t, t ≤ y ∧ Triple a j t := by
  have hbj : b < j := hbq.trans_le hqj
  have hjy : j < y := by
    have := RealizeTapeGaps.triple hbj htr_bjy
    omega
  let N := y + 1
  have hyN : y < N := Nat.lt_succ_self y
  have hjN : j < N := hjy.trans hyN
  have hqN : q < N := hqj.trans_lt hjN
  have hbN : b < N := hbq.trans hqN
  have haN : a < N := hab.trans hbN
  obtain ⟨w, hws, hwa, hwb⟩ := (triple_iff haN hbN hqN).mp htr_abq
  obtain ⟨u, hus, hub, huj⟩ := (triple_iff hbN hjN hyN).mp htr_bjy
  have huq_le : actN N u q ≤ y := (actN_mono N u hqj).trans_eq huj
  have huq_ltN : actN N u q < N := huq_le.trans_lt hyN
  have hua : actN N u a = a := actN_fix (by rw [hus]; exact hab)
  refine ⟨actN N u q, huq_le, ?_⟩
  refine (triple_iff haN hjN huq_ltN).mpr ⟨.dot u w, ?_, ?_, ?_⟩
  · rw [sigN_app, hws, hua]
  · have h := actN_app N u w a
    rw [hua, hwa, hub] at h
    exact h
  · have h := actN_app N u w b
    rw [hub, hwb] at h
    exact h

/-- Unconditional `Returns`-pullback: if `Returns q b` and `Triple i j y` crosses `q` from
`b ≤ i < q ≤ j`, then some `Triple b x t` crosses `q` with `q ≤ x` and `t ≤ y`. -/
theorem returns_pullback_ge {q b i j y : ℕ} (hret : Returns q b)
    (hbi : b ≤ i) (hiq : i < q) (hqj : q ≤ j) (htr : Triple i j y) :
    ∃ x t, q ≤ x ∧ t ≤ y ∧ Triple b x t := by
  induction hret generalizing i j y with
  | @last c =>
    have hic : i = c := by omega
    subst hic
    exact ⟨j, y, hqj, le_rfl, htr⟩
  | @step b c q hbc htr_bcq hret_qc ih =>
    rcases eq_or_lt_of_le hbi with rfl | hbi_lt
    · exact ⟨j, y, hqj, le_rfl, htr⟩
    · rcases lt_or_ge i c with hic | hci
      · obtain ⟨x, t, hqx, hty, htr'⟩ :=
          triple_pullback_below hbc hret_qc.lt hbi_lt hic hqj htr_bcq htr
        exact ⟨x, t, hqx.le, hty, htr'⟩
      · obtain ⟨x', t', hqx', ht'y, htr_c⟩ := ih hci hiq hqj htr
        obtain ⟨t, htt', htr_b⟩ := triple_pullback_at hbc hret_qc.lt hqx' htr_bcq htr_c
        exact ⟨x', t, hqx', htt'.trans ht'y, htr_b⟩

/-- Every `Triple 3 j y` with `256 ≤ j` satisfies `2 ^ (2 ^ 2059) ≤ y`. -/
theorem triple_three_ge_256_far {j y : ℕ} (h256j : 256 ≤ j) (htr : Triple 3 j y) :
    2 ^ (2 ^ 2059) ≤ y := by
  obtain ⟨x, t, h256x, hty, htr2⟩ :=
    triple_pullback_below (by decide) (by decide) (by decide) (by decide) h256j
      RoadStem256.triple_two_four htr
  have h24x : Triple 2 4 x :=
    RoadStem256.triple_two_four.raise (by decide) (by decide) h256x.le
  have hxt : x < t := by
    have := RealizeTapeGaps.triple (by omega : 2 < x) htr2
    omega
  obtain ⟨c, g₀, g₁, g₂, _⟩ := generator_small (N := 9) (by decide)
  have z : Triple 0 1 2 :=
    (triple_iff (N := 9) (by decide) (by decide) (by decide)).mpr ⟨.gen, c, g₀, g₁⟩
  have ch : Chain 2 4 2 t :=
    .snoc (.snoc (.nil (by decide)) (by omega) h24x) hxt htr2
  have cnt := ch.column_count z ⟨9, .gen, by decide, c, g₀, g₁, g₂⟩
    (by decide) (by decide) (by decide)
  have hC2 : C2 (2 ^ 2) = 2059 := by decide
  rw [hC2, RealizeTapePointwise.tower, Nat.zero_add] at cnt
  exact cnt.trans hty

/-- Every `Triple i j y` with `4 ≤ i < 256 ≤ j` satisfies `2 ^ (2 ^ 2059) ≤ y`. -/
theorem triple_four_to_256_far {i j y : ℕ}
    (h4i : 4 ≤ i) (hi256 : i < 256) (h256j : 256 ≤ j) (htr : Triple i j y) :
    2 ^ (2 ^ 2059) ≤ y := by
  obtain ⟨x, t, h256x, hty, htr4⟩ :=
    returns_pullback_ge returns_256_four h4i hi256 h256j htr
  have h24x : Triple 2 4 x :=
    RoadStem256.triple_two_four.raise (by decide) (by decide) h256x
  exact (RoadMixedMinima.four_far h24x htr4).trans hty

/-- Every `y > 256` with `Returns y 3` satisfies `2 ^ (2 ^ 2059) ≤ y`. -/
theorem returns_three_gt_256_far {y : ℕ} (hy : 256 < y) (hret : Returns y 3) :
    2 ^ (2 ^ 2059) ≤ y := by
  have haux : ∀ {a y : ℕ}, Returns y a → 3 ≤ a → a < 256 → 256 < y → 2 ^ (2 ^ 2059) ≤ y := by
    intro a y hr
    induction hr with
    | last => intro _ _ _; omega
    | @step a x y hax htr _ ih =>
      intro ha3 ha256 hy256
      rcases lt_or_ge x 256 with hx256 | h256x
      · exact ih (ha3.trans hax.le) hx256 hy256
      · rcases eq_or_lt_of_le ha3 with rfl | h3a
        · exact triple_three_ge_256_far h256x htr
        · exact triple_four_to_256_far (by omega) ha256 h256x htr
  exact haux hret le_rfl (by decide) hy

/-! ## Section 5: Exact Classification of `Returns y 3` Below `2 ^ (2 ^ 2059)` -/

/-- **Exact classification of `Returns y 3` below `2 ^ (2 ^ 2059)` (unconditional):**
for every `y < 2 ^ (2 ^ 2059)`, `Returns y 3` holds if and only if `y = 4 ∨ y = 256`. -/
theorem returns_three_iff_lt_tower {y : ℕ} (hy : y < 2 ^ (2 ^ 2059)) :
    Returns y 3 ↔ y = 4 ∨ y = 256 := by
  constructor
  · intro h
    have hlt := h.lt
    rcases (show y = 4 ∨ (4 < y ∧ y < 16) ∨ y = 16 ∨ (16 < y ∧ y < 256) ∨
        y = 256 ∨ 256 < y by clear hy; omega) with
      rfl | ⟨h1, h2⟩ | rfl | ⟨h1, h2⟩ | rfl | h256
    · exact Or.inl rfl
    · exfalso
      have := h.no_square_cross (n := 2) returns_four (by decide) (by decide) h1
      clear hy; omega
    · exact (not_returns_16_three h).elim
    · exfalso
      have hr16 : Returns (2 ^ 4) 1 := by simpa [tower] using returns_tower 2
      have := h.no_square_cross (n := 4) hr16 (by decide) (by decide) h1
      clear hy; omega
    · exact Or.inr rfl
    · exfalso
      exact not_le_of_gt hy (returns_three_gt_256_far h256 h)
  · rintro (rfl | rfl)
    · exact .last
    · exact returns_256_three

end LogicUnity.CrossRepo.GeminiMixedReturnsThreeLtTower

#print axioms LogicUnity.CrossRepo.GeminiMixedReturnsThreeLtTower.orbit8
#print axioms LogicUnity.CrossRepo.GeminiMixedReturnsThreeLtTower.triple_three_four_256
#print axioms LogicUnity.CrossRepo.GeminiMixedReturnsThreeLtTower.triple_three_four_ge_256
#print axioms LogicUnity.CrossRepo.GeminiMixedReturnsThreeLtTower.triple_three_four_iff
#print axioms LogicUnity.CrossRepo.GeminiMixedReturnsThreeLtTower.returns_256_sixteen
#print axioms LogicUnity.CrossRepo.GeminiMixedReturnsThreeLtTower.triple_four_sixteen_256
#print axioms LogicUnity.CrossRepo.GeminiMixedReturnsThreeLtTower.returns_256_four
#print axioms LogicUnity.CrossRepo.GeminiMixedReturnsThreeLtTower.returns_256_three
#print axioms LogicUnity.CrossRepo.GeminiMixedReturnsThreeLtTower.not_returns_16_three
#print axioms LogicUnity.CrossRepo.GeminiMixedReturnsThreeLtTower.triple_pullback_below
#print axioms LogicUnity.CrossRepo.GeminiMixedReturnsThreeLtTower.returns_pullback_ge
#print axioms LogicUnity.CrossRepo.GeminiMixedReturnsThreeLtTower.triple_three_ge_256_far
#print axioms LogicUnity.CrossRepo.GeminiMixedReturnsThreeLtTower.triple_four_to_256_far
#print axioms LogicUnity.CrossRepo.GeminiMixedReturnsThreeLtTower.returns_three_gt_256_far
#print axioms LogicUnity.CrossRepo.GeminiMixedReturnsThreeLtTower.returns_three_iff_lt_tower
