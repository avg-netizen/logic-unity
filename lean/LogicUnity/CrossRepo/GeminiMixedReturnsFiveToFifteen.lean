import LogicUnity.CrossRepo.RoadStem256
import LogicUnity.CrossRepo.RoadMixedMinimaResidualColumns

/-!
# Row 11 (`MIXED-MINIMA`): Shifted Square-Crossing Barrier, Exact `Returns 16 r` Classification, and Unconditional `Returns y r` Classification for `5 ≤ r < 16` Below `2^(2^2059)` (Modulo `y = 256`)

Proves unconditionally (without `Leveled` or `I3`, importing only repository modules
`RoadStem256` and `RoadMixedMinimaResidualColumns`):

1. **General shifted square-crossing barriers** (`no_shifted_square_cross`,
   `triple_shifted_square_barrier`, `triple_shifted_strict_square_barrier`):
   whenever `2^n ∣ b` and `Returns (2^n) 1`, every `Returns y c` with `b < c < b + 2^n < y`
   (and every `Triple c x y` with `b < c < b + 2^n ≤ x`) satisfies `b + 2^n * 2^n ≤ y`
   (strict when `b + 2^n < x`).
2. **Exact `Returns 16 r` classification** (`returns_sixteen_iff`):
   for all `1 ≤ r < 16`, `Returns 16 r ↔ r ∈ {1, 4, 8, 12, 13, 14, 15}`.
3. **General block-of-4 `< b + 4` classification** (`returns_block4_*`) and
   **exact `< 256` classification of `Returns y r` for every `5 ≤ r < 16`**
   (`returns_five_iff_lt_256` through `returns_fifteen_iff_lt_256`).
4. **Unconditional `2^(2^2059)` barrier above `256`** (`returns_ge_four_gt_256_far`,
   `not_returns_five_to_fifteen_gt_256_lt_tower`):
   for every `4 ≤ r < 256 < y`, `Returns y r → 2^(2^2059) ≤ y`, so for every `5 ≤ r < 16`,
   `y = 256` is the sole remaining undecided point below `2^(2^2059)`.
-/

namespace LogicUnity.CrossRepo.GeminiMixedReturnsFiveToFifteen

open Proofs.III25 LogicUnity.TrackA LaverFBridge AppFiniteCriticalAction
open RealizeTapePointwise RealizeTapePointwise.Width
open RoadStem256 RoadMixedMinima

/-! ## Section 1. General Shifted Square-Crossing Barriers -/

/-- General shifted triple square barrier: if `2^n ∣ b` and `Returns (2^n) 1`, then any
triple `c ↦ x ↦ y` with `b < c < b + 2^n ≤ x` satisfies `b + 2^n * 2^n ≤ y`. -/
theorem triple_shifted_square_barrier {b n c x y : ℕ}
    (hdvd : 2 ^ n ∣ b) (d : Returns (2 ^ n) 1)
    (hb : b < c) (hl : c < b + 2 ^ n) (hx : b + 2 ^ n ≤ x)
    (htr : Triple c x y) : b + 2 ^ n * 2 ^ n ≤ y := by
  have hcx : c < x := hl.trans_le hx
  have hxy : x < y := by
    have := RealizeTapeGaps.triple hcx htr
    omega
  obtain ⟨f, hsig, _, hfx⟩ :=
    (triple_iff (N := y + 1) (by omega) (by omega) (Nat.lt_succ_self y)).mp htr
  have hmono : actN (y + 1) f (b + 2 ^ n) ≤ y := (actN_mono (y + 1) f hx).trans_eq hfx
  have hfb : actN (y + 1) f b = b := actN_fix (hb.trans_eq hsig.symm)
  have hsq := (Slide.divides hdvd).square d f
    (by rw [hsig]; exact hl)
    (by rw [hfb]; exact hb.trans hl)
    (hmono.trans_lt (Nat.lt_succ_self y))
  exact hsq.trans hmono

/-- Strict version of `triple_shifted_square_barrier` when `b + 2^n < x`. -/
theorem triple_shifted_strict_square_barrier {b n c x y : ℕ}
    (hdvd : 2 ^ n ∣ b) (d : Returns (2 ^ n) 1)
    (hb : b < c) (hl : c < b + 2 ^ n) (hx : b + 2 ^ n < x)
    (htr : Triple c x y) : b + 2 ^ n * 2 ^ n < y := by
  have hcx : c < x := hl.trans hx
  have hxy : x < y := by
    have := RealizeTapeGaps.triple hcx htr
    omega
  obtain ⟨f, hsig, _, hfx⟩ :=
    (triple_iff (N := y + 1) (by omega) (by omega) (Nat.lt_succ_self y)).mp htr
  have hlt : actN (y + 1) f (b + 2 ^ n) < y :=
    (actN_strict_active hx ((actN_mono (y + 1) f hx.le).trans_lt (by rw [hfx]; exact Nat.lt_succ_self y))).trans_eq hfx
  have hfb : actN (y + 1) f b = b := actN_fix (hb.trans_eq hsig.symm)
  have hsq := (Slide.divides hdvd).square d f
    (by rw [hsig]; exact hl)
    (by rw [hfb]; exact hb.trans hl)
    (hlt.trans (Nat.lt_succ_self y))
  exact lt_of_le_of_lt hsq hlt

/-- **General shifted square-crossing law:** whenever `2^n ∣ b` and `Returns (2^n) 1`,
every return chain `Returns y c` starting in `(b, b + 2^n)` and crossing `b + 2^n`
satisfies `b + 2^n * 2^n ≤ y`. -/
theorem no_shifted_square_cross {b n c y : ℕ}
    (hdvd : 2 ^ n ∣ b) (d : Returns (2 ^ n) 1)
    (hb : b < c) (hl : c < b + 2 ^ n) (hu : b + 2 ^ n < y)
    (h : Returns y c) : b + 2 ^ n * 2 ^ n ≤ y := by
  induction h with
  | last => omega
  | @step c x y hcx htr _ ih =>
    rcases lt_or_ge x (b + 2 ^ n) with hlt | hge
    · exact ih (hb.trans hcx) hlt hu
    · exact triple_shifted_square_barrier hdvd d hb hl hge htr

/-! ## Section 2. Base Witnesses and Shifted Block-of-4 Classification -/

private theorem returns_two_zero : Returns 2 0 :=
  .step (by decide) (jump_pow 0) .last

private theorem returns_four_zero : Returns 4 0 :=
  .step (by decide) (jump_pow 1) (returns_pow 1).upper

private theorem returns_four_one : Returns 4 1 := returns_tower 1

private theorem returns_four_two : Returns 4 2 := (returns_pow 1).upper

private theorem returns_sixteen_four : Returns 16 4 :=
  .step (by decide) (Triple.square (jump_tower 1)) (returns_pow 3).upper

private theorem returns_add_two_of_dvd_two {b : ℕ} (h : 2 ∣ b) : Returns (b + 2) b := by
  have hs := (Slide.divides (n := 1) (by simpa using h)).returns returns_two_zero le_rfl
  simpa using hs

private theorem returns_add_four_of_dvd_four {b r : ℕ} (h : 4 ∣ b) (hr : Returns 4 r) :
    Returns (b + 4) (b + r) :=
  (Slide.divides (n := 2) (by simpa using h)).returns hr le_rfl

/-- Inside any 4-aligned block `[b, b + 4]` (`4 ∣ b`), `Returns y (b + 1)` holds iff
`y ∈ {b + 2, b + 4}`. -/
theorem returns_block4_one_iff {b y : ℕ} (h4 : 4 ∣ b) (hy : y ≤ b + 4) :
    Returns y (b + 1) ↔ y = b + 2 ∨ y = b + 4 := by
  constructor
  · intro h
    have hlt := h.lt
    rcases (show y = b + 2 ∨ y = b + 3 ∨ y = b + 4 by omega) with rfl | rfl | rfl
    · exact Or.inl rfl
    · exfalso
      have h2 : 2 ^ 1 ∣ b := (show 2 ^ 1 ∣ 4 by decide).trans h4
      have := no_shifted_square_cross h2 (returns_tower 0) (by omega) (by omega) (by omega) h
      omega
    · exact Or.inr rfl
  · rintro (rfl | rfl)
    · exact .last
    · exact returns_add_four_of_dvd_four h4 returns_four_one

/-- Inside any 4-aligned block `[b, b + 4]` (`4 ∣ b`), `Returns y (b + 2)` holds iff
`y ∈ {b + 3, b + 4}`. -/
theorem returns_block4_two_iff {b y : ℕ} (h4 : 4 ∣ b) (hy : y ≤ b + 4) :
    Returns y (b + 2) ↔ y = b + 3 ∨ y = b + 4 := by
  constructor
  · intro h
    have hlt := h.lt
    omega
  · rintro (rfl | rfl)
    · exact .last
    · exact returns_add_four_of_dvd_four h4 returns_four_two

/-- Inside any 4-aligned block `[b, b + 4]` (`4 ∣ b`), `Returns y (b + 3)` holds iff
`y = b + 4`. -/
theorem returns_block4_three_iff {b y : ℕ} (hy : y ≤ b + 4) :
    Returns y (b + 3) ↔ y = b + 4 := by
  constructor
  · intro h; have := h.lt; omega
  · rintro rfl; exact .last

/-- Inside any 4-aligned block `[b, b + 4]` (`4 ∣ b`), `Returns y b` holds iff
`y ∈ {b + 1, b + 2, b + 4}`. -/
theorem returns_block4_zero_iff {b y : ℕ} (h4 : 4 ∣ b) (hy : y ≤ b + 4) :
    Returns y b ↔ y = b + 1 ∨ y = b + 2 ∨ y = b + 4 := by
  constructor
  · intro h
    have hlt := h.lt
    rcases (show y = b + 1 ∨ y = b + 2 ∨ y = b + 3 ∨ y = b + 4 by omega) with
      rfl | rfl | rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exfalso
      cases h with
      | @step _ x _ hbx htr h' =>
        have hxlt := h'.lt
        rcases (show x = b + 1 ∨ x = b + 2 by omega) with rfl | rfl
        · have := (returns_block4_one_iff h4 (by omega)).mp h'
          omega
        · have := RealizeTapeGaps.triple hbx htr
          omega
    · exact Or.inr (Or.inr rfl)
  · rintro (rfl | rfl | rfl)
    · exact .last
    · exact returns_add_two_of_dvd_two ((show 2 ∣ 4 by decide).trans h4)
    · simpa using returns_add_four_of_dvd_four h4 returns_four_zero

/-! ## Section 3. Exact Classification of `Returns 16 r` for All `1 ≤ r < 16` -/

private theorem triple_compose_left {c i e t : ℕ}
    (hci : c < i) (hie : i < e) (h1 : Triple c i e) (h2 : Triple i e t) : Triple c e t := by
  have het : e < t := by have := RealizeTapeGaps.triple hie h2; omega
  let N := t + 1
  obtain ⟨w, hws, hwc, hwi⟩ := (triple_iff (N := N) (by omega) (by omega) (by omega)).mp h1
  obtain ⟨u, hus, hui, hue⟩ := (triple_iff (N := N) (by omega) (by omega) (by omega)).mp h2
  have huc : actN N u c = c := actN_fix (by rw [hus]; exact hci)
  refine (triple_iff (N := N) (by omega) (by omega) (by omega)).mpr ⟨.dot u w, ?_, ?_, ?_⟩
  · rw [sigN_app, hws, huc]
  · have h := actN_app N u w c; rwa [huc, hwc, hui] at h
  · have h := actN_app N u w i; rwa [hui, hwi, hue] at h

private theorem triple_two_three_four : Triple 2 3 4 := by
  simpa using (Slide.divides (n := 1) (p := 2) (by decide)).triple (jump_pow 0)
    (by decide) (by decide) le_rfl

private theorem not_returns_16_two_or_three {a : ℕ} (ha2 : 2 ≤ a) (ha4 : a < 4) :
    ¬ Returns 16 a := by
  intro h
  have haux : ∀ {c y : ℕ}, Returns y c → y = 16 → 2 ≤ c → c < 4 → False := by
    intro c y hr
    induction hr with
    | last => intro hy _ hc4; omega
    | @step c x y hcx htr _ ih =>
      intro hy hc2 hc4
      subst hy
      rcases lt_trichotomy x 4 with hlt | rfl | hgt
      · exact ih rfl (hc2.trans hcx.le) hlt
      · rcases (show c = 2 ∨ c = 3 by omega) with rfl | rfl
        · have := RoadMixedMinima.triple_256 htr; omega
        · have := RoadMixedMinima.triple_256
            (triple_compose_left (by decide) (by decide) triple_two_three_four htr)
          omega
      · have := triple_shifted_strict_square_barrier (b := 0) (n := 2) (by decide)
          returns_four_one (by omega) (by omega) (by omega) htr
        omega
  exact haux h rfl ha2 ha4

/-- **Exact classification of `Returns 16 r` for all `1 ≤ r < 16` (unconditional):**
`Returns 16 r` holds if and only if `r ∈ {1, 4, 8, 12, 13, 14, 15}`. -/
theorem returns_sixteen_iff {r : ℕ} (hr1 : 1 ≤ r) (hr16 : r < 16) :
    Returns 16 r ↔ r = 1 ∨ r = 4 ∨ r = 8 ∨ r = 12 ∨ r = 13 ∨ r = 14 ∨ r = 15 := by
  constructor
  · intro h
    rcases (show r = 1 ∨ (2 ≤ r ∧ r < 4) ∨ r = 4 ∨ (4 < r ∧ r < 8) ∨ r = 8 ∨
        (8 < r ∧ r < 12) ∨ r = 12 ∨ r = 13 ∨ r = 14 ∨ r = 15 by omega) with
      rfl | ⟨h1, h2⟩ | rfl | ⟨h1, h2⟩ | rfl | ⟨h1, h2⟩ | rfl | rfl | rfl | rfl
    · exact Or.inl rfl
    · exact (not_returns_16_two_or_three h1 h2 h).elim
    · exact Or.inr (Or.inl rfl)
    · exfalso
      have := no_shifted_square_cross (b := 4) (n := 2) (by decide) returns_four_one
        h1 (by omega) (by decide) h
      omega
    · exact Or.inr (Or.inr (Or.inl rfl))
    · exfalso
      have := no_shifted_square_cross (b := 8) (n := 2) (by decide) returns_four_one
        h1 (by omega) (by decide) h
      omega
    · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))))
  · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl)
    · exact returns_tower 2
    · exact returns_sixteen_four
    · exact (returns_pow 3).upper
    · simpa using returns_add_four_of_dvd_four (b := 12) (by decide) returns_four_zero
    · simpa using returns_add_four_of_dvd_four (b := 12) (by decide) returns_four_one
    · simpa using returns_add_four_of_dvd_four (b := 12) (by decide) returns_four_two
    · exact .last

/-! ## Section 4. Exact `< 256` Classification for Every `5 ≤ r < 16` -/

/-- No `y ∈ (16, 256)` satisfies `Returns y r` for any `1 ≤ r < 16`. -/
theorem not_returns_between_16_256 {r y : ℕ}
    (hr1 : 1 ≤ r) (hr16 : r < 16) (h16 : 16 < y) (h256 : y < 256) : ¬ Returns y r := by
  intro h
  have := h.no_square_cross (n := 4) (returns_tower 2) (by omega) (by omega) (by omega)
  omega

/-- No `y ∈ (8, 256)` satisfies `Returns y r` for any `r ∈ {5, 6, 7}`. -/
theorem not_returns_5_6_7_between_8_256 {r y : ℕ}
    (hr5 : 5 ≤ r) (hr7 : r ≤ 7) (h8 : 8 < y) (h256 : y < 256) : ¬ Returns y r := by
  intro h
  have h20 := no_shifted_square_cross (b := 4) (n := 2) (by decide) returns_four_one
    (by omega) (by omega) (by omega) h
  exact not_returns_between_16_256 (by omega) (by omega) (by omega) h256 h

/-- No `y ∈ (12, 256)` satisfies `Returns y r` for any `r ∈ {9, 10, 11}`. -/
theorem not_returns_9_10_11_between_12_256 {r y : ℕ}
    (hr9 : 9 ≤ r) (hr11 : r ≤ 11) (h12 : 12 < y) (h256 : y < 256) : ¬ Returns y r := by
  intro h
  have h24 := no_shifted_square_cross (b := 8) (n := 2) (by decide) returns_four_one
    (by omega) (by omega) (by omega) h
  exact not_returns_between_16_256 (by omega) (by omega) (by omega) h256 h

/-- No `y ∈ (12, 16)` satisfies `Returns y 8`. -/
theorem not_returns_eight_between_12_16 {y : ℕ} (h12 : 12 < y) (h16 : y < 16) :
    ¬ Returns y 8 := by
  intro h
  have haux : ∀ {c z : ℕ}, Returns z c → z = y → 8 ≤ c → c < 12 → False := by
    intro c z hr
    induction hr with
    | last => intro hz _ hc12; omega
    | @step c x z hcx htr _ ih =>
      intro hz hc8 hc12
      subst hz
      rcases lt_or_ge x 12 with hlt | hge
      · exact ih rfl (hc8.trans hcx.le) hlt
      · rcases hc8.eq_or_lt with rfl | h8c
        · have := RealizeTapeGaps.triple hcx htr; omega
        · have := triple_shifted_square_barrier (b := 8) (n := 2) (by decide) returns_four_one
            h8c (by omega) (by omega) htr
          omega
  exact haux h rfl le_rfl (by decide)

theorem returns_five_iff_lt_256 {y : ℕ} (hy : y < 256) :
    Returns y 5 ↔ y = 6 ∨ y = 8 := by
  constructor
  · intro h
    by_cases h8 : y ≤ 8
    · exact (returns_block4_one_iff (b := 4) (by decide) h8).mp h
    · exact (not_returns_5_6_7_between_8_256 le_rfl (by decide) (by omega) hy h).elim
  · intro h
    exact (returns_block4_one_iff (b := 4) (by decide) (by rcases h with rfl | rfl <;> decide)).mpr h

theorem returns_six_iff_lt_256 {y : ℕ} (hy : y < 256) :
    Returns y 6 ↔ y = 7 ∨ y = 8 := by
  constructor
  · intro h
    by_cases h8 : y ≤ 8
    · exact (returns_block4_two_iff (b := 4) (by decide) h8).mp h
    · exact (not_returns_5_6_7_between_8_256 (by decide) (by decide) (by omega) hy h).elim
  · intro h
    exact (returns_block4_two_iff (b := 4) (by decide) (by rcases h with rfl | rfl <;> decide)).mpr h

theorem returns_seven_iff_lt_256 {y : ℕ} (hy : y < 256) :
    Returns y 7 ↔ y = 8 := by
  constructor
  · intro h
    by_cases h8 : y ≤ 8
    · exact (returns_block4_three_iff (b := 4) h8).mp h
    · exact (not_returns_5_6_7_between_8_256 (by decide) le_rfl (by omega) hy h).elim
  · rintro rfl; exact .last

theorem returns_eight_iff_lt_256 {y : ℕ} (hy : y < 256) :
    Returns y 8 ↔ y = 9 ∨ y = 10 ∨ y = 12 ∨ y = 16 := by
  constructor
  · intro h
    rcases (show y ≤ 12 ∨ (12 < y ∧ y < 16) ∨ y = 16 ∨ (16 < y ∧ y < 256) by omega) with
      h12 | ⟨h1, h2⟩ | rfl | ⟨h1, h2⟩
    · rcases (returns_block4_zero_iff (b := 8) (by decide) h12).mp h with rfl | rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr (Or.inl rfl))
    · exact (not_returns_eight_between_12_16 h1 h2 h).elim
    · exact Or.inr (Or.inr (Or.inr rfl))
    · exact (not_returns_between_16_256 (by decide) (by decide) h1 h2 h).elim
  · rintro (rfl | rfl | rfl | rfl)
    · exact .last
    · exact returns_add_two_of_dvd_two (b := 8) (by decide)
    · simpa using returns_add_four_of_dvd_four (b := 8) (by decide) returns_four_zero
    · exact (returns_pow 3).upper

theorem returns_nine_iff_lt_256 {y : ℕ} (hy : y < 256) :
    Returns y 9 ↔ y = 10 ∨ y = 12 := by
  constructor
  · intro h
    by_cases h12 : y ≤ 12
    · exact (returns_block4_one_iff (b := 8) (by decide) h12).mp h
    · exact (not_returns_9_10_11_between_12_256 le_rfl (by decide) (by omega) hy h).elim
  · intro h
    exact (returns_block4_one_iff (b := 8) (by decide) (by rcases h with rfl | rfl <;> decide)).mpr h

theorem returns_ten_iff_lt_256 {y : ℕ} (hy : y < 256) :
    Returns y 10 ↔ y = 11 ∨ y = 12 := by
  constructor
  · intro h
    by_cases h12 : y ≤ 12
    · exact (returns_block4_two_iff (b := 8) (by decide) h12).mp h
    · exact (not_returns_9_10_11_between_12_256 (by decide) (by decide) (by omega) hy h).elim
  · intro h
    exact (returns_block4_two_iff (b := 8) (by decide) (by rcases h with rfl | rfl <;> decide)).mpr h

theorem returns_eleven_iff_lt_256 {y : ℕ} (hy : y < 256) :
    Returns y 11 ↔ y = 12 := by
  constructor
  · intro h
    by_cases h12 : y ≤ 12
    · exact (returns_block4_three_iff (b := 8) h12).mp h
    · exact (not_returns_9_10_11_between_12_256 (by decide) le_rfl (by omega) hy h).elim
  · rintro rfl; exact .last

theorem returns_twelve_iff_lt_256 {y : ℕ} (hy : y < 256) :
    Returns y 12 ↔ y = 13 ∨ y = 14 ∨ y = 16 := by
  constructor
  · intro h
    by_cases h16 : y ≤ 16
    · exact (returns_block4_zero_iff (b := 12) (by decide) h16).mp h
    · exact (not_returns_between_16_256 (by decide) (by decide) (by omega) hy h).elim
  · intro h
    exact (returns_block4_zero_iff (b := 12) (by decide)
      (by rcases h with rfl | rfl | rfl <;> decide)).mpr h

theorem returns_thirteen_iff_lt_256 {y : ℕ} (hy : y < 256) :
    Returns y 13 ↔ y = 14 ∨ y = 16 := by
  constructor
  · intro h
    by_cases h16 : y ≤ 16
    · exact (returns_block4_one_iff (b := 12) (by decide) h16).mp h
    · exact (not_returns_between_16_256 (by decide) (by decide) (by omega) hy h).elim
  · intro h
    exact (returns_block4_one_iff (b := 12) (by decide)
      (by rcases h with rfl | rfl <;> decide)).mpr h

theorem returns_fourteen_iff_lt_256 {y : ℕ} (hy : y < 256) :
    Returns y 14 ↔ y = 15 ∨ y = 16 := by
  constructor
  · intro h
    by_cases h16 : y ≤ 16
    · exact (returns_block4_two_iff (b := 12) (by decide) h16).mp h
    · exact (not_returns_between_16_256 (by decide) (by decide) (by omega) hy h).elim
  · intro h
    exact (returns_block4_two_iff (b := 12) (by decide)
      (by rcases h with rfl | rfl <;> decide)).mpr h

theorem returns_fifteen_iff_lt_256 {y : ℕ} (hy : y < 256) :
    Returns y 15 ↔ y = 16 := by
  constructor
  · intro h
    by_cases h16 : y ≤ 16
    · exact (returns_block4_three_iff (b := 12) h16).mp h
    · exact (not_returns_between_16_256 (by decide) (by decide) (by omega) hy h).elim
  · rintro rfl; exact .last

/-! ## Section 5. Unconditional `2^(2^2059)` Tower Barrier Above `256` for `4 ≤ r < 256` -/

private theorem returns_256_sixteen : Returns 256 16 := by
  obtain ⟨k, hk, hreach⟩ := half_route 2
  have hk3 : k = 3 := by
    change 16 = 2 * 2 ^ k at hk
    have : 2 ^ k = 8 := by omega
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have : 2 ^ k ≤ 2 ^ 2 := Nat.pow_le_pow_right (by decide) (by omega)
      omega
    · have : 2 ^ 4 ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) (by omega)
      omega
  subst hk3
  obtain ⟨hsig, h1, h16⟩ := Width.pair_square (q := 16) ⟨4, rfl⟩ (returns_tower 2)
  have h16' : actN (Width.level 16) (pairWord 1 16) 16 = 256 := by simpa using h16
  have h8 : actN (Width.level 16) (pairWord 1 16) 8 = 128 := by
    have := half_square (N := Width.level 16) (f := pairWord 1 16) (x := 8) ⟨3, rfl⟩
      (actN_fix (by rw [hsig]; decide)) (by simpa using h1) (by simpa using h16) (by decide)
    simpa using this
  have hreach' : Reaches 16 1 8 := by simpa using hreach
  have ht := hreach'.transport (N := Width.level 16) (f := pairWord 1 16) (by rw [h16']; decide)
  rw [h16', h1, h8] at ht
  exact ht.finish (returns_pow 7).upper

private theorem triple_four_sixteen_256 : Triple 4 16 256 := by
  obtain ⟨_, h4, h16, _⟩ := RoadStem256.top_row
  have hs : sigN 257 (W 65520) = 4 :=
    (pair_actions (N := 257) (show 4 < 16 by decide) (by decide)).1
  exact (triple_iff (N := 257) (by decide) (by decide) (by decide)).mpr ⟨W 65520, hs, h4, h16⟩

private theorem returns_256_four : Returns 256 4 :=
  .step (by decide) triple_four_sixteen_256 returns_256_sixteen

/-- Pullback of a `q`-crossing word down a return chain `Returns q c`. -/
private theorem returns_pullback_ge {q c N : ℕ} (hret : Returns q c) :
    ∀ {w : LTerm}, c ≤ sigN N w → sigN N w < q → q ≤ actN N w (sigN N w) →
      actN N w q < N →
      ∃ v : LTerm, sigN N v = c ∧ q ≤ actN N v c ∧ actN N v q ≤ actN N w q := by
  induction hret with
  | @last c =>
    intro w hcw hlt hj _
    have hsig : sigN N w = c := by omega
    exact ⟨w, hsig, by rwa [hsig] at hj, le_rfl⟩
  | @step c x q hcx htr h' ih =>
    intro w hcw hlt hj hq
    have hqN : q < N := lt_of_not_ge fun hge => hq.ne (actN_sat hge _)
    rcases hcw.eq_or_lt with hsig | hclt
    · exact ⟨w, hsig.symm, by rw [hsig]; exact hj, le_rfl⟩
    · obtain ⟨u, hus, huc, hux⟩ :=
        (triple_iff (N := N) (hcx.trans (h'.lt.trans hqN)) (h'.lt.trans hqN) hqN).mp htr
      rcases lt_or_ge (sigN N w) x with hwx | hxw
      · have hwc : actN N w c = c := actN_fix hclt
        have hqx : q ≤ actN N w x := hj.trans (actN_mono N w hwx.le)
        refine ⟨.dot w u, ?_, ?_, ?_⟩
        · rw [sigN_app, hus, hwc]
        · have h := actN_app N w u c; rw [hwc, huc] at h; rw [h]; exact hqx
        · have h := actN_app N w u x; rw [hux] at h
          exact (actN_mono N (.dot w u) hqx).trans_eq h
      · obtain ⟨v, hvs, hvx, hvq⟩ := ih hxw hlt hj hq
        have hvc : actN N v c = c := actN_fix (by rw [hvs]; exact hcx)
        refine ⟨.dot v u, ?_, ?_, ?_⟩
        · rw [sigN_app, hus, hvc]
        · have h := actN_app N v u c; rw [hvc, huc] at h; rw [h]; exact hvx
        · have h := actN_app N v u x; rw [hux] at h
          exact ((actN_mono N (.dot v u) hvx).trans_eq h).trans hvq

/-- Every triple `Triple i j y` with `4 ≤ i < 256 ≤ j` satisfies `2^(2^2059) ≤ y`. -/
theorem triple_four_to_256_far {i j y : ℕ}
    (h4i : 4 ≤ i) (hi256 : i < 256) (h256j : 256 ≤ j) (htr : Triple i j y) :
    2 ^ (2 ^ 2059) ≤ y := by
  have hij : i < j := hi256.trans_le h256j
  have hjy : j < y := by have := RealizeTapeGaps.triple hij htr; omega
  let N := y + 9
  obtain ⟨w, hws, hwi, hwj⟩ := (triple_iff (N := N) (by omega) (by omega) (by omega)).mp htr
  have hw256_le : actN N w 256 ≤ y := (actN_mono N w h256j).trans_eq hwj
  have hw256 : actN N w 256 < N := by omega
  obtain ⟨v, hvs, hv4, hv256⟩ :=
    returns_pullback_ge returns_256_four (by rw [hws]; exact h4i) (by rw [hws]; exact hi256)
      (by rw [hws, hwi]; exact h256j) hw256
  have hv256_le : actN N v 256 ≤ y := hv256.trans hw256_le
  set x := actN N v 4
  set t := actN N v 256
  have hxt : x < t :=
    actN_strict_active (show (4 : ℕ) < 256 by decide)
      ((actN_mono N v (by decide : (4 : ℕ) ≤ 256)).trans_lt (by omega))
  obtain ⟨u, hus, hu2, hu4⟩ :=
    (triple_iff (N := N) (by omega) (by omega) (by omega)).mp RoadStem256.triple_two_four
  have E0 : TripleAt N 2 4 256 := ⟨u, hus, hu2, hu4⟩
  have E1 : TripleAt N 2 x t := E0.push (actN_fix (by rw [hvs]; decide)) rfl rfl
  have htr1 : Triple 2 4 x := RoadStem256.triple_two_four.raise (by decide) (by decide) hv4
  have htr2 : Triple 2 x t := E1.triple (by omega) hxt (by omega)
  have ch : Chain 2 4 2 t :=
    .snoc (.snoc (.nil (by decide)) (by omega) htr1) hxt htr2
  obtain ⟨c, g₀, g₁, g₂, _⟩ := generator_small (show 9 ≤ N by omega)
  have z : Triple 0 1 2 :=
    (triple_iff (N := N) (by omega) (by omega) (by omega)).mpr ⟨_, c, g₀, g₁⟩
  have cnt := ch.column_count z ⟨N, .gen, by omega, c, g₀, g₁, g₂⟩ (by decide) (by decide)
    (by decide)
  have hx : C2 (2 ^ 2) = 2059 := by decide
  rw [hx, tower, Nat.zero_add] at cnt
  exact cnt.trans hv256_le

/-- Every return chain `Returns y r` with `4 ≤ r < 256 < y` satisfies `2^(2^2059) ≤ y`. -/
theorem returns_ge_four_gt_256_far {r y : ℕ}
    (h4r : 4 ≤ r) (hr256 : r < 256) (hy : 256 < y) (hret : Returns y r) :
    2 ^ (2 ^ 2059) ≤ y := by
  induction hret with
  | last => omega
  | @step c x y hcx htr _ ih =>
    rcases lt_or_ge x 256 with hlt | hge
    · exact ih (h4r.trans hcx.le) hlt hy
    · exact triple_four_to_256_far h4r hr256 hge htr

/-- Corollary: for every `5 ≤ r < 16` and every `y` with `256 < y < 2^(2^2059)`,
`Returns y r` is false (so `y = 256` is the sole remaining undecided point below `2^(2^2059)`). -/
theorem not_returns_five_to_fifteen_gt_256_lt_tower {r y : ℕ}
    (hr5 : 5 ≤ r) (hr16 : r < 16) (h256 : 256 < y) (hy : y < 2 ^ (2 ^ 2059)) :
    ¬ Returns y r := fun h =>
  (returns_ge_four_gt_256_far (by clear hy; omega) (by clear hy; omega) h256 h).not_gt hy

end LogicUnity.CrossRepo.GeminiMixedReturnsFiveToFifteen

#print axioms LogicUnity.CrossRepo.GeminiMixedReturnsFiveToFifteen.triple_shifted_square_barrier
#print axioms LogicUnity.CrossRepo.GeminiMixedReturnsFiveToFifteen.triple_shifted_strict_square_barrier
#print axioms LogicUnity.CrossRepo.GeminiMixedReturnsFiveToFifteen.no_shifted_square_cross
#print axioms LogicUnity.CrossRepo.GeminiMixedReturnsFiveToFifteen.returns_block4_zero_iff
#print axioms LogicUnity.CrossRepo.GeminiMixedReturnsFiveToFifteen.returns_block4_one_iff
#print axioms LogicUnity.CrossRepo.GeminiMixedReturnsFiveToFifteen.returns_block4_two_iff
#print axioms LogicUnity.CrossRepo.GeminiMixedReturnsFiveToFifteen.returns_block4_three_iff
#print axioms LogicUnity.CrossRepo.GeminiMixedReturnsFiveToFifteen.returns_sixteen_iff
#print axioms LogicUnity.CrossRepo.GeminiMixedReturnsFiveToFifteen.returns_five_iff_lt_256
#print axioms LogicUnity.CrossRepo.GeminiMixedReturnsFiveToFifteen.returns_six_iff_lt_256
#print axioms LogicUnity.CrossRepo.GeminiMixedReturnsFiveToFifteen.returns_seven_iff_lt_256
#print axioms LogicUnity.CrossRepo.GeminiMixedReturnsFiveToFifteen.returns_eight_iff_lt_256
#print axioms LogicUnity.CrossRepo.GeminiMixedReturnsFiveToFifteen.returns_nine_iff_lt_256
#print axioms LogicUnity.CrossRepo.GeminiMixedReturnsFiveToFifteen.returns_ten_iff_lt_256
#print axioms LogicUnity.CrossRepo.GeminiMixedReturnsFiveToFifteen.returns_eleven_iff_lt_256
#print axioms LogicUnity.CrossRepo.GeminiMixedReturnsFiveToFifteen.returns_twelve_iff_lt_256
#print axioms LogicUnity.CrossRepo.GeminiMixedReturnsFiveToFifteen.returns_thirteen_iff_lt_256
#print axioms LogicUnity.CrossRepo.GeminiMixedReturnsFiveToFifteen.returns_fourteen_iff_lt_256
#print axioms LogicUnity.CrossRepo.GeminiMixedReturnsFiveToFifteen.returns_fifteen_iff_lt_256
#print axioms LogicUnity.CrossRepo.GeminiMixedReturnsFiveToFifteen.triple_four_to_256_far
#print axioms LogicUnity.CrossRepo.GeminiMixedReturnsFiveToFifteen.returns_ge_four_gt_256_far
#print axioms LogicUnity.CrossRepo.GeminiMixedReturnsFiveToFifteen.not_returns_five_to_fifteen_gt_256_lt_tower
