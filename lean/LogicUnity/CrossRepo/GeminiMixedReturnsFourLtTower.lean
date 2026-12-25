import LogicUnity.CrossRepo.GeminiSeedTransport
import LogicUnity.CrossRepo.RealizeTapePointwiseSlide

/-!
# Unconditional classification of `Returns y 4` below `2^(2^2059)`

We classify all `y < 2^(2^2059)` satisfying `Returns y 4` unconditionally
(without `Leveled` or any other hypothesis):

  `y < 2^(2^2059) → (Returns y 4 ↔ y = 5 ∨ y = 6 ∨ y = 8 ∨ y = 16 ∨ y = 256)`.

## General laws proved

1. **`triple_comp`**: Consecutive triples compose:
   `a < b → b < c → c < d → Triple a b c → Triple b c d → Triple a c d`.
2. **`triple_pow_two_ge` / `triple_pow_two_gt`**: Transporting `jump_pow k`
   (`Triple 0 (2^k) (2^(k+1))`) by any witness of `Triple (2^k) x y` with
   `2^(k+1) ≤ x` gives `2 * x ≤ y` (and `2 * x < y` when `2^(k+1) < x`).
   For `k = 2, x = 8`, this yields `triple_four_eight_ge : Triple 4 8 y → 16 ≤ y`,
   refuting `Triple 4 8 12` and `Returns 12 4`.
3. **`returns_slide_square_barrier`**: Any `Returns y x` crossing the right
   endpoint `p + 2^n` of a translated return block `Slide p (2^n)` with
   `Returns (2^n) 1` from inside `(p, p + 2^n)` satisfies `p + 2^n * 2^n ≤ y`.
4. **`actN_pow_of_triple_one_pow_sq`**: Any word `f` witnessing
   `Triple 1 (2^n) (2^(2*n))` at level `N > 2^(2*n)` maps `2^k ↦ 2^(n+k)`
   for every `k ≤ n` (by `Slide.stretch` below and backward `jump_pow`
   transport above). Applying this to `n = 4` (`Triple 1 16 256`) gives
   `Triple 16 64 256`, `Triple 64 128 256`, `Returns 256 16`, `Returns 256 4`,
   and `Returns 256 1` directly from `RoadStem256.orbit14` and `Four.jump`.
5. **`returns_ge_four_below_256_far`**: For every `4 ≤ r < 256 < y`,
   `Returns y r → 2^(2^2059) ≤ y`, via `Returns.reduce` on `returns_256_4`
   and `GeminiSeedTransport.four_far_ge`.
-/

namespace LogicUnity.CrossRepo.GeminiMixedReturnsFourLtTower

open LogicUnity.TrackA LaverFBridge AppFiniteCriticalAction
open RealizeFiniteOrbits RealizeTapePointwise
open GeminiSeedTransport (four_far_ge triple_four_eight_sixteen)

/-! ## Section 1: Composition and the dyadic doubling barrier -/

/-- Consecutive triples compose: `a ↦ b ↦ c` and `b ↦ c ↦ d` yield `a ↦ c ↦ d`. -/
theorem triple_comp {a b c d : ℕ} (hab : a < b) (hbc : b < c) (hcd : c < d)
    (h1 : Triple a b c) (h2 : Triple b c d) : Triple a c d := by
  let N := d + 1
  obtain ⟨g, sg, ga, gb⟩ :=
    (triple_iff (N := N) (by omega) (by omega) (by omega)).mp h1
  obtain ⟨h, sh, hb, hc⟩ :=
    (triple_iff (N := N) (by omega) (by omega) (by omega)).mp h2
  have ha_fix : actN N h a = a := actN_fix (by rw [sh]; exact hab)
  refine (triple_iff (N := N) (by omega) (by omega) (by omega)).mpr ⟨.dot h g, ?_, ?_, ?_⟩
  · rw [sigN_app, sg, ha_fix]
  · have := actN_app N h g a
    rwa [ha_fix, ga, hb] at this
  · have := actN_app N h g b
    rwa [hb, gb, hc] at this

/-- Any `Triple (2^k) x y` with `2^(k+1) ≤ x` satisfies `2 * x ≤ y`. -/
theorem triple_pow_two_ge {k x y : ℕ} (hx : 2 ^ (k + 1) ≤ x) (h : Triple (2 ^ k) x y) :
    2 * x ≤ y := by
  have hk_pos : 0 < 2 ^ k := Nat.two_pow_pos k
  have hk_lt : 2 ^ k < 2 ^ (k + 1) := Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self k)
  have hlt : 2 ^ k < x := hk_lt.trans_le hx
  have hgap := RealizeTapeGaps.triple hlt h
  have hxy : x < y := by omega
  let N := y + 1
  obtain ⟨f, sf, fx, fy⟩ :=
    (triple_iff (N := N) (by omega) (by omega) (by omega)).mp h
  have h0 : actN N f 0 = 0 := actN_fix (by rw [sf]; exact hk_pos)
  have hle : actN N f (2 ^ (k + 1)) ≤ y :=
    (actN_mono N f hx).trans_eq fy
  have htr : Triple (actN N f 0) (actN N f (2 ^ k)) (actN N f (2 ^ (k + 1))) :=
    (jump_pow k).transport hk_pos hk_lt (by omega) (hle.trans_lt (Nat.lt_succ_self y))
  rw [h0, fx] at htr
  have htr_gap := RealizeTapeGaps.triple (by omega : 0 < x) htr
  omega

/-- Strict version: `Triple (2^k) x y` with `2^(k+1) < x` satisfies `2 * x < y`. -/
theorem triple_pow_two_gt {k x y : ℕ} (hx : 2 ^ (k + 1) < x) (h : Triple (2 ^ k) x y) :
    2 * x < y := by
  have hk_pos : 0 < 2 ^ k := Nat.two_pow_pos k
  have hk_lt : 2 ^ k < 2 ^ (k + 1) := Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self k)
  have hlt : 2 ^ k < x := hk_lt.trans hx
  have hgap := RealizeTapeGaps.triple hlt h
  have hxy : x < y := by omega
  let N := y + 1
  obtain ⟨f, sf, fx, fy⟩ :=
    (triple_iff (N := N) (by omega) (by omega) (by omega)).mp h
  have h0 : actN N f 0 = 0 := actN_fix (by rw [sf]; exact hk_pos)
  have hstrict : actN N f (2 ^ (k + 1)) < y := by
    have := actN_strict_active hx ((actN_mono N f hx.le).trans_lt (fy.trans_lt (Nat.lt_succ_self y)))
    omega
  have htr : Triple (actN N f 0) (actN N f (2 ^ k)) (actN N f (2 ^ (k + 1))) :=
    (jump_pow k).transport hk_pos hk_lt (by omega) (hstrict.trans (Nat.lt_succ_self y))
  rw [h0, fx] at htr
  have htr_gap := RealizeTapeGaps.triple (by omega : 0 < x) htr
  omega

/-- Specialized to `k = 2`, `x = 8`: every `Triple 4 8 y` satisfies `16 ≤ y`. -/
theorem triple_four_eight_ge {y : ℕ} (h : Triple 4 8 y) : 16 ≤ y := by
  have := triple_pow_two_ge (k := 2) (by decide) h
  omega

/-- In particular, `Triple 4 8 12` is impossible. -/
theorem not_triple_four_eight_twelve : ¬ Triple 4 8 12 := fun h => by
  have := triple_four_eight_ge h; omega

/-! ## Section 2: Translated square barrier for `Returns` -/

/-- Any `Returns y x` crossing `p + 2^n` from inside `(p, p + 2^n)` incurs the
    translated square barrier `p + 2^n * 2^n ≤ y`. -/
theorem returns_slide_square_barrier {p n x y : ℕ} (s : Slide p (2 ^ n))
    (r : Returns (2 ^ n) 1) (hpx : p < x) (hxb : x < p + 2 ^ n)
    (hby : p + 2 ^ n < y) (h : Returns y x) : p + 2 ^ n * 2 ^ n ≤ y := by
  induction h with
  | @last c => omega
  | @step c z y hcz htr hrest ih =>
    rcases lt_or_ge z (p + 2 ^ n) with hz | hz
    · exact ih (hpx.trans hcz) hz hby
    · have hzy : z < y := hrest.lt
      let N := y + 1
      obtain ⟨f, sf, _, fz⟩ :=
        (triple_iff (N := N) (by omega) (by omega) (by omega)).mp htr
      have hfix : actN N f p = p := actN_fix (by rw [sf]; exact hpx)
      have hmono : actN N f (p + 2 ^ n) ≤ y := (actN_mono N f hz).trans_eq fz
      have hsq := s.square r f (by rw [sf]; exact hxb) (by rw [hfix]; omega)
        (hmono.trans_lt (Nat.lt_succ_self y))
      exact hsq.trans hmono

/-! ## Section 3: Exact power-of-two action of `Triple 1 (2^n) (2^(2*n))` and `Returns 256` -/

/-- Any word `f` with `sigN N f = 1`, `actN N f 1 = 2^n`, and `actN N f (2^n) = 2^(2*n)`
    maps `2^k ↦ 2^(n+k)` for every `k ≤ n`. -/
theorem actN_pow_of_triple_one_pow_sq {N n : ℕ} {f : LTerm} (hn : 1 ≤ n)
    (hN : 2 ^ (2 * n) < N) (hsig : sigN N f = 1) (h1 : actN N f 1 = 2 ^ n)
    (h2n : actN N f (2 ^ n) = 2 ^ (2 * n)) :
    ∀ k ≤ n, actN N f (2 ^ k) = 2 ^ (n + k) := by
  have h0 : actN N f 0 = 0 := actN_fix (by rw [hsig]; decide)
  have hlo : ∀ k ≤ n, 2 ^ (n + k) ≤ actN N f (2 ^ k) := by
    intro k hk
    have hpow_le : 2 ^ k ≤ 2 ^ n := Nat.pow_le_pow_right (by decide) hk
    have hval_lt : actN N f (0 + 2 ^ k) < N := by
      rw [Nat.zero_add]
      exact (actN_mono N f hpow_le).trans_lt (h2n.trans_lt hN)
    have hst := (Slide.zero (2 ^ k)).stretch (N := N) (f := f) (q := 2 ^ n)
      (by simpa using h1.ge) h0 hval_lt
    rw [Nat.zero_add, Nat.zero_add] at hst
    have heq : 2 ^ k * 2 ^ n = 2 ^ (n + k) := by
      rw [Nat.mul_comm, ← Nat.pow_add]
    omega
  suffices hup : ∀ d ≤ n, actN N f (2 ^ (n - d)) ≤ 2 ^ (n + (n - d)) by
    intro k hk
    have h1' := hlo k hk
    have h2' := hup (n - k) (Nat.sub_le n k)
    rw [Nat.sub_sub_self hk] at h2'
    omega
  intro d hd
  induction d with
  | zero =>
    simp only [Nat.sub_zero]
    rw [h2n, show n + n = 2 * n by omega]
  | succ d ih =>
    have hprev := ih (Nat.le_of_succ_le hd)
    have hlt : n - (d + 1) < n - d := by omega
    have hsucc : n - (d + 1) + 1 = n - d := by omega
    have hpow_le : 2 ^ (n - d) ≤ 2 ^ n := Nat.pow_le_pow_right (by decide) (Nat.sub_le n d)
    have hnd_lt : actN N f (2 ^ (n - d)) < N :=
      (actN_mono N f hpow_le).trans_lt (h2n.trans_lt hN)
    have htr : Triple (actN N f 0) (actN N f (2 ^ (n - (d + 1)))) (actN N f (2 ^ (n - d))) := by
      have := (jump_pow (n - (d + 1))).transport (Nat.two_pow_pos _)
        (Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self _))
        (by
          rw [hsucc]
          exact hpow_le.trans_lt ((Nat.pow_lt_pow_right (a := 2) (by decide) (by omega : n < 2 * n)).trans hN))
        (by rw [hsucc]; exact hnd_lt)
      rwa [hsucc] at this
    rw [h0] at htr
    have hpos : 0 < actN N f (2 ^ (n - (d + 1))) := by
      have := hlo (n - (d + 1)) (Nat.sub_le _ _)
      have := Nat.two_pow_pos (n + (n - (d + 1)))
      omega
    have hgap := RealizeTapeGaps.triple hpos htr
    have hpow2 : 2 ^ (n + (n - d)) = 2 * 2 ^ (n + (n - (d + 1))) := by
      rw [show n + (n - d) = (n + (n - (d + 1))) + 1 by omega, pow_succ, Nat.mul_comm]
    omega

theorem triple_four_sixteen_256 : Triple 4 16 256 := by
  obtain ⟨_, b1, b4, b16⟩ := RoadStem256.orbit14
  have h := Four.jump.transport (N := 257) (f := RoadStem256.W 14)
    (by decide) (by decide) (by decide) (by rw [b16]; decide)
  rwa [b1, b4, b16] at h

theorem triple_one_sixteen_256 : Triple 1 16 256 :=
  triple_comp (by decide) (by decide) (by decide) Four.jump triple_four_sixteen_256

theorem triple_sixteen_64_256 : Triple 16 64 256 := by
  obtain ⟨f, sf, f1, f16⟩ :=
    (triple_iff (N := 257) (by decide) (by decide) (by decide)).mp triple_one_sixteen_256
  have hpow := actN_pow_of_triple_one_pow_sq (N := 257) (n := 4)
    (by decide) (by decide) sf f1 f16
  have f4 : actN 257 f 4 = 64 := hpow 2 (by decide)
  have h := Four.jump.transport (N := 257) (f := f)
    (by decide) (by decide) (by decide) (by rw [f16]; decide)
  rwa [f1, f4, f16] at h

theorem triple_64_128_256 : Triple 64 128 256 := by
  obtain ⟨f, sf, f1, f16⟩ :=
    (triple_iff (N := 257) (by decide) (by decide) (by decide)).mp triple_one_sixteen_256
  have hpow := actN_pow_of_triple_one_pow_sq (N := 257) (n := 4)
    (by decide) (by decide) sf f1 f16
  have f4 : actN 257 f 4 = 64 := hpow 2 (by decide)
  have f8 : actN 257 f 8 = 128 := hpow 3 (by decide)
  have h := triple_four_eight_sixteen.transport (N := 257) (f := f)
    (by decide) (by decide) (by decide) (by rw [f16]; decide)
  rwa [f4, f8, f16] at h

theorem returns_256_16 : Returns 256 16 :=
  .step (by decide) triple_sixteen_64_256
    (.step (by decide) triple_64_128_256 (returns_pow 7).upper)

theorem returns_256_4 : Returns 256 4 :=
  .step (by decide) triple_four_sixteen_256 returns_256_16

theorem returns_256_1 : Returns 256 1 :=
  .step (by decide) triple_one_sixteen_256 returns_256_16

/-! ## Section 4: Far barrier for `Returns y r` with `4 ≤ r < 256 < y` -/

/-- Every `Returns y r` with `4 ≤ r < 256 < y` satisfies `2^(2^2059) ≤ y`. -/
theorem returns_ge_four_below_256_far {r y : ℕ} (h4 : 4 ≤ r) (hr : r < 256)
    (hy : 256 < y) (h : Returns y r) : 2 ^ (2 ^ 2059) ≤ y := by
  induction h with
  | @last c => omega
  | @step c x y hcx htr hrest ih =>
    rcases lt_or_ge x 256 with hx | hx
    · exact ih (h4.trans hcx.le) hx hy
    · rcases h4.eq_or_lt with rfl | h4lt
      · exact four_far_ge hx htr
      · have hxy : x < y := hrest.lt
        let N := y + 1
        obtain ⟨f, sf, _, fx⟩ :=
          (triple_iff (N := N) (by omega) (by omega) (by omega)).mp htr
        have hfix : actN N f 4 = 4 := actN_fix (by rw [sf]; exact h4lt)
        have hmono : actN N f 256 ≤ y := (actN_mono N f hx).trans_eq fx
        obtain ⟨z, t, hz, _, ht, htr4⟩ :=
          returns_256_4.reduce f (by omega) (by rw [sf]; exact hr) hfix
            (hmono.trans_lt (Nat.lt_succ_self y))
        exact (four_far_ge hz htr4).trans (ht.trans hmono)

/-! ## Section 5: Positive witnesses for `Returns y 4` -/

theorem returns_5_4 : Returns 5 4 := .last

theorem returns_6_4 : Returns 6 4 := by
  have s : Slide 4 2 := Slide.mul 2 1
  have htr : Triple 4 5 6 := by
    have := s.triple (jump_pow 0) (by decide) (by decide) le_rfl
    simpa using this
  exact .step (by decide) htr .last

theorem returns_8_4 : Returns 8 4 := by
  have s4 : Slide 4 4 := Slide.mul 1 2
  have htr4 : Triple 4 6 8 := by
    have := s4.triple (jump_pow 1) (by decide) (by decide) le_rfl
    simpa using this
  have s6 : Slide 6 2 := Slide.mul 3 1
  have htr6 : Triple 6 7 8 := by
    have := s6.triple (jump_pow 0) (by decide) (by decide) le_rfl
    simpa using this
  exact .step (by decide) htr4 (.step (by decide) htr6 .last)

theorem returns_16_4 : Returns 16 4 :=
  .step (by decide) triple_four_eight_sixteen (returns_pow 3).upper

/-! ## Section 6: Main classification theorem -/

/-- Unconditional classification of `Returns y 4` for all `y < 2^(2^2059)`. -/
theorem returns_four_iff_lt_tower {y : ℕ} (hy : y < 2 ^ (2 ^ 2059)) :
    Returns y 4 ↔ y = 5 ∨ y = 6 ∨ y = 8 ∨ y = 16 ∨ y = 256 := by
  constructor
  · intro h
    have h4y : 4 < y := h.lt
    rcases lt_or_ge 256 y with h256 | h256
    · exact absurd (returns_ge_four_below_256_far le_rfl (by decide) h256 h) (not_le.mpr hy)
    clear hy
    rcases eq_or_lt_of_le h256 with rfl | hy256
    · exact .inr (.inr (.inr (.inr rfl)))
    rcases lt_or_ge 16 y with h16 | h16
    · have hbar := returns_slide_square_barrier (p := 0) (n := 4)
        (Slide.zero 16) (returns_sixteen Four.jump) (by decide) (by decide) h16 h
      omega
    rcases eq_or_lt_of_le h16 with rfl | hy16
    · exact .inr (.inr (.inr (.inl rfl)))
    rcases lt_or_ge 8 y with h8 | h8
    · cases h with
      | last => omega
      | @step _ x _ h4x htr hrest =>
        rcases lt_or_ge x 8 with hx8 | hx8
        · have hbar := returns_slide_square_barrier (p := 4) (n := 2)
            (Slide.mul 1 2) returns_four h4x hx8 h8 hrest
          omega
        · have hdoub := triple_pow_two_ge (k := 2) (by omega : 2 ^ (2 + 1) ≤ x) htr
          omega
    rcases eq_or_lt_of_le h8 with rfl | hy8
    · exact .inr (.inr (.inl rfl))
    rcases show y = 5 ∨ y = 6 ∨ y = 7 by omega with rfl | rfl | rfl
    · exact .inl rfl
    · exact .inr (.inl rfl)
    · cases h with
      | @step _ x _ h4x htr hrest =>
        have hxlt : x < 7 := hrest.lt
        rcases show x = 5 ∨ x = 6 by omega with rfl | rfl
        · have hbar := returns_slide_square_barrier (p := 4) (n := 1)
            (Slide.mul 2 1) .last (by decide) (by decide) (by decide) hrest
          omega
        · have hgap := RealizeTapeGaps.triple (by decide : 4 < 6) htr
          omega
  · rintro (rfl | rfl | rfl | rfl | rfl)
    · exact returns_5_4
    · exact returns_6_4
    · exact returns_8_4
    · exact returns_16_4
    · exact returns_256_4

private theorem two_five_six_lt_tower (m : ℕ) (hm : 8 < m) : 256 < 2 ^ (2 ^ m) :=
  lt_of_eq_of_lt (show (256 : ℕ) = 2 ^ 8 by decide)
    (Nat.pow_lt_pow_right Nat.one_lt_two (hm.trans (Nat.lt_two_pow_self)))

/-- Corollary for `y ≤ 256`. -/
theorem returns_four_iff_le_256 {y : ℕ} (hy : y ≤ 256) :
    Returns y 4 ↔ y = 5 ∨ y = 6 ∨ y = 8 ∨ y = 16 ∨ y = 256 :=
  returns_four_iff_lt_tower (hy.trans_lt (two_five_six_lt_tower 2059 (by decide)))

/-- Explicit refutation of `Returns 12 4`. -/
theorem not_returns_twelve_four : ¬ Returns 12 4 := fun h => by
  have := (returns_four_iff_le_256 (by decide)).mp h
  omega

end LogicUnity.CrossRepo.GeminiMixedReturnsFourLtTower

#print axioms LogicUnity.CrossRepo.GeminiMixedReturnsFourLtTower.triple_comp
#print axioms LogicUnity.CrossRepo.GeminiMixedReturnsFourLtTower.triple_pow_two_ge
#print axioms LogicUnity.CrossRepo.GeminiMixedReturnsFourLtTower.triple_pow_two_gt
#print axioms LogicUnity.CrossRepo.GeminiMixedReturnsFourLtTower.triple_four_eight_ge
#print axioms LogicUnity.CrossRepo.GeminiMixedReturnsFourLtTower.returns_slide_square_barrier
#print axioms LogicUnity.CrossRepo.GeminiMixedReturnsFourLtTower.actN_pow_of_triple_one_pow_sq
#print axioms LogicUnity.CrossRepo.GeminiMixedReturnsFourLtTower.returns_256_4
#print axioms LogicUnity.CrossRepo.GeminiMixedReturnsFourLtTower.returns_ge_four_below_256_far
#print axioms LogicUnity.CrossRepo.GeminiMixedReturnsFourLtTower.returns_four_iff_lt_tower
#print axioms LogicUnity.CrossRepo.GeminiMixedReturnsFourLtTower.returns_four_iff_le_256
#print axioms LogicUnity.CrossRepo.GeminiMixedReturnsFourLtTower.not_returns_twelve_four
