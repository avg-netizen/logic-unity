import LogicUnity.CrossRepo.RoadMixedSeedCriterion
import LogicUnity.CrossRepo.RealizeTapePointwiseFourJump

/-!
# Seed transport: carrying a small monotonicity failure to `(4, 256)`

This module investigates Row 30 of `BLOCKED-OPUS56.md` (part of Row 11,
`MIXED-MINIMA`): whether a small failure of monotonicity for `Triple`
(such as `4 ↦ 8 ↦ 16` against `4 ↦ 7 ↦ t` with `t ≥ 22` in `A_22`, or
`0 ↦ 4 ↦ 8` against `0 ↦ 3 ↦ t` with `t ≥ 22`) can be carried over by a
word to the numbers `4, 256` of the seed `BOGainLimit.gainLimit` so as
to refute a pointwise-least admitted chart (`no_least`).

## Main results

1. **Variable fifth entry at place 6 (`stem_raise`, `six_iff_ge`,
   `no_least_of_smaller_six`, `six_window`)**: For every `e ≥ 256`,
   `[0, 1, 2, 4, e]` is an admitted chart of `stem` (unconditionally),
   `Project seed [0, 1, 2, 4, e, t] ↔ Triple 4 e t`, and every such `t`
   satisfies `2^(2^2059) ≤ t` (`four_far_ge`). Under `Leveled`, any
   `e ≥ 256` and `t < v` with `Triple 4 e t` refutes `∃ ys, Least seed ys`.
2. **Obstruction 1 — non-preservation of failures (`transport_destroys_failure`,
   `destroy_four_seven_eight`, `destroy_zero_three_four`)**: Word transport
   (`Triple.transport`) carries the positive witness forward, but does not
   reflect `Triple`. For any `c < e₁ < e₂ < t₂` with `Triple c e₂ t₂`,
   transporting `(c, e₁) ↦ (c, e₂)` via `pairWord e₁ e₂` lands on a pair
   that already achieves `t₂` while strictly raising the transported
   endpoint (`t₂ < actN N f t₂`).
3. **Obstruction 2 — barriers at `(4, 256)` (`transport_to_seed_four_far`,
   `transport_to_seed_four_eight_sixteen`, `transport_landing_at_256_ge_v`,
   `fix_seed_cannot_beat_six`, `fix_seed_cannot_beat_seven`,
   `quad_transport_to_seed_far`)**:
   - Any word `f` at level `N` transporting a triple `Triple c e₂ t₂`
     with `c < e₁ < e₂ < t₂` so that `actN N f c = 4`, `actN N f e₁ = 256`,
     and `actN N f t₂ < N` forces `2^(2^2059) ≤ actN N f t₂ < N`. No table
     `A_N` with `N ≤ 2^(2^2059)` can witness such a transport without
     saturating.
   - Any word sending `(c, e₂) ↦ (4, 256)` directly yields `v ≤ actN N f t₂`.
   - Any word fixing both `4` and `256` has `256 < sigN N f` and is
     inflationary (`k ≤ actN N f k`), so it can never lower a witness at
     place 6 or place 7 below `v` or `w`.
   - Any word transporting a `Quad c e t s` (`c < e`) to `(4, 256)` forces
     `2^(2^2059) ≤ actN N f t` and `tower (C2 16) ≤ actN N f s < N`.
4. **Conditional `Returns.reduce` descent (`cheaper_seed_of_returns`,
   `no_least_of_returns`)**: Generalizing `RealizeTapePointwise.cheaper`,
   given a word `h` with `0 ↦ 4 ↦ 8` and `h(a) ≤ 256` for some `a > 8`
   (e.g. `jumpWord 4` with `a = 9`, `h(9) = 17` in `A_22`), if a witness
   `u` for `Triple 4 256 v` satisfies `512 ≤ y ≤ actN N u 8` for some `y`
   with `Returns y 4`, then `∃ x t, y ≤ x ∧ x < t ∧ t < v ∧ Triple 4 x t`,
   refuting `∃ ys, Least seed ys` under `Leveled`.
-/

namespace LogicUnity.CrossRepo.GeminiSeedTransport

open LogicUnity.TrackA LogicUnity.TrackA.Raw LaverFBridge RawBLPWellFormed
open AppFiniteCriticalAction AppFiniteSourceSupply RealizeRowSolver RealizeFiniteOrbits
open RealizeTapeRecognition RealizeTapeMinimum RealizeAdmittedChart OmegaLinedSeeds
open RealizeTapePointwise RoadMixedMinima RoadMixedLeastSix RoadMixedLeastSeven
open RoadMixedSeedCriterion
open AppDyadicCritical (Leveled)
open AppSingleLevelQiEvaluator (finite_gap)
open BOPath.Above.Product PointerCover.Stack

local notation "seed" => BOGainLimit.gainLimit


/-! ## Section 1: Variable fifth entry at place 6 -/

section VariableFifth

/-- Raising the fifth entry of `[0, 1, 2, 4, 256]` to any `e ≥ 256` remains admitted for `stem`. -/
theorem stem_raise {e : ℕ} (he : 256 ≤ e) : Admitted stem [0, 1, 2, 4, e] := by
  have tr : Triple 2 4 e := RoadStem256.triple_two_four.raise (by decide) (by decide) he
  obtain ⟨N, hN⟩ : ∃ N, N = e + 9 := ⟨_, rfl⟩
  obtain ⟨v, s, v₀, v₁⟩ := (triple_iff (N := N) (by omega) (by omega) (by omega)).mp tr
  obtain ⟨W, p⟩ := orbit_pull N v
  obtain ⟨c, g₀, g₁, _⟩ := generator_small (show 9 ≤ N by omega)
  have p₀ := p 0
  have p₁ := p 1
  have p₂ := p 2
  simp only [RealizeFiniteOrbits.orbit] at p₀ p₁ p₂
  rw [c, s] at p₀
  rw [c, s, g₀, v₀] at p₁
  rw [c, s, g₀, g₁, v₀, v₁] at p₂
  have W0 : sigN N W = 0 := by
    by_contra q
    have f := actN_fix (N := N) (a := W) (Nat.pos_of_ne_zero q)
    omega
  have st := RoadStem256.stem_least.1
  refine ⟨st.valid, rfl, by simp; omega, ?_⟩
  intro r m
  have hstem : stem = [([0, 1, 2], 1), ([0, 1, 2, 3], 1), ([0, 1, 2, 3, 4], 2)] := by decide
  rw [hstem] at m
  simp only [List.mem_cons, List.not_mem_nil, or_false] at m
  rcases m with rfl | rfl | rfl
  · exact st.rows ([0, 1, 2], 1) (by decide)
  · exact st.rows ([0, 1, 2, 3], 1) (by decide)
  · refine (witness_at (N := N) (by simp [RealizeTapeRecognition.read]; omega) _).mpr
      ⟨W, ⟨by simp [RealizeTapeRecognition.read], W0⟩, ?_⟩
    intro i l
    simp only [List.map, List.length_cons, List.length_nil] at l
    rcases show i = 0 ∨ i = 1 ∨ i = 2 by omega with rfl | rfl | rfl
    · exact p₀.symm
    · exact p₁.symm
    · exact p₂.symm

/-- Behind `[0, 1, 2, 4, e]` with `e ≥ 256`, a sixth entry `t` passes `seed` iff `Triple 4 e t`. -/
theorem six_iff_ge {e t : ℕ} (he : 256 ≤ e) :
    Project seed [0, 1, 2, 4, e, t] ↔ Triple 4 e t := by
  constructor
  · intro h
    have r := h.rows ([3, 4, 5, 6], 1) (by rw [gain_rows]; simp)
    exact r.resolve_left (by simp [pins])
  · intro h
    have lt : 2 * e - 4 ≤ t := by
      have := RealizeTapeGaps.triple (show 4 < e by omega) h
      omega
    obtain ⟨N, hN⟩ : ∃ N, N = t + 9 := ⟨_, rfl⟩
    obtain ⟨v, s, v₀, v₁⟩ := (triple_iff (N := N) (by omega) (by omega) (by omega)).mp h
    obtain ⟨W, p⟩ := orbit_pull N v
    obtain ⟨c, g₀, g₁, _⟩ := generator_small (show 9 ≤ N by omega)
    have p₀ := p 0
    have p₁ := p 1
    have p₂ := p 2
    simp only [RealizeFiniteOrbits.orbit] at p₀ p₁ p₂
    rw [c, s] at p₀
    rw [c, s, g₀, v₀] at p₁
    rw [c, s, g₀, g₁, v₀, v₁] at p₂
    have W0 : sigN N W = 0 := by
      by_contra q
      have f := actN_fix (N := N) (a := W) (Nat.pos_of_ne_zero q)
      omega
    have st := (stem_raise he).rows
    refine ⟨by rw [gain_limit_shape]; exact factor_block.root.valid,
      by rw [gain_rows]; simp, by simp; omega, ?_⟩
    intro r m
    rw [gain_rows] at m
    simp only [List.mem_cons, List.not_mem_nil, or_false] at m
    rcases m with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact .inr (st ([0, 1, 2], 1) (by decide))
    · exact .inr (st ([0, 1, 2, 3], 1) (by decide))
    · exact .inr (st ([0, 1, 2, 3, 4], 2) (by decide))
    · change Pass [0, 1, 2, 4, e, t] 3
      refine .inr ((witness_at (N := N) (by simp; omega) _).mpr ⟨W, ⟨by simp, W0⟩, ?_⟩)
      intro i l
      simp only [List.length_cons, List.length_nil] at l
      rcases show i = 0 ∨ i = 1 ∨ i = 2 by omega with rfl | rfl | rfl
      · exact p₀.symm
      · exact p₁.symm
      · exact p₂.symm
    · exact .inr h
    · change Pass [4, e, t] 2
      obtain ⟨a, b⟩ := pair_actions (show 4 < t by omega) (show t < N by omega)
      refine .inr ((witness_at (N := N) (by simp; omega) _).mpr ⟨_, ⟨by simp, a⟩, ?_⟩)
      intro i l
      simp only [List.length_cons, List.length_nil] at l
      obtain rfl : i = 0 := by omega
      exact b
    · change Pass [t] 1
      obtain ⟨a, _⟩ := pair_actions (show t < t + 1 by omega) (show t + 1 < N by omega)
      refine .inr ((witness_at (N := N) (by simp; omega) _).mpr ⟨_, ⟨by simp, a⟩, ?_⟩)
      intro i l
      simp only [List.length_cons, List.length_nil] at l
      omega
    · change Pass [0, 1, 2] 3
      refine .inr ((witness_at (N := N) (by simp; omega) _).mpr ⟨_, ⟨by simp, c⟩, ?_⟩)
      intro i l
      simp only [List.length_cons, List.length_nil] at l
      omega

/-- Every `Triple 4 e t` with `e ≥ 256` satisfies `2^(2^2059) ≤ t`. -/
theorem four_far_ge {e t : ℕ} (he : 256 ≤ e) (h : Triple 4 e t) : 2 ^ (2 ^ 2059) ≤ t :=
  four_far (RoadStem256.triple_two_four.raise (by decide) (by decide) he) h

/-- Under `Leveled`, any `e ≥ 256` and `t < v` with `Triple 4 e t` refutes `∃ ys, Least seed ys`. -/
theorem no_least_of_smaller_six (H : Leveled) {e t v : ℕ} (he : 256 ≤ e)
    (mv : ∀ u, Triple 4 256 u → v ≤ u) (tv : Triple 4 256 v)
    (h : Triple 4 e t) (lt : t < v) : ¬ ∃ ys, Least seed ys := by
  rintro ⟨ys, l⟩
  obtain ⟨v', _, tv', mv', _, hmin⟩ := gain_six H l
  obtain rfl : v' = v := (mv' v tv).antisymm (mv v' tv')
  obtain ⟨zs, hadm, ws, rfl⟩ := ((six_iff_ge he).mpr h).extend H
  have hle := hmin _ hadm
  simp [RealizeTapeRecognition.read] at hle
  exact absurd hle (not_le.mpr lt)

/-- Any `e ≥ 256` beating `v` at place 6 lies strictly in `(256, t)` with `t < v`. -/
theorem six_window {e t v : ℕ} (he : 256 ≤ e)
    (mv : ∀ u, Triple 4 256 u → v ≤ u) (h : Triple 4 e t) (lt : t < v) :
    256 < e ∧ e < t ∧ t < v := by
  have he' : 256 < e := by
    refine he.lt_of_ne ?_
    rintro rfl
    exact absurd (mv t h) (by omega)
  have het : e < t := by
    have := RealizeTapeGaps.triple (by omega : 4 < e) h
    omega
  exact ⟨he', het, lt⟩

end VariableFifth

/-! ## Section 2: Inflation of `actN` and `Quad.transport` -/

section ActionInflation

/-- Every word is inflationary below the level cap: `k ≤ actN N f k` for `k < N`. -/
theorem le_actN {N : ℕ} (f : LTerm) : ∀ {k : ℕ}, k < N → k ≤ actN N f k
  | 0, _ => Nat.zero_le _
  | k + 1, hk => by
    by_cases hlt : k + 1 < sigN N f
    · rw [actN_fix hlt]
    · by_cases heq : sigN N f = k + 1
      · have hmv := actN_moves (N := N) (a := f) (by omega)
        rw [heq] at hmv
        omega
      · have ih := le_actN f (Nat.lt_of_succ_lt hk)
        by_cases hcap : actN N f k < N
        · have hst := actN_strict_active (show k < k + 1 by omega) hcap
          omega
        · have hmo := actN_mono N f (show k ≤ k + 1 by omega)
          omega

/-- Every active index strictly increases under `actN`: `k < actN N f k` for `sigN N f ≤ k < N`. -/
theorem lt_actN_of_ge_sigN {N : ℕ} {f : LTerm} :
    ∀ {k : ℕ}, sigN N f ≤ k → k < N → k < actN N f k
  | k, hge, hk => by
    rcases hge.eq_or_lt with rfl | hgt
    · exact actN_moves hk
    · cases k with
      | zero => omega
      | succ j =>
        have ih := lt_actN_of_ge_sigN (by omega : sigN N f ≤ j) (Nat.lt_of_succ_lt hk)
        by_cases hcap : actN N f j < N
        · have hst := actN_strict_active (show j < j + 1 by omega) hcap
          omega
        · have hmo := actN_mono N f (show j ≤ j + 1 by omega)
          omega

/-- A fixed point below `N` lies strictly below `sigN N f`. -/
theorem sigN_gt_of_fix {N : ℕ} {f : LTerm} {k : ℕ} (hk : k < N) (hfix : actN N f k = k) :
    k < sigN N f := by
  by_contra h
  have := lt_actN_of_ge_sigN (by omega : sigN N f ≤ k) hk
  omega

/-- Word transport for `Quad`, analogous to `Triple.transport`. -/
theorem Quad.transport {N c e t s : ℕ} {f : LTerm} (q : Quad c e t s)
    (hsN : s < N) (hfs : actN N f s < N) :
    Quad (actN N f c) (actN N f e) (actN N f t) (actN N f s) := by
  obtain ⟨g, sc, g0, g1, g2⟩ := q.level hsN
  refine ⟨N, .dot f g, hfs, by rw [sigN_app, sc], ?_, ?_, ?_⟩
  · have h := actN_app N f g c
    rwa [g0] at h
  · have h := actN_app N f g e
    rwa [g1] at h
  · have h := actN_app N f g t
    rwa [g2] at h

end ActionInflation

/-! ## Section 3: Obstruction 1 — single-word transport destroys monotonicity failures -/

section NonReflection

theorem triple_zero_four_eight : Triple 0 4 8 := jump_pow 2

theorem triple_four_eight_sixteen : Triple 4 8 16 := Four.jump.square

/-- Carrying a monotonicity failure `(c, e₁)` vs `(c, e₂, t₂)` forward by `pairWord e₁ e₂`
    lands `(c, e₁)` on `(c, e₂)` where `t₂` is already achieved, while strictly raising `t₂`. -/
theorem transport_destroys_failure {N c e₁ e₂ t₂ : ℕ}
    (hce₁ : c < e₁) (he : e₁ < e₂) (het : e₂ < t₂) (htN : t₂ < N) (h : Triple c e₂ t₂) :
    let f := pairWord e₁ e₂
    sigN N f = e₁ ∧ actN N f c = c ∧ actN N f e₁ = e₂ ∧
      t₂ < actN N f t₂ ∧ Triple c (actN N f e₁) t₂ := by
  dsimp only
  obtain ⟨hsig, hact⟩ := pair_actions he (het.trans htN)
  refine ⟨hsig, actN_fix (by omega), hact,
    lt_actN_of_ge_sigN (by omega) htN, by rwa [hact]⟩

/-- Concrete instance for `4 ↦ 8 ↦ 16` against `4 ↦ 7 ↦ t` (`t ≥ 22` in `A_22`). -/
theorem destroy_four_seven_eight {N : ℕ} (hN : 16 < N) :
    let f := pairWord 7 8
    sigN N f = 7 ∧ actN N f 4 = 4 ∧ actN N f 7 = 8 ∧
      16 < actN N f 16 ∧ Triple 4 (actN N f 7) 16 :=
  transport_destroys_failure (by decide) (by decide) (by decide) hN triple_four_eight_sixteen

/-- Concrete instance for `0 ↦ 4 ↦ 8` against `0 ↦ 3 ↦ t` (`t ≥ 22` in `A_22`). -/
theorem destroy_zero_three_four {N : ℕ} (hN : 8 < N) :
    let f := pairWord 3 4
    sigN N f = 3 ∧ actN N f 0 = 0 ∧ actN N f 3 = 4 ∧
      8 < actN N f 8 ∧ Triple 0 (actN N f 3) 8 :=
  transport_destroys_failure (by decide) (by decide) (by decide) hN triple_zero_four_eight

end NonReflection

/-! ## Section 4: Obstruction 2 — barriers at `(4, 256)` -/

section SeedBarriers

/-- Any word transporting a triple `c ↦ e₂ ↦ t₂` (`c < e₁ < e₂ < t₂`) with `f(c) = 4`,
    `f(e₁) = 256`, and `f(t₂) < N` forces `2^(2^2059) ≤ f(t₂) < N`. -/
theorem transport_to_seed_four_far {N c e₁ e₂ t₂ : ℕ} {f : LTerm}
    (hce₁ : c < e₁) (he : e₁ < e₂) (het : e₂ < t₂) (htN : t₂ < N) (ht : Triple c e₂ t₂)
    (hfc : actN N f c = 4) (hfe₁ : actN N f e₁ = 256) (hft₂ : actN N f t₂ < N) :
    256 < actN N f e₂ ∧ Triple 4 (actN N f e₂) (actN N f t₂) ∧
      2 ^ (2 ^ 2059) ≤ actN N f t₂ ∧ 2 ^ (2 ^ 2059) < N := by
  have hfe₁_lt : actN N f e₁ < N :=
    (actN_mono N f (he.le.trans het.le)).trans_lt hft₂
  have h256 : 256 < actN N f e₂ := by
    have := actN_strict_active he hfe₁_lt
    rwa [hfe₁] at this
  have htr : Triple 4 (actN N f e₂) (actN N f t₂) := by
    have := ht.transport (hce₁.trans he) het htN hft₂
    rwa [hfc] at this
  have hfar : 2 ^ (2 ^ 2059) ≤ actN N f t₂ := four_far_ge h256.le htr
  exact ⟨h256, htr, hfar, hfar.trans_lt hft₂⟩

/-- Specialization to `4 ↦ 8 ↦ 16` with `f(4) = 4`, `f(7) = 256`. -/
theorem transport_to_seed_four_eight_sixteen {N : ℕ} {f : LTerm}
    (hN : 16 < N) (hf4 : actN N f 4 = 4) (hf7 : actN N f 7 = 256) (hf16 : actN N f 16 < N) :
    256 < actN N f 8 ∧ Triple 4 (actN N f 8) (actN N f 16) ∧
      2 ^ (2 ^ 2059) ≤ actN N f 16 ∧ 2 ^ (2 ^ 2059) < N :=
  transport_to_seed_four_far (by decide) (by decide) (by decide) hN
    triple_four_eight_sixteen hf4 hf7 hf16

/-- Sending `(c, e)` directly to `(4, 256)` produces a `Triple 4 256 (f t)`, hence `v ≤ f t`. -/
theorem transport_landing_at_256_ge_v {N c e t v : ℕ} {f : LTerm}
    (hce : c < e) (het : e < t) (htN : t < N) (ht : Triple c e t)
    (mv : ∀ u, Triple 4 256 u → v ≤ u)
    (hfc : actN N f c = 4) (hfe : actN N f e = 256) (hft : actN N f t < N) :
    v ≤ actN N f t := by
  have htr : Triple 4 256 (actN N f t) := by
    have := ht.transport hce het htN hft
    rwa [hfc, hfe] at this
  exact mv _ htr

/-- A word fixing `256` has `256 < sigN N f` and cannot lower any `t ≥ v` below `v`. -/
theorem fix_seed_cannot_beat_six {N t v : ℕ} {f : LTerm}
    (h256 : 256 < N) (htN : t < N) (hf256 : actN N f 256 = 256) (hv : v ≤ t) :
    256 < sigN N f ∧ v ≤ actN N f t :=
  ⟨sigN_gt_of_fix h256 hf256, hv.trans (le_actN f htN)⟩

/-- Likewise, a word fixing `256` cannot lower any `s ≥ w` below `w`. -/
theorem fix_seed_cannot_beat_seven {N s w : ℕ} {f : LTerm}
    (h256 : 256 < N) (hsN : s < N) (hf256 : actN N f 256 = 256) (hw : w ≤ s) :
    256 < sigN N f ∧ w ≤ actN N f s :=
  ⟨sigN_gt_of_fix h256 hf256, hw.trans (le_actN f hsN)⟩

/-- Unconditional lower bound on any `Quad 4 256 t s`: `tower (C2 16) ≤ s`. -/
theorem quad_seed_tower {t s : ℕ} (hq : Quad 4 256 t s) :
    RealizeTapePointwise.tower (C2 16) ≤ s := by
  obtain ⟨ht, hs⟩ := quad_lt hq
  obtain ⟨M, hM⟩ : ∃ M, M = s + 1 := ⟨_, rfl⟩
  obtain ⟨q, sq, q₀, q₁, q₂⟩ := hq.level (show s < M by omega)
  obtain ⟨g_sig, g₀, g₁, g₂, _⟩ := generator_small (show 9 ≤ M by omega)
  have E₀ : TripleAt M 4 256 t := ⟨q, sq, q₀, q₁⟩
  have f₀ : actN M (.dot q q) 256 = t := by
    have i := actN_app M q q 4
    rwa [q₀, q₁] at i
  have f₁ : actN M (.dot q q) t = s := by
    have i := actN_app M q q 256
    rwa [q₁, q₂] at i
  have E₁ : TripleAt M 4 t s :=
    E₀.push (actN_fix (by rw [sigN_app, sq, q₀]; omega)) f₀ f₁
  have k : Chain 4 256 2 s :=
    .snoc (.snoc (.nil (by decide)) (by omega) (E₀.triple (by omega) (by omega) (by omega)))
      (by omega) (E₁.triple (by omega) (by omega) (by omega))
  have c := double_chain RoadStem256.triple_two_four (by decide) (by decide) k
  have r := c.column_count (jump_pow 0)
    ⟨M, .gen, by omega, g_sig, g₀, g₁, g₂⟩ (by decide) (by decide) (by decide)
  have e : (2 : ℕ) ^ (2 ^ 2) = 16 := by norm_num
  rw [e, Nat.zero_add] at r
  exact r

/-- Transporting any `Quad c e t s` to `(4, 256)` forces both the place-6 barrier `2^(2^2059)`
    and the place-7 barrier `tower (C2 16) < N`. -/
theorem quad_transport_to_seed_far {N c e t s : ℕ} {f : LTerm}
    (hsN : s < N) (hq : Quad c e t s)
    (hfc : actN N f c = 4) (hfe : actN N f e = 256) (hfs : actN N f s < N) :
    Quad 4 256 (actN N f t) (actN N f s) ∧
      2 ^ (2 ^ 2059) ≤ actN N f t ∧
      RealizeTapePointwise.tower (C2 16) ≤ actN N f s ∧
      RealizeTapePointwise.tower (C2 16) < N := by
  have hq' : Quad 4 256 (actN N f t) (actN N f s) := by
    have := Quad.transport hq hsN hfs
    rwa [hfc, hfe] at this
  have h6 : 2 ^ (2 ^ 2059) ≤ actN N f t :=
    four_far RoadStem256.triple_two_four (quad_six hq')
  have h7 : RealizeTapePointwise.tower (C2 16) ≤ actN N f s := quad_seed_tower hq'
  exact ⟨hq', h6, h7, h7.trans_lt hfs⟩

end SeedBarriers

/-! ## Section 5: Conditional `Returns.reduce` descent at `(4, 256)` -/

section ConditionalDescent

/-- Generalizing `RealizeTapePointwise.cheaper` to `(4, 256)`: given a witness `u` for
    `Triple 4 256 z` at level `N = z + 1`, a word `h` with `0 ↦ 4 ↦ 8` and `h(m) ≤ 256`
    for some `m > 8`, and any `y` with `Returns y 4` and `512 ≤ y ≤ actN N u 8`,
    there is a strictly cheaper triple `Triple 4 x t` with `y ≤ x < t < z`. -/
theorem cheaper_seed_of_returns {z m y : ℕ} {u h : LTerm}
    (hz : 256 < z)
    (su : sigN (z + 1) u = 4) (u₄ : actN (z + 1) u 4 = 256) (u₂₅₆ : actN (z + 1) u 256 = z)
    (h₀ : actN (z + 1) h 0 = 4) (h₄ : actN (z + 1) h 4 = 8)
    (hm : 8 < m) (hm256 : actN (z + 1) h m ≤ 256)
    (hy512 : 512 ≤ y) (hyu : y ≤ actN (z + 1) u 8) (hret : Returns y 4) :
    ∃ x t, y ≤ x ∧ x < t ∧ t < z ∧ Triple 4 x t := by
  let N := z + 1
  have zn : z < N := Nat.lt_succ_self z
  have u₀ : actN N u 0 = 0 := actN_fix (by rw [su]; decide)
  let F := LTerm.dot u h
  have F₀ : actN N F 0 = 256 := by
    have i := actN_app N u h 0
    rwa [u₀, h₀, u₄] at i
  have F₂₅₆ : actN N F 256 = actN N u 8 := by
    have i := actN_app N u h 4
    rwa [u₄, h₄] at i
  have Fm : actN N F (actN N u m) ≤ z := by
    have i := actN_app N u h m
    rw [i]
    exact (actN_mono N u hm256).trans_eq u₂₅₆
  have u8_lt : actN N u 8 < N :=
    (actN_mono N u (by decide : 8 ≤ 256)).trans_lt (u₂₅₆.trans_lt zn)
  have y_lt_N : y < N := hyu.trans_lt u8_lt
  have y_lt_um : y < actN N u m :=
    hyu.trans_lt (actN_strict_active hm u8_lt)
  have Fy_lt_z : actN N F y < z := by
    have h1 : actN N F y < actN N F (actN N u m) :=
      actN_strict_active y_lt_um ((actN_mono N F y_lt_um.le).trans_lt (Fm.trans_lt zn))
    exact h1.trans_le Fm
  have tr0 : Triple 0 256 y := (jump_pow 8).raise (by decide) (by decide) hy512
  obtain ⟨g, sg, _, g₂₅₆⟩ :=
    (triple_iff (N := N) (by omega) (by omega) y_lt_N).mp tr0
  let W := LTerm.dot F g
  have sW : sigN N W = 256 := by rw [sigN_app, sg, F₀]
  have W_fix : actN N W 4 = 4 := actN_fix (by rw [sW]; decide)
  have Wy_le : actN N W y ≤ actN N F y := by
    have h1 := actN_mono N W (hyu.trans_eq F₂₅₆.symm)
    have h2 := actN_app N F g 256
    rw [g₂₅₆] at h2
    exact h1.trans_eq h2
  obtain ⟨x, t, hx, hxt, htle, htr⟩ :=
    hret.reduce W y_lt_N (by rw [sW]; omega) W_fix (Wy_le.trans_lt (Fy_lt_z.trans zn))
  exact ⟨x, t, hx, hxt, htle.trans_lt (Wy_le.trans_lt Fy_lt_z), htr⟩

/-- Under `Leveled`, if the hypotheses of `cheaper_seed_of_returns` hold for the minimal
    place-6 value `v`, then `BOGainLimit.gainLimit` has no pointwise-least admitted chart. -/
theorem no_least_of_returns (H : Leveled) {v m y : ℕ} {u h : LTerm}
    (mv : ∀ t, Triple 4 256 t → v ≤ t) (tv : Triple 4 256 v)
    (su : sigN (v + 1) u = 4) (u₄ : actN (v + 1) u 4 = 256) (u₂₅₆ : actN (v + 1) u 256 = v)
    (h₀ : actN (v + 1) h 0 = 4) (h₄ : actN (v + 1) h 4 = 8)
    (hm : 8 < m) (hm256 : actN (v + 1) h m ≤ 256)
    (hy512 : 512 ≤ y) (hyu : y ≤ actN (v + 1) u 8) (hret : Returns y 4) :
    ¬ ∃ ys, Least seed ys := by
  have hv : 256 < v := by
    have := RealizeTapeGaps.triple (by decide : 4 < 256) tv
    omega
  obtain ⟨x, t, hx, _, htv, htr⟩ :=
    cheaper_seed_of_returns hv su u₄ u₂₅₆ h₀ h₄ hm hm256 hy512 hyu hret
  exact no_least_of_smaller_six H (by omega : 256 ≤ x) mv tv htr htv

end ConditionalDescent

end LogicUnity.CrossRepo.GeminiSeedTransport

#print axioms LogicUnity.CrossRepo.GeminiSeedTransport.stem_raise
#print axioms LogicUnity.CrossRepo.GeminiSeedTransport.six_iff_ge
#print axioms LogicUnity.CrossRepo.GeminiSeedTransport.four_far_ge
#print axioms LogicUnity.CrossRepo.GeminiSeedTransport.no_least_of_smaller_six
#print axioms LogicUnity.CrossRepo.GeminiSeedTransport.six_window
#print axioms LogicUnity.CrossRepo.GeminiSeedTransport.le_actN
#print axioms LogicUnity.CrossRepo.GeminiSeedTransport.lt_actN_of_ge_sigN
#print axioms LogicUnity.CrossRepo.GeminiSeedTransport.sigN_gt_of_fix
#print axioms LogicUnity.CrossRepo.GeminiSeedTransport.Quad.transport
#print axioms LogicUnity.CrossRepo.GeminiSeedTransport.transport_destroys_failure
#print axioms LogicUnity.CrossRepo.GeminiSeedTransport.destroy_four_seven_eight
#print axioms LogicUnity.CrossRepo.GeminiSeedTransport.destroy_zero_three_four
#print axioms LogicUnity.CrossRepo.GeminiSeedTransport.transport_to_seed_four_far
#print axioms LogicUnity.CrossRepo.GeminiSeedTransport.transport_to_seed_four_eight_sixteen
#print axioms LogicUnity.CrossRepo.GeminiSeedTransport.transport_landing_at_256_ge_v
#print axioms LogicUnity.CrossRepo.GeminiSeedTransport.fix_seed_cannot_beat_six
#print axioms LogicUnity.CrossRepo.GeminiSeedTransport.fix_seed_cannot_beat_seven
#print axioms LogicUnity.CrossRepo.GeminiSeedTransport.quad_seed_tower
#print axioms LogicUnity.CrossRepo.GeminiSeedTransport.quad_transport_to_seed_far
#print axioms LogicUnity.CrossRepo.GeminiSeedTransport.cheaper_seed_of_returns
#print axioms LogicUnity.CrossRepo.GeminiSeedTransport.no_least_of_returns
