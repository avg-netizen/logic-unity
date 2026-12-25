import LogicUnity.CrossRepo.GeminiMixedMinimaResidual2

/-!
# MIXED-MINIMA Residual 2: Refutation of `floorChart` / `U12_floor` and Higher-Column Lower Bounds

This module resolves the open `floorChart` admissibility question of `RoadMixedMinimaResidualColumns`
and `GeminiMixedMinimaResidual2` (item #11 of `BLOCKED-OPUS56.md`, MIXED-MINIMA Residual 2):

1. **Higher-column amplification (`Quad.lift_chain`)**:
   Every `Quad c e a ε₀` (`c ↦ e ↦ a ↦ ε₀`) lifts any chain `Chain a ε₀ n ε` to
   `Chain c e (2 ^ (C2 (2 ^ n))) ε` via Dougherty's Lemmas 5, 4, and 3 (`quad_chain`,
   `QChain.column`, `double_chain`). At `n = 0`, this yields `Quad.chain_two : Chain c e 2 ε₀`.

2. **Unconditional refutation of `U12_floor`, `Admitted gainLimit floorChart`, and `Least gainLimit floorChart`**:
   - `quad_four_lower`: for any `x4, x5, x6`, `Triple 2 4 x4 → Quad 4 x4 x5 x6 → tower (C2 16) ≤ x6`.
   - `quad_four_256_lower`: unconditionally (using `RoadStem256.triple_two_four`),
     `Quad 4 256 x5 x6 → tower (C2 16) ≤ x6`.
   - `not_U12_floor`: `¬ U12_floor` (and `not_quad_four_256_C2_8 : ¬ ∃ x5, Quad 4 256 x5 (tower (C2 8))`).
   - `not_floorChart_admitted` and `not_floorChart_least`: unconditionally,
     `¬ Admitted BOGainLimit.gainLimit floorChart` and `¬ Least BOGainLimit.gainLimit floorChart`.

3. **Unconditional higher-column lower bounds for `BOGainLimit.gainLimit`**:
   For every admitted chart `[x0, ..., x9]` of `BOGainLimit.gainLimit`:
   - `x0 + tower (C2 16) ≤ x6` (`gain_x6_lower`)
   - `x0 + tower (C2 (2 ^ 256)) ≤ x7` (`gain_x7_lower`, already forced by `q` and `r` alone via `gain_x7_from_qr`)
   - `x0 + tower (C2 (2 ^ (2 ^ (2 ^ 2059)))) ≤ x8` (`gain_x8_lower`)
   - `x0 + tower (C2 (2 ^ (2 ^ (2 ^ (C2 16))))) ≤ x9` (`gain_x9_lower`)
   These assemble into `sharpFloorChart`, strictly above `floorChart` at indices 6, 7, 8, and 9
   (`floorChart_lt_sharpFloorChart`), with `gain_sharpFloor` and `sharpFloor_least_of_admitted`.

4. **Refutation of `linkedFloor U` on linked Mixed tapes with a step-1 row at `[3, 4, 5, 6]`**:
   - `linked_quad_row_lower`: if a valid linked tape `stem ++ U` contains `([3, 4, 5, 6], 1)`, then
     every admitted chart satisfies `ys[0] + tower (C2 16) ≤ ys[6]`.
   - `not_linkedFloor_admitted_of_q`: whenever `U` starts with `U[1] = ([3, 4, 5, 6], 1)` (as in
     `factorRows` and any linked Mixed tape beginning with `p, q`), `¬ Admitted (stem ++ U) (linkedFloor U)`
     and `¬ Least (stem ++ U) (linkedFloor U)`.
-/

namespace LogicUnity.CrossRepo.GeminiMixedMinimaFloorRefutation

open LogicUnity.TrackA LogicUnity.TrackA.Raw LaverFBridge RawBLPWellFormed
open AppFiniteCriticalAction AppFiniteSourceSupply RealizeRowSolver RealizeFiniteOrbits
open RealizeTapeRecognition RealizeTapeMinimum RealizeAdmittedChart OmegaLinedSeeds
open RealizeTapePointwise RoadMixedMinima GeminiMixedMinimaResidual2
open BOPath.Above.Product (stem Linked factorRows)

/-! ## Section 1: Strict monotonicity helpers and Quad-to-Chain amplification -/

theorem C2_strictMono : StrictMono C2 := by
  refine strictMono_nat_of_lt_succ fun n => ?_
  show C2 n < C2 n + 2 ^ (C2 n)
  exact Nat.lt_add_of_pos_right (Nat.two_pow_pos _)

theorem tower_strictMono : StrictMono tower := by
  intro a b hab
  show 2 ^ (2 ^ a) < 2 ^ (2 ^ b)
  exact Nat.pow_lt_pow_right (by decide) (Nat.pow_lt_pow_right (by decide) hab)

/-- Every `Quad c e d d'` has strictly increasing points `c < e < d < d'`. -/
theorem Quad.lt {c e d d' : ℕ} (q : Quad c e d d') : c < e ∧ e < d ∧ d < d' := by
  obtain ⟨N, w, hdN, sw, w0, w1, w2⟩ := q
  have hcN : c < N := by
    by_contra h
    have e1 : actN N w c = N := actN_sat (by omega) w
    have e2 : actN N w e = N := actN_sat (by omega) w
    have e3 : actN N w d = N := actN_sat (by omega) w
    omega
  have hce : c < e := by
    have := actN_moves (N := N) (a := w) (by rw [sw]; exact hcN)
    rwa [sw, w0] at this
  have hed : e < d := by
    have heN : e < N := by
      have : e ≤ d' := (actN_mono N w hce.le).trans (by rw [w0, w1]; exact (actN_mono N w ((actN_mono N w hce.le).trans_eq (by rw [w0, w1]))).trans_eq (by rw [w1, w2]))
      omega
    have hact : actN N w e < N := by
      have : d ≤ d' := by
        have h1 : e ≤ d := by
          have := actN_mono N w hce.le; rwa [w0, w1] at this
        have := actN_mono N w h1; rwa [w1, w2] at this
      omega
    have := actN_strict_active (N := N) (a := w) hce hact
    rwa [w0, w1] at this
  have hdd' : d < d' := by
    have := actN_strict_active (N := N) (a := w) hed (by rw [w2]; exact hdN)
    rwa [w1, w2] at this
  exact ⟨hce, hed, hdd'⟩

/-- The first three points of a `Quad` form a `Triple`. -/
theorem Quad.triple_first {c e d d' : ℕ} (q : Quad c e d d') : Triple c e d := by
  have ⟨hce, hed, hdd'⟩ := q.lt
  obtain ⟨N, w, hdN, sw, w0, w1, _⟩ := q
  exact (triple_iff (N := N) (by omega) (by omega) (by omega)).mpr ⟨w, sw, w0, w1⟩

/-- The last three points of a `Quad` form a `Triple` (witnessed by `w · w`). -/
theorem Quad.triple_second {c e d d' : ℕ} (q : Quad c e d d') : Triple e d d' := by
  have ⟨hce, hed, hdd'⟩ := q.lt
  obtain ⟨N, w, hdN, sw, w0, w1, w2⟩ := q
  have hs : sigN N (.dot w w) = e := by rw [sigN_app, sw, w0]
  have h0 : actN N (.dot w w) e = d := by
    have i := actN_app N w w c; rwa [w0, w1] at i
  have h1 : actN N (.dot w w) d = d' := by
    have i := actN_app N w w e; rwa [w1, w2] at i
  exact (triple_iff (N := N) (by omega) (by omega) hdN).mpr ⟨.dot w w, hs, h0, h1⟩

/-- Higher-column amplification: a `Quad c e a ε₀` lifts any chain `Chain a ε₀ n ε`
to a chain `Chain c e (2 ^ (C2 (2 ^ n))) ε` via Dougherty's Lemmas 5, 4, and 3. -/
theorem Quad.lift_chain {c e a ε₀ n ε : ℕ} (z : Quad c e a ε₀) (h : Chain a ε₀ n ε) :
    Chain c e (2 ^ (C2 (2 ^ n))) ε := by
  have ⟨hce, hea, haε⟩ := z.lt
  have hqc : QChain c e a (2 ^ n) ε := quad_chain z hce hea haε h
  have hcol : Chain e a (C2 (2 ^ n)) ε := hqc.column z.triple_first hce hea
  exact double_chain z.triple_first hce hea hcol

/-- Special case `n = 0` of `Quad.lift_chain`: any `Quad c e d d'` gives `Chain c e 2 d'`. -/
theorem Quad.chain_two {c e d d' : ℕ} (z : Quad c e d d') : Chain c e 2 d' := by
  have ⟨_, _, hdd'⟩ := z.lt
  have h := z.lift_chain (Chain.nil hdd')
  have h2 : 2 ^ (C2 (2 ^ 0)) = 2 := by decide
  rwa [h2] at h

/-- Lifting a chain `Chain x3 x4 M b` across the stem's `u : Quad x0 x1 x2 x3` and
`v : Triple x2 x3 x4` gives `x0 + tower (C2 (2 ^ (2 ^ M))) ≤ b`. -/
theorem stem_chain_count {x0 x1 x2 x3 x4 M b : ℕ}
    (t012 : Triple x0 x1 x2) (u : Quad x0 x1 x2 x3) (v : Triple x2 x3 x4)
    (h23 : x2 < x3) (h34 : x3 < x4) (ch : Chain x3 x4 M b) :
    x0 + tower (C2 (2 ^ (2 ^ M))) ≤ b := by
  have ⟨h01, h12, _⟩ := u.lt
  have ch2 : Chain x2 x3 (2 ^ M) b := double_chain v h23 h34 ch
  exact ch2.column_count t012 u h01 h12 h23

/-! ## Section 2: Unconditional refutation of `U12_floor` and `floorChart` -/

/-- Any `Triple 2 4 x4` and `Quad 4 x4 x5 x6` force `tower (C2 16) ≤ x6`. -/
theorem quad_four_lower {x4 x5 x6 : ℕ} (h24 : Triple 2 4 x4) (hq : Quad 4 x4 x5 x6) :
    tower (C2 16) ≤ x6 := by
  have ⟨h4x4, _, _⟩ := hq.lt
  let N := x6 + 9
  obtain ⟨cg, g0, g1, g2, _⟩ := generator_small (show 9 ≤ N by omega)
  have z012 : Triple 0 1 2 :=
    (triple_iff (N := N) (by omega) (by omega) (by omega)).mpr ⟨.gen, cg, g0, g1⟩
  have u0124 : Quad 0 1 2 4 := ⟨N, .gen, by omega, cg, g0, g1, g2⟩
  have hcnt := stem_chain_count z012 u0124 h24 (by decide) h4x4 hq.chain_two
  have h16 : 2 ^ (2 ^ 2) = 16 := by decide
  rw [h16, Nat.zero_add] at hcnt
  exact hcnt

/-- Unconditional lower bound for every `Quad 4 256 x5 x6`. -/
theorem quad_four_256_lower {x5 x6 : ℕ} (hq : Quad 4 256 x5 x6) :
    tower (C2 16) ≤ x6 :=
  quad_four_lower RoadStem256.triple_two_four hq

/-- Stronger refutation: no `x5` whatsoever can witness `Quad 4 256 x5 (tower (C2 8))`. -/
theorem not_quad_four_256_C2_8 : ¬ ∃ x5, Quad 4 256 x5 (tower (C2 8)) := by
  rintro ⟨x5, hq⟩
  have hle : tower (C2 16) ≤ tower (C2 8) := quad_four_256_lower hq
  have hlt : tower (C2 8) < tower (C2 16) := tower_strictMono (C2_strictMono (by decide))
  omega

/-- Unconditional refutation of `U12_floor`. -/
theorem not_U12_floor : ¬ U12_floor :=
  fun h => not_quad_four_256_C2_8 ⟨tower (C2 4), h⟩

/-- Unconditional refutation of `Admitted BOGainLimit.gainLimit floorChart`. -/
theorem not_floorChart_admitted : ¬ Admitted BOGainLimit.gainLimit floorChart :=
  fun h => not_U12_floor (floorChart_admitted_iff.mp h).1

/-- Unconditional refutation of `Least BOGainLimit.gainLimit floorChart`. -/
theorem not_floorChart_least : ¬ Least BOGainLimit.gainLimit floorChart :=
  fun h => not_floorChart_admitted h.1

/-! ## Section 3: Higher-column lower bounds for `BOGainLimit.gainLimit` -/

/-- A `Quad x3 x4 x5 x6` and `StrideTwo x3 x4 x5 x6 x7` already produce `Triple x5 x6 x7`
(generalizing `strideTwo_implies_triple` to arbitrary strictly increasing base points). -/
theorem strideTwo_triple {x3 x4 x5 x6 x7 : ℕ}
    (h34 : x3 < x4) (h45 : x4 < x5) (h56 : x5 < x6) (h67 : x6 < x7)
    (hq : Quad x3 x4 x5 x6) (hr : StrideTwo x3 x4 x5 x6 x7) :
    Triple x5 x6 x7 := by
  obtain ⟨Nq, q, hqN, sq, q0, q1, _⟩ := hq
  obtain ⟨Nr, r, hrN, sr, r0, r1, r2⟩ := hr
  let N := max Nq Nr
  have hqle : Nq ≤ N := le_max_left _ _
  have hrle : Nr ≤ N := le_max_right _ _
  have sq' : sigN N q = x3 := by have := sigN_project hqle q; rw [sq] at this; omega
  have q0' : actN N q x3 = x4 := by have := actN_project hqle q x3; rw [q0] at this; omega
  have q1' : actN N q x4 = x5 := by have := actN_project hqle q x4; rw [q1] at this; omega
  have r0' : actN N r x3 = x5 := by have := actN_project hrle r x3; rw [r0] at this; omega
  have r1' : actN N r x4 = x6 := by have := actN_project hrle r x4; rw [r1] at this; omega
  have r2' : actN N r x5 = x7 := by have := actN_project hrle r x5; rw [r2] at this; omega
  have gs : sigN N (.dot r q) = x5 := by rw [sigN_app, sq', r0']
  have g0 : actN N (.dot r q) x5 = x6 := by
    have i := actN_app N r q x3; rwa [r0', q0', r1'] at i
  have g1 : actN N (.dot r q) x6 = x7 := by
    have i := actN_app N r q x4; rwa [r1', q1', r2'] at i
  exact (triple_iff (N := N) (by omega) (by omega) (by omega)).mpr ⟨.dot r q, gs, g0, g1⟩

/-- Higher-column lower bound at `x7` from rows `u, w, q, r` alone (without using row `s`). -/
theorem gain_x7_from_qr {x0 x1 x2 x3 x4 x5 x6 x7 : ℕ}
    (t012 : Triple x0 x1 x2) (u : Quad x0 x1 x2 x3) (v : Triple x2 x3 x4)
    (hq : Quad x3 x4 x5 x6) (hr : StrideTwo x3 x4 x5 x6 x7) (h67 : x6 < x7) :
    x0 + tower (C2 (2 ^ 256)) ≤ x7 := by
  have ⟨_, _, h23⟩ := quad_lt u
  have ⟨h34, h45, h56⟩ := quad_lt hq
  have t567 : Triple x5 x6 x7 := strideTwo_triple h34 h45 h56 h67 hq hr
  have ch5 : Chain x5 x6 1 x7 := .snoc (.nil h56) h67 t567
  have ch3 : Chain x3 x4 (2 ^ (C2 (2 ^ 1))) x7 := quad_lift_chain hq ch5
  have hcnt := stem_chain_count t012 u v h23 h34 ch3
  have h256 : 2 ^ (2 ^ (C2 (2 ^ 1))) = 256 := by decide
  rwa [h256] at hcnt

/-- Stronger unconditional higher-column lower bounds at addresses `6, 7, 8, 9` for every
admitted chart of `BOGainLimit.gainLimit`. -/
theorem gain_higher_columns {x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 : ℕ}
    (h : Admitted BOGainLimit.gainLimit [x0, x1, x2, x3, x4, x5, x6, x7, x8, x9]) :
    x0 + tower (C2 16) ≤ x6 ∧
    x0 + tower (C2 (2 ^ 256)) ≤ x7 ∧
    x0 + tower (C2 (2 ^ (2 ^ (2 ^ 2059)))) ≤ x8 ∧
    x0 + tower (C2 (2 ^ (2 ^ (2 ^ (C2 16))))) ≤ x9 := by
  have hs := h.sorted
  simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
    forall_eq, List.Pairwise.nil, and_true] at hs
  have o0 : x0 < x1 := hs.1.1
  have o1 : x1 < x2 := hs.2.1.1
  have o2 : x2 < x3 := hs.2.2.1.1
  have o3 : x3 < x4 := hs.2.2.2.1.1
  have o4 : x4 < x5 := hs.2.2.2.2.1.1
  have o5 : x5 < x6 := hs.2.2.2.2.2.1.1
  have o6 : x6 < x7 := hs.2.2.2.2.2.2.1.1
  have o7 : x7 < x8 := hs.2.2.2.2.2.2.2.1.1
  have o8 : x8 < x9 := hs.2.2.2.2.2.2.2.2
  let N := x9 + 1
  have b : x9 < N := Nat.lt_succ_self _
  obtain ⟨z, ⟨u, su, u0, u1, u2⟩, ⟨w, _, w0, w1, w2⟩, ⟨q, sq, q0, q1, q2⟩,
    ⟨s, ss, s0, s1, s2⟩, ⟨t, _, t0, t1, t2⟩⟩ := gain_words h b
  have U : Quad x0 x1 x2 x3 := ⟨N, u, by omega, su, u0, u1, u2⟩
  have V : Triple x2 x3 x4 := by
    have vs : sigN N (.dot w u) = x2 := by rw [sigN_app, su, w0]
    have v0 : actN N (.dot w u) x2 = x3 := by have i := actN_app N w u x0; rwa [w0, u0, w1] at i
    have v1 : actN N (.dot w u) x3 = x4 := by have i := actN_app N w u x1; rwa [w1, u1, w2] at i
    exact (triple_iff (N := N) (by omega) (by omega) (by omega)).mpr ⟨.dot w u, vs, v0, v1⟩
  have Q : Quad x3 x4 x5 x6 := ⟨N, q, by omega, sq, q0, q1, q2⟩
  have S : Quad x5 x6 x7 x8 := ⟨N, s, by omega, ss, s0, s1, s2⟩
  have G : Triple x6 x8 x9 := by
    have gs : sigN N (.dot t u) = x6 := by rw [sigN_app, su, t0]
    have g0 : actN N (.dot t u) x6 = x8 := by have i := actN_app N t u x0; rwa [t0, u0, t1] at i
    have g1 : actN N (.dot t u) x8 = x9 := by have i := actN_app N t u x1; rwa [t1, u1, t2] at i
    exact (triple_iff (N := N) (by omega) (by omega) b).mpr ⟨.dot t u, gs, g0, g1⟩
  -- x6: Chain x3 x4 2 x6
  have hx6 : x0 + tower (C2 16) ≤ x6 := by
    have hcnt := stem_chain_count z U V o2 o3 (quad_chain_two Q)
    have h16 : 2 ^ (2 ^ 2) = 16 := by decide
    rwa [h16] at hcnt
  -- x7: Chain x5 x6 1 x7 -> Chain x3 x4 8 x7
  have hx7 : x0 + tower (C2 (2 ^ 256)) ≤ x7 := by
    have ch5 : Chain x5 x6 1 x7 := .snoc (.nil o5) o6 (quad_triple_first S)
    have ch3 : Chain x3 x4 (2 ^ (C2 (2 ^ 1))) x7 := quad_lift_chain Q ch5
    have hcnt := stem_chain_count z U V o2 o3 ch3
    have h256 : 2 ^ (2 ^ (C2 (2 ^ 1))) = 256 := by decide
    rwa [h256] at hcnt
  -- x8: Chain x5 x6 2 x8 -> Chain x3 x4 (2 ^ 2059) x8
  have hx8 : x0 + tower (C2 (2 ^ (2 ^ (2 ^ 2059)))) ≤ x8 := by
    have ch3 : Chain x3 x4 (2 ^ (C2 (2 ^ 2))) x8 := quad_lift_chain Q (quad_chain_two S)
    have hcnt := stem_chain_count z U V o2 o3 ch3
    have h2059 : C2 (2 ^ 2) = 2059 := by decide
    rwa [h2059] at hcnt
  -- x9: Chain x6 x7 2 x9 -> Chain x5 x6 4 x9 -> Chain x3 x4 (2 ^ (C2 16)) x9
  have hx9 : x0 + tower (C2 (2 ^ (2 ^ (2 ^ (C2 16))))) ≤ x9 := by
    have ch6 : Chain x6 x7 2 x9 := .snoc (.snoc (.nil o6) o7 (quad_triple_second S)) o8 G
    have ch5 : Chain x5 x6 (2 ^ 2) x9 := double_chain (quad_triple_first S) o5 o6 ch6
    have ch3 : Chain x3 x4 (2 ^ (C2 (2 ^ (2 ^ 2)))) x9 := quad_lift_chain Q ch5
    have hcnt := stem_chain_count z U V o2 o3 ch3
    have h16 : 2 ^ (2 ^ 2) = 16 := by decide
    rwa [h16] at hcnt
  exact ⟨hx6, hx7, hx8, hx9⟩

/-- The sharpened higher-column lower-bound chart for `BOGainLimit.gainLimit`. -/
def sharpFloorChart : List ℕ :=
  [0, 1, 2, 4, 256,
   tower (C2 4),
   tower (C2 16),
   tower (C2 (2 ^ 256)),
   tower (C2 (2 ^ (2 ^ (2 ^ 2059)))),
   tower (C2 (2 ^ (2 ^ (2 ^ (C2 16)))))]

/-- Every admitted chart of `BOGainLimit.gainLimit` lies pointwise at or above `sharpFloorChart`. -/
theorem gain_sharpFloor {ys : List ℕ} (a : Admitted BOGainLimit.gainLimit ys) :
    List.Forall₂ (· ≤ ·) sharpFloorChart ys := by
  have len : ys.length = 10 := a.length
  rcases ys with _ | ⟨y0, _ | ⟨y1, _ | ⟨y2, _ | ⟨y3, _ | ⟨y4, _ | ⟨y5, _ | ⟨y6, _ | ⟨y7, _ | ⟨y8, _ | ⟨y9, _ | ⟨y10, ys⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩ <;>
    simp at len
  obtain ⟨l, k0, k1, k2, k3, _⟩ := gain_columns a
  obtain ⟨h6, h7, h8, h9⟩ := gain_higher_columns a
  have t0 : tower (C2 0) = 2 := by decide
  have t1 : tower (C2 (2 ^ 0)) = 4 := by decide
  have t2 : tower (C2 (2 ^ 1)) = 256 := by decide
  have t3 : (2 ^ 2 : ℕ) = 4 := by decide
  rw [t0] at k0
  rw [t1] at k1
  rw [t2] at k2
  rw [t3] at k3
  unfold sharpFloorChart
  exact .cons (Nat.zero_le _)
    (.cons (by omega)
    (.cons ((Nat.le_add_left _ _).trans k0)
    (.cons ((Nat.le_add_left _ _).trans k1)
    (.cons ((Nat.le_add_left _ _).trans k2)
    (.cons ((Nat.le_add_left _ _).trans k3)
    (.cons ((Nat.le_add_left _ _).trans h6)
    (.cons ((Nat.le_add_left _ _).trans h7)
    (.cons ((Nat.le_add_left _ _).trans h8)
    (.cons ((Nat.le_add_left _ _).trans h9) .nil)))))))))

/-- If `sharpFloorChart` is admitted, it is the least chart of `BOGainLimit.gainLimit`.
(Whether `sharpFloorChart` itself is admitted remains open.) -/
theorem sharpFloor_least_of_admitted (h : Admitted BOGainLimit.gainLimit sharpFloorChart) :
    Least BOGainLimit.gainLimit sharpFloorChart :=
  ⟨h, fun _ a => gain_sharpFloor a⟩

/-- `sharpFloorChart` agrees with `floorChart` on indices `0..5` and is strictly larger
at every index `6, 7, 8, 9`. -/
theorem floorChart_lt_sharpFloorChart :
    floorChart.take 6 = sharpFloorChart.take 6 ∧
    floorChart[6]'(by rw [floorChart_eq]; decide) < sharpFloorChart[6]'(by decide) ∧
    floorChart[7]'(by rw [floorChart_eq]; decide) < sharpFloorChart[7]'(by decide) ∧
    floorChart[8]'(by rw [floorChart_eq]; decide) < sharpFloorChart[8]'(by decide) ∧
    floorChart[9]'(by rw [floorChart_eq]; decide) < sharpFloorChart[9]'(by decide) := by
  have htake : floorChart.take 6 = sharpFloorChart.take 6 := by
    rw [floorChart_eq]; rfl
  have hlt6 : tower (C2 8) < tower (C2 16) :=
    tower_strictMono (C2_strictMono (by decide))
  have hlt7 : tower (C2 16) < tower (C2 (2 ^ 256)) := by
    refine tower_strictMono (C2_strictMono ?_)
    have : 16 < 2 ^ 5 := by decide
    exact this.trans_le (Nat.pow_le_pow_right (by decide) (by decide : 5 ≤ 256))
  have hlt8 : tower (C2 32) < tower (C2 (2 ^ (2 ^ (2 ^ 2059)))) := by
    refine tower_strictMono (C2_strictMono ?_)
    have h1 : 32 < 2 ^ 6 := by decide
    have h2 : 6 ≤ 2 ^ 2059 := by
      have : 6 ≤ 2 ^ 3 := by decide
      exact this.trans (Nat.pow_le_pow_right (by decide) (by decide : 3 ≤ 2059))
    have h3 : 6 ≤ 2 ^ (2 ^ 2059) := h2.trans (Nat.le_of_lt Nat.lt_two_pow_self)
    exact h1.trans_le (Nat.pow_le_pow_right (by decide) h3)
  have hlt9 : tower (C2 128) < tower (C2 (2 ^ (2 ^ (2 ^ (C2 16))))) := by
    refine tower_strictMono (C2_strictMono ?_)
    have h1 : 128 < 2 ^ 8 := by decide
    have hc : 16 ≤ C2 16 := by
      have : ∀ n, n ≤ C2 n := fun n => by
        induction n with
        | zero => omega
        | succ n ih =>
          show n + 1 ≤ C2 n + 2 ^ (C2 n)
          have := Nat.two_pow_pos (C2 n)
          omega
      exact this 16
    have h2 : 8 ≤ C2 16 := by omega
    have h3 : 8 ≤ 2 ^ (C2 16) := h2.trans (Nat.le_of_lt Nat.lt_two_pow_self)
    have h4 : 8 ≤ 2 ^ (2 ^ (C2 16)) := h3.trans (Nat.le_of_lt Nat.lt_two_pow_self)
    exact h1.trans_le (Nat.pow_le_pow_right (by decide) h4)
  refine ⟨htake, ?_, ?_, ?_, ?_⟩
  · simpa [floorChart_eq, sharpFloorChart] using hlt6
  · simpa [floorChart_eq, sharpFloorChart] using hlt7
  · simpa [floorChart_eq, sharpFloorChart] using hlt8
  · simpa [floorChart_eq, sharpFloorChart] using hlt9

/-! ## Section 4: Refutation of `linkedFloor U` for linked Mixed tapes containing `([3, 4, 5, 6], 1)` -/

/-- If a valid linked tape `stem ++ U` contains the step-1 row `([3, 4, 5, 6], 1)`, then every
admitted chart `ys` satisfies `ys[0] + tower (C2 16) ≤ ys[6]`. -/
theorem linked_quad_row_lower {U : Pat} {ys : List ℕ}
    (v : Valid (stem ++ U)) (h : Admitted (stem ++ U) ys)
    (hq : ([3, 4, 5, 6], 1) ∈ U) :
    ys[0]'(by
      have := h.length
      have hpos : 0 < U.length := List.length_pos_of_mem hq
      rw [List.length_append] at this; change ys.length = 3 + U.length + 2 at this; omega) +
      tower (C2 16) ≤
    ys[6]'(by
      have hmem : ([3, 4, 5, 6], 1) ∈ stem ++ U := List.mem_append_right _ hq
      obtain ⟨idx, hidx, heq⟩ := List.mem_iff_getElem.mp hmem
      have vr := v.rows idx hidx
      rw [heq] at vr
      have hnxt : 6 = idx + 2 := by simpa [fromEnd] using vr.next
      have := h.length
      omega) := by
  have hmem : ([3, 4, 5, 6], 1) ∈ stem ++ U := List.mem_append_right _ hq
  obtain ⟨idx, hidx, heq⟩ := List.mem_iff_getElem.mp hmem
  have vr := v.rows idx hidx
  rw [heq] at vr
  have hnxt : 6 = idx + 2 := by simpa [fromEnd] using vr.next
  have hlen : 7 ≤ ys.length := by have := h.length; omega
  have hstem : Admitted stem (ys.take 5) := by
    have := h
    have htake : (stem ++ U).take 3 = stem := by simp [stem]
    refine ⟨?_, by simp [List.length_take, hlen]; omega, ?_, ?_⟩
    · have hst := v.rows
      exact RoadStem256.stem_least.1.valid
    · have hst := h.sorted
      exact List.pairwise_take hst
    · intro r hr
      have hrm : r ∈ stem ++ U := List.mem_append_left _ hr
      have hrow := h.rows r hrm
      have hlt5 : ∀ x ∈ r.1, x < 5 := by
        simp only [stem, List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl <;> intro x hx <;> simp at hx <;> omega
      have hmap : r.1.map (RealizeTapeRecognition.read (ys.take 5)) =
          r.1.map (RealizeTapeRecognition.read ys) := by
        apply List.map_congr_left
        intro x hx
        have hx5 : x < 5 := hlt5 x hx
        simp only [RealizeTapeRecognition.read]
        rw [List.getD_eq_getElem _ _ (by simp [List.length_take]; omega),
            List.getD_eq_getElem _ _ (by omega), List.getElem_take]
      rwa [hmap]
  have htake_eq : ys.take 5 = [ys[0], ys[1], ys[2], ys[3], ys[4]] := by
    apply List.ext_getElem (by simp [List.length_take]; omega)
    intro i hi1 hi2
    rw [List.getElem_take]
    simp only [List.length_cons, List.length_nil] at hi2
    rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 by omega) with rfl | rfl | rfl | rfl | rfl <;> rfl
  rw [htake_eq] at hstem
  let N := ys[6] + 1
  have h6N : ys[6] < N := Nat.lt_succ_self _
  have hsort := h.sorted
  have hlt : ∀ i j (hi : i < ys.length) (hj : j < ys.length), i < j → ys[i] < ys[j] :=
    fun i j hi hj hij => List.pairwise_iff_getElem.mp hsort i j hi hj hij
  have h4N : ys[4] < N := (hlt 4 6 (by omega) (by omega) (by decide)).trans h6N
  obtain ⟨_, _, h23, h34, ⟨u, su, u0, u1, u2⟩, ⟨w, _, w0, w1, w2⟩⟩ := stem_words hstem h4N
  have t012 : Triple ys[0] ys[1] ys[2] := hstem.rows ([0, 1, 2], 1) (by decide)
  have Uq : Quad ys[0] ys[1] ys[2] ys[3] := ⟨N, u, by omega, su, u0, u1, u2⟩
  have V : Triple ys[2] ys[3] ys[4] := by
    have vs : sigN N (.dot w u) = ys[2] := by rw [sigN_app, su, w0]
    have v0 : actN N (.dot w u) ys[2] = ys[3] := by have i := actN_app N w u ys[0]; rwa [w0, u0, w1] at i
    have v1 : actN N (.dot w u) ys[3] = ys[4] := by have i := actN_app N w u ys[1]; rwa [w1, u1, w2] at i
    exact (triple_iff (N := N) (by omega) (by omega) h4N).mpr ⟨.dot w u, vs, v0, v1⟩
  have hqrow := h.rows ([3, 4, 5, 6], 1) hmem
  have hqmap : ([3, 4, 5, 6] : List ℕ).map (RealizeTapeRecognition.read ys) =
      [ys[3], ys[4], ys[5], ys[6]] := by
    simp only [List.map_cons, List.map_nil, RealizeTapeRecognition.read]
    rw [List.getD_eq_getElem _ _ (by omega), List.getD_eq_getElem _ _ (by omega),
        List.getD_eq_getElem _ _ (by omega), List.getD_eq_getElem _ _ (by omega)]
  rw [hqmap] at hqrow
  have hqlt : ∀ x ∈ [ys[3], ys[4], ys[5], ys[6]], x < N := by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact (hlt 3 6 (by omega) (by omega) (by decide)).trans h6N
    · exact h4N
    · exact (hlt 5 6 (by omega) (by omega) (by decide)).trans h6N
    · exact h6N
  obtain ⟨q, ⟨_, sq⟩, rq⟩ := (witness_at hqlt 1).mp hqrow
  have Q : Quad ys[3] ys[4] ys[5] ys[6] :=
    ⟨N, q, h6N, sq, rq 0 (by simp), rq 1 (by simp), rq 2 (by simp)⟩
  have hcnt := stem_chain_count t012 Uq V h23 h34 (quad_chain_two Q)
  have h16 : 2 ^ (2 ^ 2) = 16 := by decide
  rwa [h16] at hcnt

/-- For any valid linked tape `stem ++ U` whose second row of `U` is `([3, 4, 5, 6], 1)`
(including `BOGainLimit.gainLimit` and every linked Mixed tape starting with `p, q`),
the column-4 floor `linkedFloor U` is unconditionally NOT admitted (and hence NOT least). -/
theorem not_linkedFloor_admitted_of_q {U : Pat} (v : Valid (stem ++ U)) (f : Linked U)
    (hU : 2 ≤ U.length) (hq : U[1]'(by omega) = ([3, 4, 5, 6], 1)) :
    ¬ Admitted (stem ++ U) (linkedFloor U) := by
  intro hadm
  have h0 : U[0]'(by omega) = ([0, 1, 2, 3, 4, 5], 3) := linked_head_eq v f (by omega)
  rcases U with _ | ⟨r0, _ | ⟨r1, rest⟩⟩
  · simp at hU
  · simp at hU
  · simp only [List.getElem_cons_zero, List.getElem_cons_succ] at h0 hq
    subst h0; subst hq
    have hlow := linked_quad_row_lower v hadm (by simp)
    -- Compute `(stepList (r0 :: r1 :: rest))[6] = 3`
    have hstep_pref : stepList [([0, 1, 2, 3, 4, 5], 3), ([3, 4, 5, 6], 1)] =
        [0, 0, 0, 0, 1, 2, 3] := by decide
    have hstep_prefix : ∀ (A B : Pat) (i : ℕ) (hi : i < (stepList A).length),
        (stepList (A ++ B))[i]'(by rw [stepList_length, List.length_append]; rw [stepList_length] at hi; omega) =
        (stepList A)[i]'hi := by
      intro A B
      induction B using List.reverseRecOn with
      | nil => intro i hi; simp
      | append_singleton B r ih =>
        intro i hi
        rw [← List.append_assoc, stepList_snoc]
        have hi' : i < (stepList (A ++ B)).length := by
          rw [stepList_length, List.length_append]; rw [stepList_length] at hi; omega
        rw [List.getElem_append_left hi']
        exact ih i hi
    have hcat : ([0, 1, 2, 3, 4, 5], 3) :: ([3, 4, 5, 6], 1) :: rest =
        [([0, 1, 2, 3, 4, 5], 3), ([3, 4, 5, 6], 1)] ++ rest := rfl
    have hst6 : (stepList (([0, 1, 2, 3, 4, 5], 3) :: ([3, 4, 5, 6], 1) :: rest))[6]'(by
        rw [stepList_length]; simp; omega) = 3 := by
      rw [hcat]
      have := hstep_prefix [([0, 1, 2, 3, 4, 5], 3), ([3, 4, 5, 6], 1)] rest 6 (by rw [hstep_pref]; decide)
      rw [this]
      simp [hstep_pref]
    have hlf6 : (linkedFloor (([0, 1, 2, 3, 4, 5], 3) :: ([3, 4, 5, 6], 1) :: rest))[6]'(by
        rw [linkedFloor_length, List.length_append]; simp [stem]; omega) = tower (C2 8) := by
      simp only [linkedFloor]
      rw [List.getElem_append_right (by decide : 3 ≤ 6)]
      simp only [List.getElem_map, List.getElem_drop]
      have hidx : 3 + (6 - 3) = 6 := by decide
      simp only [hidx, hst6]
      rfl
    have hlf0 : (linkedFloor (([0, 1, 2, 3, 4, 5], 3) :: ([3, 4, 5, 6], 1) :: rest))[0]'(by
        rw [linkedFloor_length, List.length_append]; simp [stem]; omega) = 0 := rfl
    rw [hlf0, hlf6, Nat.zero_add] at hlow
    have hlt : tower (C2 8) < tower (C2 16) := tower_strictMono (C2_strictMono (by decide))
    omega

theorem not_linkedFloor_least_of_q {U : Pat} (v : Valid (stem ++ U)) (f : Linked U)
    (hU : 2 ≤ U.length) (hq : U[1]'(by omega) = ([3, 4, 5, 6], 1)) :
    ¬ Least (stem ++ U) (linkedFloor U) :=
  fun h => not_linkedFloor_admitted_of_q v f hU hq h.1

end LogicUnity.CrossRepo.GeminiMixedMinimaFloorRefutation

#print axioms LogicUnity.CrossRepo.GeminiMixedMinimaFloorRefutation.quad_lt
#print axioms LogicUnity.CrossRepo.GeminiMixedMinimaFloorRefutation.quad_triple_first
#print axioms LogicUnity.CrossRepo.GeminiMixedMinimaFloorRefutation.quad_triple_second
#print axioms LogicUnity.CrossRepo.GeminiMixedMinimaFloorRefutation.quad_lift_chain
#print axioms LogicUnity.CrossRepo.GeminiMixedMinimaFloorRefutation.quad_chain_two
#print axioms LogicUnity.CrossRepo.GeminiMixedMinimaFloorRefutation.stem_chain_count
#print axioms LogicUnity.CrossRepo.GeminiMixedMinimaFloorRefutation.quad_four_lower
#print axioms LogicUnity.CrossRepo.GeminiMixedMinimaFloorRefutation.quad_four_256_lower
#print axioms LogicUnity.CrossRepo.GeminiMixedMinimaFloorRefutation.not_quad_four_256_C2_8
#print axioms LogicUnity.CrossRepo.GeminiMixedMinimaFloorRefutation.not_U12_floor
#print axioms LogicUnity.CrossRepo.GeminiMixedMinimaFloorRefutation.not_floorChart_admitted
#print axioms LogicUnity.CrossRepo.GeminiMixedMinimaFloorRefutation.not_floorChart_least
#print axioms LogicUnity.CrossRepo.GeminiMixedMinimaFloorRefutation.strideTwo_triple
#print axioms LogicUnity.CrossRepo.GeminiMixedMinimaFloorRefutation.gain_x7_from_qr
#print axioms LogicUnity.CrossRepo.GeminiMixedMinimaFloorRefutation.gain_higher_columns
#print axioms LogicUnity.CrossRepo.GeminiMixedMinimaFloorRefutation.gain_sharpFloor
#print axioms LogicUnity.CrossRepo.GeminiMixedMinimaFloorRefutation.sharpFloor_least_of_admitted
#print axioms LogicUnity.CrossRepo.GeminiMixedMinimaFloorRefutation.floorChart_lt_sharpFloorChart
#print axioms LogicUnity.CrossRepo.GeminiMixedMinimaFloorRefutation.linked_quad_row_lower
#print axioms LogicUnity.CrossRepo.GeminiMixedMinimaFloorRefutation.not_linkedFloor_admitted_of_q
#print axioms LogicUnity.CrossRepo.GeminiMixedMinimaFloorRefutation.not_linkedFloor_least_of_q
