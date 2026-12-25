import LogicUnity.CrossRepo.RoadMixedSeedCriterion
import LogicUnity.CrossRepo.GeminiMixedMinimaResidual2

/-!
# MIXED-MINIMA (Row 11): Algebraic Couplings of `Stride`/`Quad`/`Triple`,
# Unconditional Orbit-Chart Generation, Fixed-Stem Word-Monotonicity Criterion,
# and Places 8–10 Transport Obstructions

This module advances `BLOCKED-OPUS56.md` Row 11 (`MIXED-MINIMA` Residual 2, beyond
`RoadMixedSeedCriterion`, `GeminiMixedMinimaResidual2`, and `GeminiSeedTransport`).

**Honest scope statement:** This module does **not** decide `∃ ys, Least BOGainLimit.gainLimit ys`
and does **not** compute any open critical value (`v, w, x, y, z`). It establishes:

1. **Unconditional algebraic couplings of `Stride` and `Quad` (no `Leveled`):**
   - `stride_lt`: `Stride t s x` with `256 < t` automatically forces `t < s ∧ s < x`.
   - `stride_triple_four`: `Stride t s x` with `256 < t` forces `Triple 4 t x`.
   - `stride_quad_four`: any witness `r` of `Stride t s x` at level `N` with `actN N r x < N`
     directly witnesses `Quad 4 t x (actN N r x)`.
   - `stride_quad_nine`: given `Quad 4 256 t s` and a witness `r` of `Stride t s x` at level `N`
     with `actN N r s < N`, `.dot r g` witnesses `Quad t s x (actN N r s)` (strengthening
     `RoadMixedSeedCriterion.stride_triple` from `Triple t s x` to `Quad t s x (actN N r s)`).
   - `quad_double_orbit`: any witness `g` of `Quad 4 256 t s` at level `N` with `actN N g s < N`
     induces `Quad 256 t s (actN N g s)` via `.dot g g`.
   - `stride_transport`: covariant transport of `Stride t s x` under any word `f` fixing `4` and `256`.
2. **Unconditional 10-element orbit-chart generation from a single `Quad 4 256 t s` witness
   (no `Leveled`):**
   - `orbit_chart_of_quad`: from ANY witness `g` of `Quad 4 256 t s` at level `N` with
     `g^[4] s < N` (where `g(k) = actN N g k`), the exact composites `W = g ∘ g`, `H = .dot W g`,
     `H' = .dot H H`, and `Z = H' ∘ H'` unconditionally witness `Stride t s (g s)`,
     `Quad t s (g s) (g² s)`, and `Triple s (g² s) (g⁴ s)`, giving
     `Admitted seed [0, 1, 2, 4, 256, t, s, g s, g² s, g⁴ s]` without `Leveled`.
   - Exact witness upper bounds for `Greedy v w x y z`: `x ≤ actN N g w`
     (`greedy_eight_le_actN_quad`) and `y ≤ actN N r w` (`greedy_nine_le_actN_stride`).
   - Unconditional orbit-refutation criteria (`orbit_chart_least_bounds`,
     `no_least_of_quad_orbit_eight`, `no_least_of_quad_orbit_nine`, `no_least_of_quad_orbit_ten`):
     any witness `g` of `Quad 4 256 t s` (at `N > g⁴ s`) beating `x`, `y`, or `z` at `g s`, `g² s`,
     or `g⁴ s` refutes `∃ ys, Least seed ys` without `Leveled`.
3. **Fixed-stem word-monotonicity criterion & prefix-only `no_least` refutations (under `Leveled`):**
   - `no_least_of_smaller_eight`, `no_least_of_smaller_nine`, `no_least_of_smaller_ten`:
     prefix-only sufficient refutations of `∃ ys, Least seed ys` at places 8, 9, and 10.
   - `fixed_stem_least_iff` and `least_implies_word_monotone`: pointwise minimality of the greedy
     chart over all admitted charts starting with `[0, 1, 2, 4, 256]` is equivalent to four pure
     word-monotonicity laws `(M7)`–`(M10)`.
4. **Growth bounds, fixed-seed transport obstructions at places 8–10, and general-stem structure:**
   - `greedy_chain_lt`: `4 < 256 < v < w < x < y < z`, `2^(2^2059) ≤ v`, `tower (C2 8) ≤ w`,
     `tower (C2 16) ≤ x`, `tower (C2 32) ≤ y`, `tower (C2 128) ≤ z`.
   - `fix_seed_cannot_beat_eight`, `fix_seed_cannot_beat_nine`, `fix_seed_cannot_beat_ten`:
     inflationary barrier extending `GeminiSeedTransport` to places 8–10.
   - `general_admitted_implies`: word-level conditions forced on every admitted 10-element chart
     of `seed`, regardless of stem.
-/

namespace LogicUnity.CrossRepo.GeminiMixedSeedPlaces

open LogicUnity.TrackA LogicUnity.TrackA.Raw LaverFBridge RawBLPWellFormed
open AppFiniteCriticalAction AppFiniteSourceSupply RealizeRowSolver RealizeFiniteOrbits
open RealizeTapeRecognition RealizeTapeMinimum RealizeAdmittedChart OmegaLinedSeeds
open RealizeTapePointwise RoadMixedMinima RoadMixedLeastSix RoadMixedLeastSeven
open RoadMixedSeedCriterion GeminiMixedMinimaResidual2
open AppDyadicCritical (Leveled)

local notation "seed" => BOGainLimit.gainLimit

/-! ## Helpers: Action Inflation and Critical Index of Exact Composites -/

private theorem actN_gt_of_ge_sigN {N : ℕ} (f : LTerm) :
    ∀ k < N, sigN N f ≤ k → k < actN N f k := by
  intro k
  induction k with
  | zero =>
    intro hN hs
    have h0 : sigN N f = 0 := Nat.eq_zero_of_le_zero hs
    simpa [h0] using actN_moves (N := N) (a := f) (h0 ▸ hN)
  | succ k ih =>
    intro hN hs
    by_cases heq : sigN N f = k + 1
    · simpa [heq] using actN_moves (N := N) (a := f) (heq ▸ hN)
    · have hk : sigN N f ≤ k := by omega
      have hprev := ih (by omega) hk
      by_cases hcap : actN N f k < N
      · have hst := actN_strict_active (N := N) (a := f) (show k < k + 1 by omega) hcap
        omega
      · have hle : N ≤ actN N f k := by omega
        have hmono := actN_mono N f (show k ≤ k + 1 by omega)
        omega

private theorem le_actN {N : ℕ} (f : LTerm) {k : ℕ} (hN : k < N) : k ≤ actN N f k := by
  by_cases hs : k < sigN N f
  · rw [actN_fix hs]
  · exact (actN_gt_of_ge_sigN f k hN (by omega)).le

private theorem sigN_exact_square {N c : ℕ} {g W : LTerm} (hc : c < N)
    (sg : sigN N g = c) (hgc : actN N g c < N)
    (hW : ∀ i ≤ N, actN N W i = actN N g (actN N g i)) :
    sigN N W = c := by
  have hmove_c : c < actN N W c := by
    rw [hW c hc.le]
    have h1 : c < actN N g c := by simpa [sg] using actN_moves (N := N) (a := g) (sg ▸ hc)
    exact h1.trans (actN_gt_of_ge_sigN g (actN N g c) hgc (sg ▸ h1.le))
  have hle : sigN N W ≤ c := by
    by_contra hgt
    have hfix := actN_fix (N := N) (a := W) (show c < sigN N W by omega)
    omega
  by_contra hne
  have hlt : sigN N W < c := by omega
  have hfix_g : actN N g (sigN N W) = sigN N W := actN_fix (by omega)
  have hfix_W : actN N W (sigN N W) = sigN N W := by
    rw [hW _ (hlt.trans hc).le, hfix_g, hfix_g]
  have hmv := actN_moves (N := N) (a := W) (hlt.trans hc)
  omega

private theorem project_extend_admitted (H : Leveled) :
    ∀ {xs : List ℕ}, Project seed xs → xs.length ≤ 10 →
      ∃ zs : List ℕ, Admitted seed zs ∧ xs <+: zs := by
  intro xs p hlen
  have hrec : ∀ k : ℕ, ∀ ys : List ℕ, Project seed ys → ys.length + k = 10 →
      ∃ zs : List ℕ, Admitted seed zs ∧ ys <+: zs := by
    intro k
    induction k with
    | zero =>
      intro ys py h0
      have hlen10 : ys.length = 10 := by omega
      exact ⟨ys, (finished (by rw [gain_rows]; exact hlen10)).mp py, List.prefix_refl ys⟩
    | succ k ih =>
      intro ys py hk
      obtain ⟨N, hN⟩ := py.next H (by rw [gain_rows]; simp; omega)
      have py' : Project seed (ys ++ [N]) := hN N le_rfl
      obtain ⟨zs, hadm, hpref⟩ := ih (ys ++ [N]) py' (by simp; omega)
      exact ⟨zs, hadm, (List.prefix_append ys [N]).trans hpref⟩
  exact hrec (10 - xs.length) xs p (by omega)

/-! ## Section 1: Unconditional Algebraic Couplings of `Stride` and `Quad` -/

section AlgebraicCouplings

variable {t s x y : ℕ}

/-- `Stride t s x` with `256 < t` automatically forces `t < s` and `s < x`. -/
theorem stride_lt (h : Stride t s x) (ht : 256 < t) : t < s ∧ s < x := by
  let N := t + s + x + 1
  obtain ⟨r, sr, r0, r1, r2⟩ :=
    (stride_at (N := N) (by omega) (by omega) (by omega) (by omega)).mp h
  have hts : t < s := by
    have hst := actN_strict_active (N := N) (a := r) (show 4 < 256 by decide)
      (by rw [r0]; omega)
    rwa [r0, r1] at hst
  have hsx : s < x := by
    have hst := actN_strict_active (N := N) (a := r) ht (by rw [r1]; omega)
    rwa [r1, r2] at hst
  exact ⟨hts, hsx⟩

/-- Every `Stride t s x` with `256 < t` directly witnesses `Triple 4 t x`. -/
theorem stride_triple_four (h : Stride t s x) (ht : 256 < t) : Triple 4 t x := by
  obtain ⟨hts, hsx⟩ := stride_lt h ht
  let N := x + 1
  obtain ⟨r, sr, r0, _, r2⟩ :=
    (stride_at (N := N) (by omega) (by omega) (by omega) (by omega)).mp h
  exact (triple_iff (N := N) (by omega) (by omega) (by omega)).mpr ⟨r, sr, r0, r2⟩

/-- Any witness `r` of `Stride t s x` at level `N` with `actN N r x < N` directly witnesses
`Quad 4 t x (actN N r x)`. -/
theorem stride_quad_four {N : ℕ} {r : LTerm}
    (sr : sigN N r = 4) (r0 : actN N r 4 = t) (r2 : actN N r t = x)
    (hrx : actN N r x < N) :
    Quad 4 t x (actN N r x) :=
  ⟨N, r, hrx, sr, r0, r2, rfl⟩

/-- **Algebraic coupling of places 7 and 8 into place 9 (unconditional):**
given `Quad 4 256 t s` and a witness `r` of `Stride t s x` at level `N` with `actN N r s < N`,
`.dot r g` witnesses `Quad t s x (actN N r s)`. -/
theorem stride_quad_nine {N : ℕ} {r : LTerm}
    (hq : Quad 4 256 t s)
    (_sr : sigN N r = 4) (r0 : actN N r 4 = t) (r1 : actN N r 256 = s) (r2 : actN N r t = x)
    (hrs : actN N r s < N) :
    Quad t s x (actN N r s) := by
  obtain ⟨h256t, hts⟩ := quad_lt hq
  have hsN : s < N := (le_actN r (by
    by_contra hge
    have hmono := actN_mono N r (show N ≤ s by omega)
    rw [actN_cap] at hmono
    omega)).trans_lt hrs
  obtain ⟨g, sg, g0, g1, g2⟩ := hq.level hsN
  refine ⟨N, .dot r g, hrs, ?_, ?_, ?_, ?_⟩
  · rw [sigN_app, sg, r0]
  · have i := actN_app N r g 4; rwa [r0, g0, r1] at i
  · have i := actN_app N r g 256; rwa [r1, g1, r2] at i
  · have i := actN_app N r g t; rwa [r2, g2] at i

/-- Any witness `g` of `Quad 4 256 t s` at level `N` with `actN N g s < N` induces
`Quad 256 t s (actN N g s)` via `.dot g g`. -/
theorem quad_double_orbit {N : ℕ} {g : LTerm}
    (sg : sigN N g = 4) (g0 : actN N g 4 = 256) (g1 : actN N g 256 = t) (g2 : actN N g t = s)
    (hgs : actN N g s < N) :
    Quad 256 t s (actN N g s) := by
  refine ⟨N, .dot g g, hgs, ?_, ?_, ?_, ?_⟩
  · rw [sigN_app, sg, g0]
  · have i := actN_app N g g 4; rwa [g0, g1] at i
  · have i := actN_app N g g 256; rwa [g1, g2] at i
  · have i := actN_app N g g t; rwa [g2] at i

/-- Covariant transport of `Stride t s x` under any word `f` fixing `4` and `256`. -/
theorem stride_transport {N : ℕ} {f : LTerm}
    (h : Stride t s x) (ht : 256 < t)
    (hf4 : actN N f 4 = 4) (hf256 : actN N f 256 = 256)
    (hxN : x < N) (hfxN : actN N f x < N) :
    Stride (actN N f t) (actN N f s) (actN N f x) := by
  obtain ⟨hts, hsx⟩ := stride_lt h ht
  obtain ⟨r, sr, r0, r1, r2⟩ :=
    (stride_at (N := N) (by omega) (by omega) (by omega) hxN).mp h
  have hftN : actN N f t < N :=
    (actN_mono N f (hts.le.trans hsx.le)).trans_lt hfxN
  have hfsN : actN N f s < N := (actN_mono N f hsx.le).trans_lt hfxN
  refine (stride_at (N := N) (by omega) hftN hfsN hfxN).mpr ⟨.dot f r, ?_, ?_, ?_, ?_⟩
  · rw [sigN_app, sr, hf4]
  · have i := actN_app N f r 4; rwa [hf4, r0] at i
  · have i := actN_app N f r 256; rwa [hf256, r1] at i
  · have i := actN_app N f r t; rwa [r2] at i

end AlgebraicCouplings

/-! ## Section 2: Unconditional 10-Element Orbit Chart from a Single `Quad 4 256 t s` Witness -/

section OrbitChart

variable {N t s v w x y z : ℕ} {g : LTerm}

/-- **Unconditional orbit-chart generation (no `Leveled`):**
any single witness `g` of `Quad 4 256 t s` at level `N` with `g⁴(s) < N` automatically generates
an entire 10-element admitted chart `[0, 1, 2, 4, 256, t, s, g s, g² s, g⁴ s]` of `seed`. -/
theorem orbit_chart_of_quad
    (sg : sigN N g = 4) (g0 : actN N g 4 = 256) (g1 : actN N g 256 = t) (g2 : actN N g t = s)
    (h4 : actN N g (actN N g (actN N g (actN N g s))) < N) :
    let x' := actN N g s
    let y' := actN N g x'
    let z' := actN N g (actN N g y')
    Quad 4 256 t s ∧ (s < x' ∧ Stride t s x') ∧ Quad t s x' y' ∧ (y' < z' ∧ Triple s y' z') ∧
      Admitted seed [0, 1, 2, 4, 256, t, s, x', y', z'] := by
  dsimp only
  set x' := actN N g s
  set y' := actN N g x'
  set u' := actN N g y'
  set z' := actN N g u'
  have huN : u' < N := (le_actN g (by
    by_contra hge
    have hmono := actN_mono N g (show N ≤ u' by omega)
    rw [actN_cap] at hmono
    omega)).trans_lt h4
  have hyN : y' < N := (le_actN g (by
    by_contra hge
    have hmono := actN_mono N g (show N ≤ y' by omega)
    rw [actN_cap] at hmono
    omega)).trans_lt huN
  have hxN : x' < N := (le_actN g (by
    by_contra hge
    have hmono := actN_mono N g (show N ≤ x' by omega)
    rw [actN_cap] at hmono
    omega)).trans_lt hyN
  have hsN : s < N := (le_actN g (by
    by_contra hge
    have hmono := actN_mono N g (show N ≤ s by omega)
    rw [actN_cap] at hmono
    omega)).trans_lt hxN
  have hq : Quad 4 256 t s := ⟨N, g, hsN, sg, g0, g1, g2⟩
  obtain ⟨h256t, hts⟩ := quad_lt hq
  have hsx' : s < x' := by
    have hst := actN_strict_active (N := N) (a := g) hts (by rw [g2]; exact hsN)
    rwa [g2] at hst
  have hx'y' : x' < y' := actN_strict_active (N := N) (a := g) hsx' hxN
  have hy'u' : y' < u' := actN_strict_active (N := N) (a := g) hx'y' hyN
  have hu'z' : u' < z' := actN_strict_active (N := N) (a := g) hy'u' huN
  have hy'z' : y' < z' := hy'u'.trans hu'z'
  -- Step 1: `W = g ∘ g` witnesses `Stride t s x'`.
  obtain ⟨W, hW⟩ := exact_composite N g g
  have sW : sigN N W = 4 := sigN_exact_square (by omega) sg (by rw [g0]; omega) hW
  have W4 : actN N W 4 = t := by rw [hW 4 (by omega), g0, g1]
  have W256 : actN N W 256 = s := by rw [hW 256 (by omega), g1, g2]
  have Wt : actN N W t = x' := by rw [hW t (by omega), g2]
  have Ws : actN N W s = y' := by rw [hW s hsN.le]
  have Wx' : actN N W x' = u' := by rw [hW x' hxN.le]
  have Wy' : actN N W y' = z' := by rw [hW y' hyN.le]
  have hstride : Stride t s x' :=
    (stride_at (N := N) (by omega) (by omega) hsN hxN).mpr ⟨W, sW, W4, W256, Wt⟩
  -- Step 2: `H = .dot W g` witnesses `Quad t s x' y'`.
  let H := LTerm.dot W g
  have sH : sigN N H = t := by rw [sigN_app, sg, W4]
  have Ht : actN N H t = s := by have i := actN_app N W g 4; rwa [W4, g0, W256] at i
  have Hs : actN N H s = x' := by have i := actN_app N W g 256; rwa [W256, g1, Wt] at i
  have Hx' : actN N H x' = y' := by have i := actN_app N W g t; rwa [Wt, g2, Ws] at i
  have Hy' : actN N H y' = u' := by have i := actN_app N W g s; rwa [Ws, Wx'] at i
  have Hu' : actN N H u' = z' := by have i := actN_app N W g x'; rwa [Wx', Wy'] at i
  have hq9 : Quad t s x' y' := ⟨N, H, hyN, sH, Ht, Hs, Hx'⟩
  -- Step 3: `H' = .dot H H` has `sigN = s` and sends `s ↦ x' ↦ y' ↦ u' ↦ z'`.
  let H' := LTerm.dot H H
  have sH' : sigN N H' = s := by rw [sigN_app, sH, Ht]
  have H's : actN N H' s = x' := by have i := actN_app N H H t; rwa [Ht, Hs] at i
  have H'x' : actN N H' x' = y' := by have i := actN_app N H H s; rwa [Hs, Hx'] at i
  have H'y' : actN N H' y' = u' := by have i := actN_app N H H x'; rwa [Hx', Hy'] at i
  have H'u' : actN N H' u' = z' := by have i := actN_app N H H y'; rwa [Hy', Hu'] at i
  -- Step 4: `Z = H' ∘ H'` witnesses `Triple s y' z'`.
  obtain ⟨Z, hZ⟩ := exact_composite N H' H'
  have sZ : sigN N Z = s := sigN_exact_square hsN sH' (by rw [H's]; exact hxN) hZ
  have Zs : actN N Z s = y' := by rw [hZ s hsN.le, H's, H'x']
  have Zy' : actN N Z y' = z' := by rw [hZ y' hyN.le, H'y', H'u']
  have htr10 : Triple s y' z' :=
    (triple_iff (N := N) hsN hyN h4).mpr ⟨Z, sZ, Zs, Zy'⟩
  exact ⟨hq, ⟨hsx', hstride⟩, hq9, ⟨hy'z', htr10⟩,
    chart_iff.mpr ⟨hq, ⟨hsx', hstride⟩, hq9, ⟨hy'z', htr10⟩⟩⟩

/-- **Exact upper bound on place 8 (`x`) from any witness `g` of `Quad 4 256 v w`:**
`x ≤ actN N g w` whenever `actN N g w < N`. -/
theorem greedy_eight_le_actN_quad (G : Greedy v w x y z)
    (sg : sigN N g = 4) (g0 : actN N g 4 = 256) (g1 : actN N g 256 = v) (g2 : actN N g v = w)
    (hgw : actN N g w < N) :
    x ≤ actN N g w := by
  have hwN : w < N := (le_actN g (by
    by_contra hge
    have hmono := actN_mono N g (show N ≤ w by omega)
    rw [actN_cap] at hmono
    omega)).trans_lt hgw
  obtain ⟨h256v, hvw⟩ := quad_lt G.seven
  have hwx : w < actN N g w := by
    have hst := actN_strict_active (N := N) (a := g) hvw (by rw [g2]; exact hwN)
    rwa [g2] at hst
  obtain ⟨W, hW⟩ := exact_composite N g g
  have sW : sigN N W = 4 := sigN_exact_square (by omega) sg (by rw [g0]; omega) hW
  have W4 : actN N W 4 = v := by rw [hW 4 (by omega), g0, g1]
  have W256 : actN N W 256 = w := by rw [hW 256 (by omega), g1, g2]
  have Wv : actN N W v = actN N g w := by rw [hW v (by omega), g2]
  have hstride : Stride v w (actN N g w) :=
    (stride_at (N := N) (by omega) (by omega) hwN hgw).mpr ⟨W, sW, W4, W256, Wv⟩
  exact G.eight_le _ ⟨hwx, hstride⟩

/-- **Exact upper bound on place 9 (`y`) from any witness `r` of `Stride v w x`:**
`y ≤ actN N r w` whenever `actN N r w < N`. -/
theorem greedy_nine_le_actN_stride (G : Greedy v w x y z) {r : LTerm}
    (sr : sigN N r = 4) (r0 : actN N r 4 = v) (r1 : actN N r 256 = w) (r2 : actN N r v = x)
    (hrw : actN N r w < N) :
    y ≤ actN N r w :=
  G.nine_le _ (stride_quad_nine G.seven sr r0 r1 r2 hrw)

/-- If `seed` has a least chart, then EVERY witness `g` of `Quad 4 256 t s` at level `N > g⁴(s)`
is bounded below by `Greedy v w x y z` at all five places 6–10 (unconditional, no `Leveled`). -/
theorem orbit_chart_least_bounds (G : Greedy v w x y z) (hl : ∃ ys, Least seed ys)
    (sg : sigN N g = 4) (g0 : actN N g 4 = 256) (g1 : actN N g 256 = t) (g2 : actN N g t = s)
    (h4 : actN N g (actN N g (actN N g (actN N g s))) < N) :
    v ≤ t ∧ w ≤ s ∧ x ≤ actN N g s ∧ y ≤ actN N g (actN N g s) ∧
      z ≤ actN N g (actN N g (actN N g (actN N g s))) := by
  have hadm := (orbit_chart_of_quad sg g0 g1 g2 h4).2.2.2.2
  have hall := (least_iff_all G.first).mp hl
  refine ⟨hall 5 (by simp) _ hadm, hall 6 (by simp) _ hadm, hall 7 (by simp) _ hadm,
    hall 8 (by simp) _ hadm, hall 9 (by simp) _ hadm⟩

/-- Unconditional orbit refutation at place 8 (no `Leveled`). -/
theorem no_least_of_quad_orbit_eight (G : Greedy v w x y z)
    (sg : sigN N g = 4) (g0 : actN N g 4 = 256) (g1 : actN N g 256 = t) (g2 : actN N g t = s)
    (h4 : actN N g (actN N g (actN N g (actN N g s))) < N)
    (hlt : actN N g s < x) :
    ¬ ∃ ys, Least seed ys := fun hl =>
  (orbit_chart_least_bounds G hl sg g0 g1 g2 h4).2.2.1.not_gt hlt

/-- Unconditional orbit refutation at place 9 (no `Leveled`). -/
theorem no_least_of_quad_orbit_nine (G : Greedy v w x y z)
    (sg : sigN N g = 4) (g0 : actN N g 4 = 256) (g1 : actN N g 256 = t) (g2 : actN N g t = s)
    (h4 : actN N g (actN N g (actN N g (actN N g s))) < N)
    (hlt : actN N g (actN N g s) < y) :
    ¬ ∃ ys, Least seed ys := fun hl =>
  (orbit_chart_least_bounds G hl sg g0 g1 g2 h4).2.2.2.1.not_gt hlt

/-- Unconditional orbit refutation at place 10 (no `Leveled`). -/
theorem no_least_of_quad_orbit_ten (G : Greedy v w x y z)
    (sg : sigN N g = 4) (g0 : actN N g 4 = 256) (g1 : actN N g 256 = t) (g2 : actN N g t = s)
    (h4 : actN N g (actN N g (actN N g (actN N g s))) < N)
    (hlt : actN N g (actN N g (actN N g (actN N g s))) < z) :
    ¬ ∃ ys, Least seed ys := fun hl =>
  (orbit_chart_least_bounds G hl sg g0 g1 g2 h4).2.2.2.2.not_gt hlt

end OrbitChart

/-! ## Section 3: Fixed-Stem Word-Monotonicity Criterion & Prefix-Only Refutations -/

section FixedStemCriterion

variable {v w x y z t s x' y' z' : ℕ}

/-- Prefix-only refutation of `∃ ys, Least seed ys` at place 8 (under `Leveled`). -/
theorem no_least_of_smaller_eight (H : Leveled) (G : Greedy v w x y z)
    (hq : Quad 4 256 t s) (hsx : s < x') (hst : Stride t s x') (hlt : x' < x) :
    ¬ ∃ ys, Least seed ys := by
  have p8 : Project seed [0, 1, 2, 4, 256, t, s, x'] := (eight_iff hq).mpr ⟨hsx, hst⟩
  obtain ⟨zs, hadm, hpref⟩ := project_extend_admitted H p8 (by simp)
  have hrd : RealizeTapeRecognition.read zs 7 = x' := by
    have := read_prefix hpref (show 7 < [0, 1, 2, 4, 256, t, s, x'].length by simp)
    exact this.symm
  exact no_least G hadm (i := 7) (by decide) (by rw [hrd]; exact hlt)

/-- Prefix-only refutation of `∃ ys, Least seed ys` at place 9 (under `Leveled`). -/
theorem no_least_of_smaller_nine (H : Leveled) (G : Greedy v w x y z)
    (hq : Quad 4 256 t s) (hsx : s < x') (hst : Stride t s x') (hq9 : Quad t s x' y')
    (hlt : y' < y) :
    ¬ ∃ ys, Least seed ys := by
  have p8 : Project seed [0, 1, 2, 4, 256, t, s, x'] := (eight_iff hq).mpr ⟨hsx, hst⟩
  have p9 : Project seed [0, 1, 2, 4, 256, t, s, x', y'] := (nine_iff p8).mpr hq9
  obtain ⟨zs, hadm, hpref⟩ := project_extend_admitted H p9 (by simp)
  have hrd : RealizeTapeRecognition.read zs 8 = y' := by
    have := read_prefix hpref (show 8 < [0, 1, 2, 4, 256, t, s, x', y'].length by simp)
    exact this.symm
  exact no_least G hadm (i := 8) (by decide) (by rw [hrd]; exact hlt)

/-- Direct refutation of `∃ ys, Least seed ys` at place 10 (no `Leveled` needed). -/
theorem no_least_of_smaller_ten (G : Greedy v w x y z)
    (hq : Quad 4 256 t s) (hsx : s < x') (hst : Stride t s x') (hq9 : Quad t s x' y')
    (hyz : y' < z') (htr : Triple s y' z') (hlt : z' < z) :
    ¬ ∃ ys, Least seed ys := by
  have hadm : Admitted seed [0, 1, 2, 4, 256, t, s, x', y', z'] :=
    chart_iff.mpr ⟨hq, ⟨hsx, hst⟩, hq9, ⟨hyz, htr⟩⟩
  exact no_least G hadm (i := 9) (by decide) hlt

/-- **Exact fixed-stem word-monotonicity characterization (under `Leveled`):**
for `Greedy v w x y z`, every admitted chart starting with `[0, 1, 2, 4, 256]` is pointwise
`≥ [0, 1, 2, 4, 256, v, w, x, y, z]` iff the four pure word-monotonicity laws at places 7–10 hold. -/
theorem fixed_stem_least_iff (H : Leveled) (G : Greedy v w x y z) :
    (∀ t s x' y' z', Admitted seed [0, 1, 2, 4, 256, t, s, x', y', z'] →
      v ≤ t ∧ w ≤ s ∧ x ≤ x' ∧ y ≤ y' ∧ z ≤ z') ↔
    (∀ t s, Quad 4 256 t s → w ≤ s) ∧
    (∀ t s x', Quad 4 256 t s → s < x' → Stride t s x' → x ≤ x') ∧
    (∀ t s x' y', Quad 4 256 t s → s < x' → Stride t s x' → Quad t s x' y' → y ≤ y') ∧
    (∀ t s x' y' z', Quad 4 256 t s → s < x' → Stride t s x' → Quad t s x' y' →
      y' < z' → Triple s y' z' → z ≤ z') := by
  constructor
  · intro hall
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro t s hq
      obtain ⟨zs, hadm, hpref⟩ := project_extend_admitted H (seven_iff.mpr hq) (by simp)
      have hlen : zs.length = 10 := hadm.length
      rcases zs with _|⟨m0,_|⟨m1,_|⟨m2,_|⟨m3,_|⟨m4,_|⟨m5,_|⟨m6,_|⟨m7,_|⟨m8,_|⟨m9,_|⟨_,_⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩ <;>
        simp at hlen
      rcases hpref with ⟨tail, htail⟩
      simp at htail
      obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, _⟩ := htail
      exact (hall t s m7 m8 m9 hadm).2.1
    · intro t s x' hq hsx hst
      obtain ⟨zs, hadm, hpref⟩ :=
        project_extend_admitted H ((eight_iff hq).mpr ⟨hsx, hst⟩) (by simp)
      have hlen : zs.length = 10 := hadm.length
      rcases zs with _|⟨m0,_|⟨m1,_|⟨m2,_|⟨m3,_|⟨m4,_|⟨m5,_|⟨m6,_|⟨m7,_|⟨m8,_|⟨m9,_|⟨_,_⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩ <;>
        simp at hlen
      rcases hpref with ⟨tail, htail⟩
      simp at htail
      obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, _⟩ := htail
      exact (hall t s x' m8 m9 hadm).2.2.1
    · intro t s x' y' hq hsx hst hq9
      have p8 := (eight_iff hq).mpr ⟨hsx, hst⟩
      obtain ⟨zs, hadm, hpref⟩ :=
        project_extend_admitted H ((nine_iff p8).mpr hq9) (by simp)
      have hlen : zs.length = 10 := hadm.length
      rcases zs with _|⟨m0,_|⟨m1,_|⟨m2,_|⟨m3,_|⟨m4,_|⟨m5,_|⟨m6,_|⟨m7,_|⟨m8,_|⟨m9,_|⟨_,_⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩ <;>
        simp at hlen
      rcases hpref with ⟨tail, htail⟩
      simp at htail
      obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, _⟩ := htail
      exact (hall t s x' y' m9 hadm).2.2.2.1
    · intro t s x' y' z' hq hsx hst hq9 hyz htr
      exact (hall t s x' y' z' (chart_iff.mpr ⟨hq, ⟨hsx, hst⟩, hq9, ⟨hyz, htr⟩⟩)).2.2.2.2
  · rintro ⟨m7, m8, m9, m10⟩ t s x' y' z' hadm
    obtain ⟨hq, ⟨hsx, hst⟩, hq9, ⟨hyz, htr⟩⟩ := chart_iff.mp hadm
    exact ⟨G.six_le t (quad_six hq), m7 t s hq, m8 t s x' hq hsx hst,
      m9 t s x' y' hq hsx hst hq9, m10 t s x' y' z' hq hsx hst hq9 hyz htr⟩

/-- Necessary condition for `∃ ys, Least seed ys`: all four word-monotonicity laws `(M7)`–`(M10)`
must hold (under `Leveled`). -/
theorem least_implies_word_monotone (H : Leveled) (G : Greedy v w x y z)
    (hl : ∃ ys, Least seed ys) :
    (∀ t s, Quad 4 256 t s → w ≤ s) ∧
    (∀ t s x', Quad 4 256 t s → s < x' → Stride t s x' → x ≤ x') ∧
    (∀ t s x' y', Quad 4 256 t s → s < x' → Stride t s x' → Quad t s x' y' → y ≤ y') ∧
    (∀ t s x' y' z', Quad 4 256 t s → s < x' → Stride t s x' → Quad t s x' y' →
      y' < z' → Triple s y' z' → z ≤ z') := by
  refine (fixed_stem_least_iff H G).mp fun t s x' y' z' hadm => ?_
  have hall := (least_iff_all G.first).mp hl
  exact ⟨hall 5 (by simp) _ hadm, hall 6 (by simp) _ hadm, hall 7 (by simp) _ hadm,
    hall 8 (by simp) _ hadm, hall 9 (by simp) _ hadm⟩

end FixedStemCriterion

/-! ## Section 4: Growth Chain, Places 8–10 Transport Obstructions, and General-Stem Decomposition -/

section BoundsAndGeneralStem

variable {N v w x y z : ℕ} {f : LTerm}

/-- Strict ordering and explicit tower lower bounds along the greedy chart `[0,1,2,4,256,v,w,x,y,z]`. -/
theorem greedy_chain_lt (G : Greedy v w x y z) :
    4 < 256 ∧ 256 < v ∧ v < w ∧ w < x ∧ x < y ∧ y < z ∧
      2 ^ (2 ^ 2059) ≤ v ∧ tower (C2 8) ≤ w ∧ tower (C2 16) ≤ x ∧
      tower (C2 32) ≤ y ∧ tower (C2 128) ≤ z := by
  obtain ⟨h256v, hvw⟩ := quad_lt G.seven
  have hwx : w < x := G.eight.1
  have hxy : x < y := (quad_mono G.nine hvw).2
  have hyz : y < z := G.ten.1
  have hv_far : 2 ^ (2 ^ 2059) ≤ v := four_far_256 G.six
  have hadm := G.admitted
  rw [gain_limit_shape] at hadm
  have hpw := linked_floor BOPath.Above.Product.factor_block.root.valid BOPath.Above.Product.gain_linked hadm
  rw [linkedFloor_factorRows, floorChart_eq] at hpw
  have hpw1 := (List.forall₂_cons.mp hpw).2
  have hpw2 := (List.forall₂_cons.mp hpw1).2
  have hpw3 := (List.forall₂_cons.mp hpw2).2
  have hpw4 := (List.forall₂_cons.mp hpw3).2
  have hpw5 := (List.forall₂_cons.mp hpw4).2
  have hpw6 := (List.forall₂_cons.mp hpw5).2
  have h6 : tower (C2 8) ≤ w := (List.forall₂_cons.mp hpw6).1
  have hpw7 := (List.forall₂_cons.mp hpw6).2
  have h7 : tower (C2 16) ≤ x := (List.forall₂_cons.mp hpw7).1
  have hpw8 := (List.forall₂_cons.mp hpw7).2
  have h8 : tower (C2 32) ≤ y := (List.forall₂_cons.mp hpw8).1
  have hpw9 := (List.forall₂_cons.mp hpw8).2
  have h9 : tower (C2 128) ≤ z := (List.forall₂_cons.mp hpw9).1
  exact ⟨by decide, h256v, hvw, hwx, hxy, hyz, hv_far, h6, h7, h8, h9⟩

/-- Fixed-seed inflationary obstruction at place 8: no word `f` fixing `256` can map any `x' ≥ x`
below `x`. -/
theorem fix_seed_cannot_beat_eight {x' : ℕ}
    (hf256 : actN N f 256 = 256) (h256 : 256 < N) (hx : x ≤ x') (hxN : x' < N) :
    256 < sigN N f ∧ x ≤ actN N f x' := by
  have hs : 256 < sigN N f := by
    by_contra hle
    exact (actN_gt_of_ge_sigN f 256 h256 (by omega)).ne hf256.symm
  exact ⟨hs, hx.trans (le_actN f hxN)⟩

/-- Fixed-seed inflationary obstruction at place 9: no word `f` fixing `256` can map any `y' ≥ y`
below `y`. -/
theorem fix_seed_cannot_beat_nine {y' : ℕ}
    (hf256 : actN N f 256 = 256) (h256 : 256 < N) (hy : y ≤ y') (hyN : y' < N) :
    256 < sigN N f ∧ y ≤ actN N f y' :=
  fix_seed_cannot_beat_eight hf256 h256 hy hyN

/-- Fixed-seed inflationary obstruction at place 10: no word `f` fixing `256` can map any `z' ≥ z`
below `z`. -/
theorem fix_seed_cannot_beat_ten {z' : ℕ}
    (hf256 : actN N f 256 = 256) (h256 : 256 < N) (hz : z ≤ z') (hzN : z' < N) :
    256 < sigN N f ∧ z ≤ actN N f z' :=
  fix_seed_cannot_beat_eight hf256 h256 hz hzN

/-- **General-stem chart decomposition:**
every admitted 10-element chart `[m₀, ..., m₉]` of `seed` (regardless of whether its stem equals
`[0, 1, 2, 4, 256]`) satisfies `Admitted stem [m₀, m₁, m₂, m₃, m₄]`, strict ordering
`m₀ < m₁ < ... < m₉`, `4 ≤ m₃`, `256 ≤ m₄`, `Quad m₃ m₄ m₅ m₆`, `Pass [m₃, m₄, m₅, m₆, m₇] 2`,
`Quad m₅ m₆ m₇ m₈`, and `Pass [m₀, m₁, m₂, m₆, m₈, m₉] 3`. -/
theorem general_admitted_implies {m₀ m₁ m₂ m₃ m₄ m₅ m₆ m₇ m₈ m₉ : ℕ}
    (h : Admitted seed [m₀, m₁, m₂, m₃, m₄, m₅, m₆, m₇, m₈, m₉]) :
    Admitted BOPath.Above.Product.stem [m₀, m₁, m₂, m₃, m₄] ∧
      4 ≤ m₃ ∧ 256 ≤ m₄ ∧ m₃ < m₄ ∧ m₄ < m₅ ∧ m₅ < m₆ ∧ m₆ < m₇ ∧ m₇ < m₈ ∧ m₈ < m₉ ∧
      Quad m₃ m₄ m₅ m₆ ∧
      Pass [m₃, m₄, m₅, m₆, m₇] 2 ∧
      Quad m₅ m₆ m₇ m₈ ∧
      Pass [m₀, m₁, m₂, m₆, m₈, m₉] 3 := by
  have hproj : Project seed [m₀, m₁, m₂, m₃, m₄, m₅, m₆, m₇, m₈, m₉] :=
    (finished (by rw [gain_rows]; rfl)).mpr h
  have hsrt := hproj.sorted
  simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
    forall_eq] at hsrt
  have hstem : Admitted BOPath.Above.Product.stem [m₀, m₁, m₂, m₃, m₄] := by
    have p5 : Project seed [m₀, m₁, m₂, m₃, m₄] :=
      hproj.restrict ⟨[m₅, m₆, m₇, m₈, m₉], rfl⟩
    rw [gain_limit_shape] at p5
    exact (prefix_iff BOPath.Above.Product.factor_block.root.valid BOPath.Above.Product.gain_linked (by simp)).mp p5
  have hm3 : 4 ≤ m₃ := stem_below h 3 (by decide)
  have hm4 : 256 ≤ m₄ := stem_below h 4 (by decide)
  have hr4 : Pass [m₃, m₄, m₅, m₆] 1 := hproj.rows ([3, 4, 5, 6], 1) (by rw [gain_rows]; simp)
  have hr5 : Pass [m₃, m₄, m₅, m₆, m₇] 2 :=
    hproj.rows ([3, 4, 5, 6, 7], 2) (by rw [gain_rows]; simp)
  have hr6 : Pass [m₅, m₆, m₇, m₈] 1 := hproj.rows ([5, 6, 7, 8], 1) (by rw [gain_rows]; simp)
  have hr7 : Pass [m₀, m₁, m₂, m₆, m₈, m₉] 3 :=
    hproj.rows ([0, 1, 2, 6, 8, 9], 3) (by rw [gain_rows]; simp)
  have h34 : m₃ < m₄ := hsrt.2.2.2.1.1
  have h45 : m₄ < m₅ := hsrt.2.2.2.2.1.1
  have h56 : m₅ < m₆ := hsrt.2.2.2.2.2.1.1
  have h67 : m₆ < m₇ := hsrt.2.2.2.2.2.2.1.1
  have h78 : m₇ < m₈ := hsrt.2.2.2.2.2.2.2.1.1
  have h89 : m₈ < m₉ := hsrt.2.2.2.2.2.2.2.2.1
  exact ⟨hstem, hm3, hm4, h34, h45, h56, h67, h78, h89,
    (quad_row h34).mpr hr4, hr5, (quad_row h56).mpr hr6, hr7⟩

end BoundsAndGeneralStem

end LogicUnity.CrossRepo.GeminiMixedSeedPlaces

#print axioms LogicUnity.CrossRepo.GeminiMixedSeedPlaces.stride_lt
#print axioms LogicUnity.CrossRepo.GeminiMixedSeedPlaces.stride_triple_four
#print axioms LogicUnity.CrossRepo.GeminiMixedSeedPlaces.stride_quad_four
#print axioms LogicUnity.CrossRepo.GeminiMixedSeedPlaces.stride_quad_nine
#print axioms LogicUnity.CrossRepo.GeminiMixedSeedPlaces.quad_double_orbit
#print axioms LogicUnity.CrossRepo.GeminiMixedSeedPlaces.stride_transport
#print axioms LogicUnity.CrossRepo.GeminiMixedSeedPlaces.orbit_chart_of_quad
#print axioms LogicUnity.CrossRepo.GeminiMixedSeedPlaces.greedy_eight_le_actN_quad
#print axioms LogicUnity.CrossRepo.GeminiMixedSeedPlaces.greedy_nine_le_actN_stride
#print axioms LogicUnity.CrossRepo.GeminiMixedSeedPlaces.orbit_chart_least_bounds
#print axioms LogicUnity.CrossRepo.GeminiMixedSeedPlaces.no_least_of_quad_orbit_eight
#print axioms LogicUnity.CrossRepo.GeminiMixedSeedPlaces.no_least_of_quad_orbit_nine
#print axioms LogicUnity.CrossRepo.GeminiMixedSeedPlaces.no_least_of_quad_orbit_ten
#print axioms LogicUnity.CrossRepo.GeminiMixedSeedPlaces.no_least_of_smaller_eight
#print axioms LogicUnity.CrossRepo.GeminiMixedSeedPlaces.no_least_of_smaller_nine
#print axioms LogicUnity.CrossRepo.GeminiMixedSeedPlaces.no_least_of_smaller_ten
#print axioms LogicUnity.CrossRepo.GeminiMixedSeedPlaces.fixed_stem_least_iff
#print axioms LogicUnity.CrossRepo.GeminiMixedSeedPlaces.least_implies_word_monotone
#print axioms LogicUnity.CrossRepo.GeminiMixedSeedPlaces.greedy_chain_lt
#print axioms LogicUnity.CrossRepo.GeminiMixedSeedPlaces.fix_seed_cannot_beat_eight
#print axioms LogicUnity.CrossRepo.GeminiMixedSeedPlaces.fix_seed_cannot_beat_nine
#print axioms LogicUnity.CrossRepo.GeminiMixedSeedPlaces.fix_seed_cannot_beat_ten
#print axioms LogicUnity.CrossRepo.GeminiMixedSeedPlaces.general_admitted_implies
