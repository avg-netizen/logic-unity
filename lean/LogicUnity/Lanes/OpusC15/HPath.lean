import LogicUnity.Lanes.OpusC11.HPath

/-!
# LogicUnity.Lanes.OpusC15.HPath

Discharges `hpath` (dimension 3) under `0_1 = 0` and `t_2 > 0` (no condition on `t_1`).

Simplification of the C-digitentry hand argument: every per-letter step is CONTEXT-FREE.
For every letter `σ` and `p ∈ {pf, pt} = {f(1,2), t(1,2)}` we prove `σ(0,1) · p = 0`
(`col01_mul_zero`), from the rules evaluated in the EMPTY context:
* digits `d0, d1, d2`: rules `f0, f1, f2, t0, t1, t2` at `(0,2)` (lhs ends in a digit, so its
  `(0,2)` entry is `0`; the rhs `c e` has `(0,2)` entry `≥ c(0,1)·e(1,2)`);
* `f`: rules `l1, l2` at `(0,2)` with `◁(0,0) ≥ 1`;
* `t`: rule `t0` at `(0,1)` with `0_1 = 0` (`OpusC11.t01_mul_zero`) and the `d0` case;
* `◁`: `·pt` from `l0` at `(0,2)`; `·pf` from `l2` at `(0,2)`: `◁(0,1)·f(1,2)·t(2,2) ≤ (◁ f t)(0,2)
  ≤ (◁ 2)(0,2) = 0` with `t_2 > 0`. (The hand argument used `l0` at `(0,1)` and `t_1 > 0`; that
  is not needed, so kind (B) with `0_1 = 0` at state 1 is covered too.)
* `▷`: column 1 of the normalized `▷` vanishes.
Then `(uσ)(0,1)·p = u(0,0)·(σ(0,1)·p) + (u(0,1)·p)·σ(1,1)` closes a plain reverse induction.
-/

namespace LogicUnity.Lanes.OpusC15

open LogicUnity.TrackC LogicUnity.Lanes.OpusC LogicUnity.Lanes.OpusC5 LogicUnity.Lanes.OpusC10
  LogicUnity.Lanes.OpusC11

/-- A two-letter product whose second letter has zero `(0,2)` and `(1,2)` entries has a zero
`(0,2)` entry, given all first-row `(0,2)` entries vanish. -/
theorem prod02_zero (J : MatrixInterp 3) (hT : J.IsUpperTriangular)
    (hz : ∀ σ, J.mat σ 0 2 = 0) (a b : Sym) (hb : J.mat b 1 2 = 0) :
    (J.mat a * J.mat b) 0 2 = 0 := by
  rw [Matrix.mul_apply, Fin.sum_univ_four, hz b, hb, hz a, hT b 3 2 (by decide)]
  ring

theorem term_le (X Y : Matrix (Fin 4) (Fin 4) ℝ) (hX : ∀ i j, 0 ≤ X i j)
    (hY : ∀ i j, 0 ≤ Y i j) (i k j : Fin 4) : X i k * Y k j ≤ (X * Y) i j := by
  rw [Matrix.mul_apply]
  exact Finset.single_le_sum (f := fun k => X i k * Y k j)
    (fun k _ => mul_nonneg (hX _ _) (hY _ _)) (Finset.mem_univ k)

theorem mul_nonneg' (X Y : Matrix (Fin 4) (Fin 4) ℝ) (hX : ∀ i j, 0 ≤ X i j)
    (hY : ∀ i j, 0 ≤ Y i j) (i j : Fin 4) : 0 ≤ (X * Y) i j := by
  rw [Matrix.mul_apply]
  exact Finset.sum_nonneg (fun k _ => mul_nonneg (hX _ _) (hY _ _))

/-- Two-letter rule `a b → c e` with `b(1,2) = 0`: `c(0,1)·e(1,2) = 0`. -/
theorem rule2_tail (J : MatrixInterp 3) (hT : J.IsUpperTriangular) (hw : J.WeaklyOrients)
    (hz : ∀ σ, J.mat σ 0 2 = 0) (r : Rule) (a b c e : Sym)
    (hl : r.lhs = [a, b]) (hr : r.rhs = [c, e]) (hb : J.mat b 1 2 = 0) :
    J.mat c 0 1 * J.mat e 1 2 = 0 := by
  have h := rule2 J hw r a b c e hl hr 2
  rw [prod02_zero J hT hz a b hb] at h
  have h2 := term_le (J.mat c) (J.mat e) (J.nonneg c) (J.nonneg e) 0 1 2
  exact le_antisymm (le_trans h2 h) (mul_nonneg (J.nonneg _ _ _) (J.nonneg _ _ _))

/-- Three-letter rules `◁ b → ◁ f e` with `b(1,2) = 0`: `f(0,1)·e(1,2) = 0`. -/
theorem rule3_tail (J : MatrixInterp 3) (hT : J.IsUpperTriangular) (hw : J.WeaklyOrients)
    (h00 : ∀ σ, 1 ≤ J.mat σ 0 0) (hz : ∀ σ, J.mat σ 0 2 = 0) (r : Rule) (b e : Sym)
    (hl : r.lhs = [.lmark, b]) (hr : r.rhs = [.lmark, .f, e]) (hb : J.mat b 1 2 = 0) :
    J.mat .f 0 1 * J.mat e 1 2 = 0 := by
  have h := hw r 0 2
  rw [hl, hr] at h
  simp only [MatrixInterp.eval, Matrix.mul_one] at h
  rw [prod02_zero J hT hz .lmark b hb] at h
  have hfe := mul_nonneg' (J.mat .f) (J.mat e) (J.nonneg _) (J.nonneg _)
  have h1 := term_le (J.mat .lmark) (J.mat .f * J.mat e) (J.nonneg _) hfe 0 0 2
  have h2 := term_le (J.mat .f) (J.mat e) (J.nonneg _) (J.nonneg _) 0 1 2
  have hL := h00 .lmark
  have hn : 0 ≤ J.mat .f 0 1 * J.mat e 1 2 := mul_nonneg (J.nonneg _ _ _) (J.nonneg _ _ _)
  have hfe02 : 0 ≤ (J.mat .f * J.mat e) 0 2 := hfe 0 2
  have : (J.mat .f * J.mat e) 0 2 ≤ 0 := by nlinarith
  linarith

/-- **Every letter: `σ(0,1)·f(1,2) = 0` and `σ(0,1)·t(1,2) = 0`**, under `0_1 = 0`, `t_2 > 0`. -/
theorem col01_mul_zero (J : MatrixInterp 3) (hT : J.IsUpperTriangular)
    (h00 : ∀ σ, 1 ≤ J.mat σ 0 0) (hw : J.WeaklyOrients) (hz : ∀ σ, J.mat σ 0 2 = 0)
    (p0 : J.mat .d0 1 2 = 0) (p1 : J.mat .d1 1 2 = 0) (p2 : J.mat .d2 1 2 = 0)
    (zR : J.mat .rmark 0 1 = 0) (z1 : J.mat .d0 1 1 = 0) (ht2 : 0 < J.mat .t 2 2)
    (σ : Sym) :
    J.mat σ 0 1 * J.mat .f 1 2 = 0 ∧ J.mat σ 0 1 * J.mat .t 1 2 = 0 := by
  have d0f := rule2_tail J hT hw hz .f0 .f .d0 .d0 .f rfl rfl p0
  have d0t := rule2_tail J hT hw hz .f1 .f .d1 .d0 .t rfl rfl p1
  have hpf := J.nonneg .f 1 2
  have hpt := J.nonneg .t 1 2
  cases σ
  · exact ⟨d0f, d0t⟩
  · exact ⟨rule2_tail J hT hw hz .f2 .f .d2 .d1 .f rfl rfl p2,
      rule2_tail J hT hw hz .t0 .t .d0 .d1 .t rfl rfl p0⟩
  · exact ⟨rule2_tail J hT hw hz .t1 .t .d1 .d2 .f rfl rfl p1,
      rule2_tail J hT hw hz .t2 .t .d2 .d2 .t rfl rfl p2⟩
  · exact ⟨rule3_tail J hT hw h00 hz .l1 .d1 .f rfl rfl p1,
      rule3_tail J hT hw h00 hz .l2 .d2 .t rfl rfl p2⟩
  · exact ⟨t01_mul_zero J hT hw h00 z1 _ hpf d0f, t01_mul_zero J hT hw h00 z1 _ hpt d0t⟩
  · refine ⟨?_, rule2_tail J hT hw hz .l0 .lmark .d0 .lmark .t rfl rfl p0⟩
    -- rule l2 at (0,2): ◁(0,1)·f(1,2)·t(2,2) ≤ (◁ f t)(0,2) ≤ (◁ 2)(0,2) = 0, and t_2 > 0
    have h := hw .l2 0 2
    simp only [Rule.lhs, Rule.rhs, MatrixInterp.eval, Matrix.mul_one] at h
    rw [prod02_zero J hT hz .lmark .d2 p2] at h
    have hft := mul_nonneg' (J.mat .f) (J.mat .t) (J.nonneg _) (J.nonneg _)
    have h1 := term_le (J.mat .lmark) (J.mat .f * J.mat .t) (J.nonneg _) hft 0 1 2
    have h2 := term_le (J.mat .f) (J.mat .t) (J.nonneg _) (J.nonneg _) 1 2 2
    have hB := J.nonneg .lmark 0 1
    have key : J.mat .lmark 0 1 * J.mat .f 1 2 * J.mat .t 2 2 ≤ 0 := by
      have := mul_le_mul_of_nonneg_left h2 hB
      nlinarith
    have hn : 0 ≤ J.mat .lmark 0 1 * J.mat .f 1 2 := mul_nonneg hB hpf
    by_contra hne
    have hpos : 0 < J.mat .lmark 0 1 * J.mat .f 1 2 := lt_of_le_of_ne hn (Ne.symm hne)
    have := mul_pos hpos ht2
    linarith
  · rw [zR]; exact ⟨zero_mul _, zero_mul _⟩

/-- **The induction: no word meets a letter edge `f(1,2)`, `t(1,2)` from state 1.** -/
theorem hpath_core (J : MatrixInterp 3) (hT : J.IsUpperTriangular)
    (h00 : ∀ σ, 1 ≤ J.mat σ 0 0) (hw : J.WeaklyOrients) (hz : ∀ σ, J.mat σ 0 2 = 0)
    (p0 : J.mat .d0 1 2 = 0) (p1 : J.mat .d1 1 2 = 0) (p2 : J.mat .d2 1 2 = 0)
    (zR : J.mat .rmark 0 1 = 0) (z1 : J.mat .d0 1 1 = 0) (ht2 : 0 < J.mat .t 2 2) :
    ∀ u, J.eval u 0 1 * J.mat .f 1 2 = 0 ∧ J.eval u 0 1 * J.mat .t 1 2 = 0 := by
  intro u
  induction u using List.reverseRecOn with
  | nil => simp [MatrixInterp.eval]
  | append_singleton u σ ih =>
    obtain ⟨cf, ct⟩ := col01_mul_zero J hT h00 hw hz p0 p1 p2 zR z1 ht2 σ
    rw [eval_snoc_01 J hT]
    constructor
    · calc (J.eval u 0 0 * J.mat σ 0 1 + J.eval u 0 1 * J.mat σ 1 1) * J.mat .f 1 2
            = J.eval u 0 0 * (J.mat σ 0 1 * J.mat .f 1 2)
              + (J.eval u 0 1 * J.mat .f 1 2) * J.mat σ 1 1 := by ring
          _ = 0 := by rw [cf, ih.1]; ring
    · calc (J.eval u 0 0 * J.mat σ 0 1 + J.eval u 0 1 * J.mat σ 1 1) * J.mat .t 1 2
            = J.eval u 0 0 * (J.mat σ 0 1 * J.mat .t 1 2)
              + (J.eval u 0 1 * J.mat .t 1 2) * J.mat σ 1 1 := by ring
          _ = 0 := by rw [ct, ih.2]; ring

/-- `hpath` for `normMarkers I`, given all first-row `(0,2)` entries vanish. -/
theorem hpath_norm (I : MatrixInterp 3) (hT : I.IsUpperTriangular)
    (h00 : ∀ σ, 1 ≤ I.mat σ 0 0) (hw : I.WeaklyOrients)
    (hz : ∀ σ, (normMarkers I).mat σ 0 2 = 0)
    (p0 : I.mat .d0 1 2 = 0) (p1 : I.mat .d1 1 2 = 0) (p2 : I.mat .d2 1 2 = 0)
    (z1 : I.mat .d0 1 1 = 0) (ht2 : 0 < I.mat .t 2 2) :
    ∀ u, (normMarkers I).eval u 0 1 * I.mat .f 1 2 = 0 ∧
      (normMarkers I).eval u 0 1 * I.mat .t 1 2 = 0 := by
  have h10 : (1 : Fin 4) ≠ 0 := by decide
  have h1l : (1 : Fin 4) ≠ Fin.last 3 := by decide
  have h := hpath_core (normMarkers I) (normMarkers_triangular I hT) (normMarkers_first I h00)
    (normMarkers_weak I hw) hz (by rw [nd I .d0 (by decide)]; exact p0)
    (by rw [nd I .d1 (by decide)]; exact p1) (by rw [nd I .d2 (by decide)]; exact p2)
    (norm_rmark_col I 1 h10 h1l 0) (by rw [nd I .d0 (by decide)]; exact z1)
    (by rw [nd I .t (by decide)]; exact ht2)
  intro u
  rw [← nd I .f (by decide) 1 2, ← nd I .t (by decide) 1 2]
  exact h u

/-- **Dimension 3, state 1 with `0_1 = 0`, state 2 of kind (C) with `max(f_2,t_2) > 1`,
no digit edges `1 → 2`: state 2 is unreachable** (after marker normalization). No `hpath`. -/
theorem dim3_kindC_second (I : MatrixInterp 3) (hT : I.IsUpperTriangular)
    (h00 : ∀ σ, 1 ≤ I.mat σ 0 0) (hw : I.WeaklyOrients)
    (z1 : I.mat .d0 1 1 = 0)
    (ct : 0 < I.mat .t 2 2)
    (c0 : I.mat .d0 2 2 = 0) (c1 : I.mat .d1 2 2 = 0) (c2 : I.mat .d2 2 2 = 0)
    (hbig : 1 < I.mat .f 2 2 ∨ 1 < I.mat .t 2 2)
    (p0 : I.mat .d0 1 2 = 0) (p1 : I.mat .d1 1 2 = 0) (p2 : I.mat .d2 1 2 = 0) :
    ¬ Reach (normMarkers I) 2 := by
  have h20 : (2 : Fin 4) ≠ 0 := by decide
  have h2l : (2 : Fin 4) ≠ Fin.last 3 := by decide
  have hTJ := normMarkers_triangular I hT
  have hz : ∀ σ, (normMarkers I).mat σ 0 2 = 0 := by
    refine kindC_entry_zero (normMarkers I) hTJ (normMarkers_first I h00) (normMarkers_weak I hw)
      2 h20 ?_ (norm_rmark_col I 2 h20 h2l 0) ?_ ?_ ?_ ?_ ?_
    · apply digitClean2
      · rw [nd I .d0 (by decide)]; exact p0
      · rw [nd I .d1 (by decide)]; exact p1
      · rw [nd I .d2 (by decide)]; exact p2
    · rw [nd I .t (by decide)]; exact ct
    · rw [nd I .d0 (by decide)]; exact c0
    · rw [nd I .d1 (by decide)]; exact c1
    · rw [nd I .d2 (by decide)]; exact c2
    · rw [nd I .f (by decide), nd I .t (by decide)]; exact hbig
  exact dim3_kindC_second_digit I hT h00 hw ct c0 c1 c2 hbig p0 p1 p2
    (hpath_norm I hT h00 hw hz p0 p1 p2 z1 ct)

/-- **Dimension 3, state 1 with `0_1 = 0`, state 2 of kind (A) with `t_2 > 1`,
no digit edges `1 → 2`: state 2 is unreachable** (after marker normalization). No `hpath`. -/
theorem dim3_kindA_second (I : MatrixInterp 3) (hT : I.IsUpperTriangular)
    (h00 : ∀ σ, 1 ≤ I.mat σ 0 0) (hw : I.WeaklyOrients)
    (z1 : I.mat .d0 1 1 = 0)
    (af : I.mat .f 2 2 = 0) (a0 : I.mat .d0 2 2 = 0) (a1 : I.mat .d1 2 2 = 0)
    (het : 1 < I.mat .t 2 2)
    (p0 : I.mat .d0 1 2 = 0) (p1 : I.mat .d1 1 2 = 0) (p2 : I.mat .d2 1 2 = 0) :
    ¬ Reach (normMarkers I) 2 := by
  have h20 : (2 : Fin 4) ≠ 0 := by decide
  have h2l : (2 : Fin 4) ≠ Fin.last 3 := by decide
  have hTJ := normMarkers_triangular I hT
  have hz : ∀ σ, (normMarkers I).mat σ 0 2 = 0 := by
    refine kindA_entry_zero (normMarkers I) hTJ (normMarkers_first I h00) (normMarkers_weak I hw)
      2 h20 ?_ (norm_rmark_col I 2 h20 h2l 0) ?_ ?_ ?_ ?_
    · apply digitClean2
      · rw [nd I .d0 (by decide)]; exact p0
      · rw [nd I .d1 (by decide)]; exact p1
      · rw [nd I .d2 (by decide)]; exact p2
    · rw [nd I .f (by decide)]; exact af
    · rw [nd I .d0 (by decide)]; exact a0
    · rw [nd I .d1 (by decide)]; exact a1
    · rw [nd I .t (by decide)]; exact het
  exact dim3_kindA_second_digit I hT h00 hw af a0 a1 het p0 p1 p2
    (hpath_norm I hT h00 hw hz p0 p1 p2 z1 (by linarith))

/-! ### Cells: the digit-edge hypotheses discharged by `OpusC7.NoEdge` -/

/-- **Cell (A) → (C), dimension 3**: kind (A) at 1, kind (C) at 2 with
`max(f_2,t_2) > 1`: state 2 unreachable. -/
theorem dim3_cell_A_C (I : MatrixInterp 3) (hT : I.IsUpperTriangular)
    (h00 : ∀ σ, 1 ≤ I.mat σ 0 0) (hw : I.WeaklyOrients)
    (kf : I.mat .f 1 1 = 0) (k0 : I.mat .d0 1 1 = 0) (k1 : I.mat .d1 1 1 = 0)
    (cf : 0 < I.mat .f 2 2) (ct : 0 < I.mat .t 2 2)
    (c0 : I.mat .d0 2 2 = 0) (c1 : I.mat .d1 2 2 = 0) (c2 : I.mat .d2 2 2 = 0)
    (hbig : 1 < I.mat .f 2 2 ∨ 1 < I.mat .t 2 2) :
    ¬ Reach (normMarkers I) 2 := by
  obtain ⟨p0, p1, p2⟩ := LogicUnity.Lanes.OpusC7.kindA_kindC_digits I hT hw 1 2 rfl
    kf k0 k1 cf ct c0 c1
  exact dim3_kindC_second I hT h00 hw k0 ct c0 c1 c2 hbig p0 p1 p2

/-- **Cell equal diagonal (`f_1 = t_1`, `ζ = 0`) → (C), dimension 3**, with
`t_1 < f_2` or `t_1 < t_2` and `max(f_2,t_2) > 1`: state 2 unreachable. -/
theorem dim3_cell_eq0_C (I : MatrixInterp 3) (hT : I.IsUpperTriangular)
    (h00 : ∀ σ, 1 ≤ I.mat σ 0 0) (hw : I.WeaklyOrients)
    (hft : I.mat .f 1 1 = I.mat .t 1 1) (z0 : I.mat .d0 1 1 = 0) (z1 : I.mat .d1 1 1 = 0)
    (z2 : I.mat .d2 1 1 = 0)
    (cf : 0 < I.mat .f 2 2) (ct : 0 < I.mat .t 2 2)
    (c0 : I.mat .d0 2 2 = 0) (c1 : I.mat .d1 2 2 = 0) (c2 : I.mat .d2 2 2 = 0)
    (hrel : I.mat .t 1 1 < I.mat .f 2 2 ∨ I.mat .t 1 1 < I.mat .t 2 2)
    (hbig : 1 < I.mat .f 2 2 ∨ 1 < I.mat .t 2 2) :
    ¬ Reach (normMarkers I) 2 := by
  obtain ⟨p0, p1, p2⟩ := LogicUnity.Lanes.OpusC7.equal0_kindC_digits I hT hw 1 2 rfl
    hft z0 z1 z2 cf ct c0 c1 c2 hrel
  exact dim3_kindC_second I hT h00 hw z0 ct c0 c1 c2 hbig p0 p1 p2

/-- **Cell equal diagonal (`f_1 = t_1`, `ζ = 0`) → (A) with `2_2 = 0`, dimension 3**,
with `t_1 < t_2` and `t_2 > 1`: state 2 unreachable. -/
theorem dim3_cell_eq0_A (I : MatrixInterp 3) (hT : I.IsUpperTriangular)
    (h00 : ∀ σ, 1 ≤ I.mat σ 0 0) (hw : I.WeaklyOrients)
    (hft : I.mat .f 1 1 = I.mat .t 1 1) (z0 : I.mat .d0 1 1 = 0) (z1 : I.mat .d1 1 1 = 0)
    (z2 : I.mat .d2 1 1 = 0)
    (af : I.mat .f 2 2 = 0) (a0 : I.mat .d0 2 2 = 0) (a1 : I.mat .d1 2 2 = 0)
    (a2 : I.mat .d2 2 2 = 0)
    (hrel : I.mat .t 1 1 < I.mat .t 2 2) (het : 1 < I.mat .t 2 2) :
    ¬ Reach (normMarkers I) 2 := by
  obtain ⟨p0, p1, h⟩ := LogicUnity.Lanes.OpusC7.equal0_kindA_digits I hT hw 1 2 rfl
    hft z0 z1 z2 af a0 a1 hrel
  rw [a2, mul_zero] at h
  have hpos : 0 < I.mat .t 2 2 - I.mat .t 1 1 := by linarith
  have p2 : I.mat .d2 1 2 = 0 :=
    le_antisymm (by nlinarith [I.nonneg .d2 1 2]) (I.nonneg .d2 1 2)
  exact dim3_kindA_second I hT h00 hw z0 af a0 a1 het p0 p1 p2

/-- **Cell (A) → (A), dimension 3**, `t_2 > 1`, given the one edge the digit rules
leave open, `2(1,2) = 0` (`kindA_kindA_digits` gives `0(1,2) = 1(1,2) = 0`). -/
theorem dim3_cell_A_A (I : MatrixInterp 3) (hT : I.IsUpperTriangular)
    (h00 : ∀ σ, 1 ≤ I.mat σ 0 0) (hw : I.WeaklyOrients)
    (kf : I.mat .f 1 1 = 0) (k0 : I.mat .d0 1 1 = 0) (k1 : I.mat .d1 1 1 = 0)
    (af : I.mat .f 2 2 = 0) (a0 : I.mat .d0 2 2 = 0) (a1 : I.mat .d1 2 2 = 0)
    (het : 1 < I.mat .t 2 2) (p2 : I.mat .d2 1 2 = 0) :
    ¬ Reach (normMarkers I) 2 := by
  obtain ⟨p0, p1, _, _⟩ := LogicUnity.Lanes.OpusC7.kindA_kindA_digits I hT hw 1 2 rfl
    kf k0 k1 af a0 a1 (by linarith)
  exact dim3_kindA_second I hT h00 hw k0 af a0 a1 het p0 p1 p2

/-- **Cell (B) with `0_1 = 0` → (C), dimension 3** (`t_1 = 0_1 = 1_1 = 2_1 = 0`), kind (C) at 2
with `max(f_2,t_2) > 1`: state 2 unreachable. (The residual case of the C-digitentry hand
argument; closed by rule `l2`.) -/
theorem dim3_cell_B0_C (I : MatrixInterp 3) (hT : I.IsUpperTriangular)
    (h00 : ∀ σ, 1 ≤ I.mat σ 0 0) (hw : I.WeaklyOrients)
    (bt : I.mat .t 1 1 = 0) (b0 : I.mat .d0 1 1 = 0) (b1 : I.mat .d1 1 1 = 0)
    (b2 : I.mat .d2 1 1 = 0)
    (cf : 0 < I.mat .f 2 2) (ct : 0 < I.mat .t 2 2)
    (c0 : I.mat .d0 2 2 = 0) (c1 : I.mat .d1 2 2 = 0) (c2 : I.mat .d2 2 2 = 0)
    (hbig : 1 < I.mat .f 2 2 ∨ 1 < I.mat .t 2 2) :
    ¬ Reach (normMarkers I) 2 := by
  obtain ⟨p0, p1, p2⟩ := LogicUnity.Lanes.OpusC7.kindB0_kindC_digits I hT hw 1 2 rfl
    bt b0 b1 b2 cf ct c0 c1 c2
  exact dim3_kindC_second I hT h00 hw b0 ct c0 c1 c2 hbig p0 p1 p2

/-- **Cell (B) with `0_1 = 0` → (A) with `2_2 = 0`, dimension 3**, `t_2 > 1`: state 2
unreachable. -/
theorem dim3_cell_B0_A (I : MatrixInterp 3) (hT : I.IsUpperTriangular)
    (h00 : ∀ σ, 1 ≤ I.mat σ 0 0) (hw : I.WeaklyOrients)
    (bt : I.mat .t 1 1 = 0) (b0 : I.mat .d0 1 1 = 0) (b1 : I.mat .d1 1 1 = 0)
    (b2 : I.mat .d2 1 1 = 0)
    (af : I.mat .f 2 2 = 0) (a0 : I.mat .d0 2 2 = 0) (a1 : I.mat .d1 2 2 = 0)
    (a2 : I.mat .d2 2 2 = 0) (het : 1 < I.mat .t 2 2) :
    ¬ Reach (normMarkers I) 2 := by
  obtain ⟨p0, p1, h⟩ := LogicUnity.Lanes.OpusC7.kindB0_kindA_digits I hT hw 1 2 rfl
    bt b0 b1 b2 af a0 a1 (by linarith)
  rw [a2, mul_zero] at h
  have p2 : I.mat .d2 1 2 = 0 :=
    le_antisymm (by nlinarith [I.nonneg .d2 1 2]) (I.nonneg .d2 1 2)
  exact dim3_kindA_second I hT h00 hw b0 af a0 a1 het p0 p1 p2

end LogicUnity.Lanes.OpusC15

#print axioms LogicUnity.Lanes.OpusC15.prod02_zero
#print axioms LogicUnity.Lanes.OpusC15.rule2_tail
#print axioms LogicUnity.Lanes.OpusC15.rule3_tail
#print axioms LogicUnity.Lanes.OpusC15.col01_mul_zero
#print axioms LogicUnity.Lanes.OpusC15.hpath_core
#print axioms LogicUnity.Lanes.OpusC15.hpath_norm
#print axioms LogicUnity.Lanes.OpusC15.dim3_kindC_second
#print axioms LogicUnity.Lanes.OpusC15.dim3_kindA_second
#print axioms LogicUnity.Lanes.OpusC15.dim3_cell_A_C
#print axioms LogicUnity.Lanes.OpusC15.dim3_cell_eq0_C
#print axioms LogicUnity.Lanes.OpusC15.dim3_cell_eq0_A
#print axioms LogicUnity.Lanes.OpusC15.dim3_cell_A_A
#print axioms LogicUnity.Lanes.OpusC15.dim3_cell_B0_C
#print axioms LogicUnity.Lanes.OpusC15.dim3_cell_B0_A
