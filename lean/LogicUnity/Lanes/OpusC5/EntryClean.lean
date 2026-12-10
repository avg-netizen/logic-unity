import LogicUnity.Lanes.OpusC5.Companion

/-!
# LogicUnity.Lanes.OpusC5.EntryClean

The entry-side theorems of `Edge.lean` under the weaker side condition `EntryClean`: every state
`m` strictly between `0` and `i` is either not reachable or has no direct edge into `i`
(`σ(m, i) = 0` for every letter). With `ExitClean` (`Companion.lean`) this makes the edge
arguments modular: a lemma excluding direct edges between a kind-(A)/(C) state and a live
companion of a given kind turns the companion into a harmless one for that side.

* `kindC_entry_dead'`, `kindA_entry_dead'`.
* `kindA_kindC_no_edge` — a kind-(A) state `m` with `2_m > 0` has no direct edge into a
  kind-(C) state `i = m + 1`.
* `dim3_kindA_kindC_second` — dimension 3: state 1 of kind (A) with `2_1 > 0`, state 2 of kind
  (C) with `f_2 > 1` or `t_2 > 1`: state 2 is not reachable.
-/

namespace LogicUnity.Lanes.OpusC5

open LogicUnity.TrackC LogicUnity.Lanes.OpusC LogicUnity.Lanes.OpusC3

variable {d : ℕ}

def EntryClean (J : MatrixInterp d) (i : Fin (d + 1)) : Prop :=
  ∀ m : Fin (d + 1), 0 < m → m < i → (∀ σ, J.mat σ m i = 0) ∨ ¬ Reach J m

theorem entry_mul' (J : MatrixInterp d) (hT : J.IsUpperTriangular) (i : Fin (d + 1))
    (hi0 : i ≠ 0) (hmid : EntryClean J i) (x y : Sym) :
    (J.mat x * J.mat y) 0 i = J.mat x 0 0 * J.mat y 0 i + J.mat x 0 i * J.mat y i i := by
  rw [Matrix.mul_apply, Fintype.sum_eq_add 0 i (Ne.symm hi0)]
  intro m ⟨hm0, hmi⟩
  rcases lt_or_gt_of_ne hmi with h | h
  · rcases hmid m (Fin.pos_iff_ne_zero.mpr hm0) h with hz | hm
    · rw [hz y, mul_zero]
    · rw [mat_eq_zero_of_reach J (reach_zero J) hm x, zero_mul]
  · rw [hT y m i h, mul_zero]

theorem reach_letter' (J : MatrixInterp d) (hT : J.IsUpperTriangular) (i : Fin (d + 1))
    (hi0 : i ≠ 0) (hmid : EntryClean J i) (h : Reach J i) :
    ∃ σ, 0 < J.mat σ 0 i := by
  by_contra hc
  push Not at hc
  have hz : ∀ σ, J.mat σ 0 i = 0 := fun σ => le_antisymm (hc σ) (J.nonneg _ _ _)
  -- every word entry `(k, i)` with `0 < k < i` reachable vanishes, by induction on words
  have key : ∀ w, J.eval w 0 i = 0 ∧
      ∀ k : Fin (d + 1), 0 < k → k < i → Reach J k → J.eval w k i = 0 := by
    intro w
    induction w with
    | nil =>
      refine ⟨by simp [MatrixInterp.eval, Ne.symm hi0], ?_⟩
      intro k _ hk _
      simp [MatrixInterp.eval, Matrix.one_apply, hk.ne]
    | cons σ w ih =>
      obtain ⟨ih0, ihk⟩ := ih
      have gen : ∀ a : Fin (d + 1), (a = 0 ∨ (0 < a ∧ a < i ∧ Reach J a)) →
          (J.mat σ * J.eval w) a i = 0 := by
        intro a ha
        rw [Matrix.mul_apply]
        apply Finset.sum_eq_zero
        intro k _
        have hareach : Reach J a := by
          rcases ha with rfl | ⟨_, _, hr⟩
          · exact reach_zero J
          · exact hr
        by_cases hka : k < a
        · rw [hT σ a k hka, zero_mul]
        have hak : a ≤ k := not_lt.1 hka
        by_cases hki : k = i
        · subst hki
          rcases ha with rfl | ⟨ha0, hai, _⟩
          · rw [hz, zero_mul]
          · rcases hmid a ha0 hai with hz' | hm
            · rw [hz' σ, zero_mul]
            · exact absurd hareach hm
        rcases lt_or_gt_of_ne hki with h' | h'
        · by_cases hk0 : k = 0
          · subst hk0; rw [ih0, mul_zero]
          by_cases hkr : Reach J k
          · rw [ihk k (Fin.pos_iff_ne_zero.mpr hk0) h' hkr, mul_zero]
          · rw [mat_eq_zero_of_reach J hareach hkr σ, zero_mul]
        · rw [MatrixInterp.eval_upper J hT w k i h', mul_zero]
      exact ⟨gen 0 (Or.inl rfl), fun k hk0 hki hkr => gen k (Or.inr ⟨hk0, hki, hkr⟩)⟩
  obtain ⟨w, hw⟩ := h
  rw [(key w).1] at hw
  exact lt_irrefl _ hw

set_option maxHeartbeats 1000000 in
theorem kindC_entry_dead' (J : MatrixInterp d) (hT : J.IsUpperTriangular)
    (h00 : ∀ σ, 1 ≤ J.mat σ 0 0) (hw : J.WeaklyOrients) (i : Fin (d + 1)) (hi0 : i ≠ 0)
    (hmid : EntryClean J i)
    (zR : J.mat .rmark 0 i = 0)
    (het : 0 < J.mat .t i i)
    (k0 : J.mat .d0 i i = 0) (k1 : J.mat .d1 i i = 0) (k2 : J.mat .d2 i i = 0)
    (hbig : 1 < J.mat .f i i ∨ 1 < J.mat .t i i) :
    ¬ Reach J i := by
  intro hr
  obtain ⟨af, at', a0, a1, a2⟩ := first_entries_one J (colZero_of_tri J hT) h00 hw
  have hA : 0 < J.mat .lmark 0 0 := lt_of_lt_of_le one_pos (h00 _)
  have hreach : 0 < J.mat .d0 0 i + J.mat .d1 0 i + J.mat .d2 0 i + J.mat .f 0 i +
      J.mat .t 0 i + J.mat .lmark 0 i := by
    obtain ⟨σ, hσ⟩ := reach_letter' J hT i hi0 hmid hr
    have n0 := J.nonneg .d0 0 i
    have n1 := J.nonneg .d1 0 i
    have n2 := J.nonneg .d2 0 i
    have nf := J.nonneg .f 0 i
    have nt := J.nonneg .t 0 i
    have nl := J.nonneg .lmark 0 i
    cases σ
    case rmark => rw [zR] at hσ; exact absurd hσ (lt_irrefl _)
    all_goals linarith
  have em := entry_mul' J hT i hi0 hmid
  have x1 := hw .f0 0 i
  have x2 := hw .f1 0 i
  have x3 := hw .f2 0 i
  have x4 := hw .t0 0 i
  have x5 := hw .t1 0 i
  have x6 := hw .t2 0 i
  have xl := hw .l0 0 i
  simp only [Rule.lhs, Rule.rhs, MatrixInterp.eval, Matrix.mul_one, em] at x1 x2 x3 x4 x5 x6 xl
  simp only [af, at', a0, a1, a2, k0, k1, k2, one_mul, mul_zero, add_zero] at x1 x2 x3 x4 x5 x6 xl
  exact kindC_entry_core (J.mat .d0 0 i) (J.mat .d1 0 i) (J.mat .d2 0 i) (J.mat .f 0 i)
    (J.mat .t 0 i) (J.mat .lmark 0 i) (J.mat .f i i) (J.mat .t i i) (J.mat .lmark 0 0)
    (J.nonneg _ _ _) (J.nonneg _ _ _) (J.nonneg _ _ _) (J.nonneg _ _ _) (J.nonneg _ _ _)
    (J.nonneg _ _ _) (J.nonneg _ _ _) het hA hbig
    (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
    (by linarith) hreach

set_option maxHeartbeats 1000000 in
theorem kindA_entry_dead' (J : MatrixInterp d) (hT : J.IsUpperTriangular)
    (h00 : ∀ σ, 1 ≤ J.mat σ 0 0) (hw : J.WeaklyOrients) (i : Fin (d + 1)) (hi0 : i ≠ 0)
    (hmid : EntryClean J i)
    (zR : J.mat .rmark 0 i = 0)
    (kf : J.mat .f i i = 0) (k0 : J.mat .d0 i i = 0) (k1 : J.mat .d1 i i = 0)
    (het : 1 < J.mat .t i i) :
    ¬ Reach J i := by
  intro hr
  obtain ⟨af, at', a0, a1, a2⟩ := first_entries_one J (colZero_of_tri J hT) h00 hw
  have hA : 0 < J.mat .lmark 0 0 := lt_of_lt_of_le one_pos (h00 _)
  have hreach : 0 < J.mat .d0 0 i + J.mat .d1 0 i + J.mat .d2 0 i + J.mat .f 0 i +
      J.mat .t 0 i + J.mat .lmark 0 i := by
    obtain ⟨σ, hσ⟩ := reach_letter' J hT i hi0 hmid hr
    have n0 := J.nonneg .d0 0 i
    have n1 := J.nonneg .d1 0 i
    have n2 := J.nonneg .d2 0 i
    have nf := J.nonneg .f 0 i
    have nt := J.nonneg .t 0 i
    have nl := J.nonneg .lmark 0 i
    cases σ
    case rmark => rw [zR] at hσ; exact absurd hσ (lt_irrefl _)
    all_goals linarith
  have em := entry_mul' J hT i hi0 hmid
  have x1 := hw .f0 0 i
  have x2 := hw .f1 0 i
  have x4 := hw .t0 0 i
  have x6 := hw .t2 0 i
  have xl := hw .l0 0 i
  simp only [Rule.lhs, Rule.rhs, MatrixInterp.eval, Matrix.mul_one, em] at x1 x2 x4 x6 xl
  simp only [af, at', a0, a1, a2, kf, k0, k1, one_mul, mul_zero, add_zero] at x1 x2 x4 x6 xl
  exact kindA_entry_core (J.mat .d0 0 i) (J.mat .d1 0 i) (J.mat .d2 0 i) (J.mat .f 0 i)
    (J.mat .t 0 i) (J.mat .lmark 0 i) (J.mat .t i i) (J.mat .d2 i i) (J.mat .lmark 0 0)
    (J.nonneg _ _ _) (J.nonneg _ _ _) (J.nonneg _ _ _) (J.nonneg _ _ _) (J.nonneg _ _ _)
    (J.nonneg _ _ _) (J.nonneg _ _ _) het hA
    (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) hreach

set_option maxHeartbeats 1000000 in
/-- **No direct edge from a kind-(A) state with `2_m > 0` into a kind-(C) state just after it.** -/
theorem kindA_kindC_no_edge (J : MatrixInterp d) (hT : J.IsUpperTriangular)
    (hw : J.WeaklyOrients) (m i : Fin (d + 1)) (hm : i.val = m.val + 1)
    (kf : J.mat .f m m = 0) (k0 : J.mat .d0 m m = 0) (k1 : J.mat .d1 m m = 0)
    (hz : 0 < J.mat .d2 m m)
    (cf : 0 < J.mat .f i i) (ct : 0 < J.mat .t i i)
    (c0 : J.mat .d0 i i = 0) (c1 : J.mat .d1 i i = 0) (c2 : J.mat .d2 i i = 0) :
    J.mat .d0 m i = 0 ∧ J.mat .d1 m i = 0 ∧ J.mat .d2 m i = 0 ∧ J.mat .f m i = 0 ∧
      J.mat .t m i = 0 := by
  have am := adj_mul J hT m i hm
  have x1 := hw .f0 m i
  have x3 := hw .f2 m i
  have x5 := hw .t1 m i
  have x6 := hw .t2 m i
  simp only [Rule.lhs, Rule.rhs, MatrixInterp.eval, Matrix.mul_one, am] at x1 x3 x5 x6
  simp only [kf, k0, k1, c0, c1, c2, zero_mul, mul_zero, zero_add, add_zero] at x1 x3 x5 x6
  have n0 := J.nonneg .d0 m i
  have n1 := J.nonneg .d1 m i
  have n2 := J.nonneg .d2 m i
  have nf := J.nonneg .f m i
  have nt := J.nonneg .t m i
  have ntm := J.nonneg .t m m
  have e0 : J.mat .d0 m i = 0 := by nlinarith
  have e1 : J.mat .d1 m i = 0 := by nlinarith
  rw [e1, mul_zero] at x5
  have e2 : J.mat .d2 m i = 0 := by nlinarith
  have ef : J.mat .f m i = 0 := by nlinarith
  rw [e2, mul_zero] at x6
  have et : J.mat .t m i = 0 := by nlinarith
  exact ⟨e0, e1, e2, ef, et⟩

/-- **Dimension 3: a kind-(C) state 2 with `f_2 > 1` or `t_2 > 1` after a kind-(A) state 1 with
`2_1 > 0` is not reachable** (whether or not state 1 is live). -/
theorem dim3_kindA_kindC_second (I : MatrixInterp 3) (hT : I.IsUpperTriangular)
    (h00 : ∀ σ, 1 ≤ I.mat σ 0 0) (hw : I.WeaklyOrients)
    (kf : I.mat .f 1 1 = 0) (k0 : I.mat .d0 1 1 = 0) (k1 : I.mat .d1 1 1 = 0)
    (hz : 0 < I.mat .d2 1 1)
    (cf : 0 < I.mat .f 2 2) (ct : 0 < I.mat .t 2 2)
    (c0 : I.mat .d0 2 2 = 0) (c1 : I.mat .d1 2 2 = 0) (c2 : I.mat .d2 2 2 = 0)
    (hbig : 1 < I.mat .f 2 2 ∨ 1 < I.mat .t 2 2) :
    ¬ Reach (normMarkers I) 2 := by
  set J := normMarkers I with hJ
  have hTJ := normMarkers_triangular I hT
  have hwJ := normMarkers_weak I hw
  have ndJ : ∀ σ : Sym, σ ≠ .lmark ∧ σ ≠ .rmark → ∀ a b, J.mat σ a b = I.mat σ a b :=
    fun σ hσ a b => nd I σ hσ a b
  obtain ⟨e0, e1, e2, ef, et⟩ := kindA_kindC_no_edge J hTJ hwJ 1 2 rfl
    (by rw [ndJ .f (by decide)]; exact kf) (by rw [ndJ .d0 (by decide)]; exact k0)
    (by rw [ndJ .d1 (by decide)]; exact k1) (by rw [ndJ .d2 (by decide)]; exact hz)
    (by rw [ndJ .f (by decide)]; exact cf) (by rw [ndJ .t (by decide)]; exact ct)
    (by rw [ndJ .d0 (by decide)]; exact c0) (by rw [ndJ .d1 (by decide)]; exact c1)
    (by rw [ndJ .d2 (by decide)]; exact c2)
  have h10 : (1 : Fin 4) ≠ 0 := by decide
  have h1l : (1 : Fin 4) ≠ Fin.last 3 := by decide
  have h2l : (2 : Fin 4) ≠ Fin.last 3 := by decide
  have h20 : (2 : Fin 4) ≠ 0 := by decide
  apply kindC_entry_dead' J hTJ (normMarkers_first I h00) hwJ 2 h20
  · intro m h1 h2
    have hm1 : m = 1 := by
      rw [Fin.lt_def] at h1 h2
      simp at h1 h2
      ext; simp; omega
    subst hm1
    left
    intro σ
    cases σ
    · exact e0
    · exact e1
    · exact e2
    · exact ef
    · exact et
    · exact norm_lmark_row I 1 h10 h1l 2
    · exact norm_rmark_col I 2 h20 h2l 1
  · exact norm_rmark_col I 2 h20 h2l 0
  · rw [ndJ .t (by decide)]; exact ct
  · rw [ndJ .d0 (by decide)]; exact c0
  · rw [ndJ .d1 (by decide)]; exact c1
  · rw [ndJ .d2 (by decide)]; exact c2
  · rw [ndJ .f (by decide), ndJ .t (by decide)]; exact hbig

end LogicUnity.Lanes.OpusC5

#print axioms LogicUnity.Lanes.OpusC5.reach_letter'
#print axioms LogicUnity.Lanes.OpusC5.kindC_entry_dead'
#print axioms LogicUnity.Lanes.OpusC5.kindA_entry_dead'
#print axioms LogicUnity.Lanes.OpusC5.kindA_kindC_no_edge
#print axioms LogicUnity.Lanes.OpusC5.dim3_kindA_kindC_second
