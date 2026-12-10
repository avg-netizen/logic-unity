import LogicUnity.Lanes.OpusC8.Row0b

/-!
# LogicUnity.Lanes.OpusC14.L0General

Lane `lanes/opus/C-l0cert`: the `d = 2` chain of `L0Dim2` in every dimension, as a reduction.

* `l0_of_rest` — top intermediate state `m` of kind (B) (`t(m,m) = 1(m,m) = 2(m,m) = 0`),
  `◁(0,m) > 0`. If every other row `k ≠ m` satisfies
  `◁(0,k)·2(k,last) ≤ ◁(0,k)·(f·t)(k,last)`, then `0(m,last) + 0(m,m)·t(m,last) ≤ t(m,last)`;
  in particular `0(m,last) ≤ t(m,last)` and the `l0` row-0 condition holds (`l0_row0_of_rest`).
  Rule `l2` at `(0,last)` isolates the `k = m` term; rows `f1`, `t0`, `t1` at `(m,last)` finish.
* `d2_le_t_last_of_row0` — `t(0,j) ≤ 2(0,j)` for all `j ≠ last` gives `2(0,last) ≤ t(0,last)`
  (rule `tR`).
* `l0_row0_of_tt2` — hence LU-C-row0-l0 follows from the row-0 comparison `t(0,·) ≤ 2(0,·)`
  plus the middle-row condition for `0 < k < m` (vacuous in `d = 2`).
-/

namespace LogicUnity.Lanes.OpusC14

open LogicUnity.TrackC LogicUnity.Lanes.OpusC4 LogicUnity.Lanes.OpusC6 Matrix

variable {d : ℕ}

theorem l0_of_rest (I : MatrixInterp d) (hT : I.IsUpperTriangular) (hw : I.WeaklyOrients)
    (m : Fin (d + 1)) (hml : m ≠ Fin.last d)
    (htop : ∀ b : Fin (d + 1), m < b → b = Fin.last d)
    (ht : I.mat .t m m = 0) (h1 : I.mat .d1 m m = 0) (h2 : I.mat .d2 m m = 0)
    (hC : 0 < I.mat .lmark 0 m)
    (hrest : ∀ k, k ≠ m → I.mat .lmark 0 k * I.mat .d2 k (Fin.last d) ≤
      I.mat .lmark 0 k * (I.mat .f * I.mat .t) k (Fin.last d)) :
    I.mat .d0 m (Fin.last d) + I.mat .d0 m m * I.mat .t m (Fin.last d) ≤
      I.mat .t m (Fin.last d) := by
  have hl2 := hw .l2 0 (Fin.last d)
  simp only [Rule.lhs, Rule.rhs, MatrixInterp.eval, Matrix.mul_one] at hl2
  rw [Matrix.mul_apply, Matrix.mul_apply, ← Finset.add_sum_erase _ _ (Finset.mem_univ m),
    ← Finset.add_sum_erase _ _ (Finset.mem_univ m)] at hl2
  have hsum : ∑ k ∈ Finset.univ.erase m, I.mat .lmark 0 k * I.mat .d2 k (Fin.last d) ≤
      ∑ k ∈ Finset.univ.erase m, I.mat .lmark 0 k * (I.mat .f * I.mat .t) k (Fin.last d) :=
    Finset.sum_le_sum fun k hk => hrest k (Finset.ne_of_mem_erase hk)
  have hm : I.mat .lmark 0 m * (I.mat .f * I.mat .t) m (Fin.last d) ≤
      I.mat .lmark 0 m * I.mat .d2 m (Fin.last d) := by linarith
  have hft : (I.mat .f * I.mat .t) m (Fin.last d) =
      I.mat .f m m * I.mat .t m (Fin.last d) + I.mat .f m (Fin.last d) := by
    have := LogicUnity.Lanes.OpusC8.row_m_pair I hT m hml htop .f .t
    simpa [MatrixInterp.eval] using this
  rw [hft] at hm
  have key := le_of_mul_le_mul_left hm hC
  have he1 := LogicUnity.Lanes.OpusC8.kindB_et_ge_e1 I hT hw m hml htop ht h1
  have he2 := LogicUnity.Lanes.OpusC8.kindB_et_ge_e2 I hT hw m hml htop ht h2
  have hf1 := hw .f1 m (Fin.last d)
  simp only [Rule.lhs, Rule.rhs] at hf1
  rw [LogicUnity.Lanes.OpusC8.row_m_pair I hT m hml htop,
    LogicUnity.Lanes.OpusC8.row_m_pair I hT m hml htop] at hf1
  have hsf := I.nonneg .f m m
  have hse : I.mat .f m m * I.mat .d1 m (Fin.last d) ≤ I.mat .f m m * I.mat .t m (Fin.last d) :=
    mul_le_mul_of_nonneg_left he1 hsf
  linarith

theorem l0_row0_of_rest (I : MatrixInterp d) (hT : I.IsUpperTriangular) (hw : I.WeaklyOrients)
    (m : Fin (d + 1)) (hm0 : m ≠ 0) (hml : m ≠ Fin.last d)
    (htop : ∀ b : Fin (d + 1), m < b → b = Fin.last d)
    (ht : I.mat .t m m = 0) (h1 : I.mat .d1 m m = 0) (h2 : I.mat .d2 m m = 0)
    (hC : 0 < I.mat .lmark 0 m)
    (hrest : ∀ k, k ≠ m → I.mat .lmark 0 k * I.mat .d2 k (Fin.last d) ≤
      I.mat .lmark 0 k * (I.mat .f * I.mat .t) k (Fin.last d)) :
    throughTop I m hml Rule.l0.lhs 0 ≤ throughTop I m hml Rule.l0.rhs 0 := by
  have h := l0_of_rest I hT hw m hml htop ht h1 h2 hC hrest
  have := mul_nonneg (I.nonneg .d0 m m) (I.nonneg .t m (Fin.last d))
  exact LogicUnity.Lanes.OpusC8.l0_row0_of_le I m hm0 hml (by linarith)

/-- Row 0 of `t` below row 0 of `2` (off the last column) gives `2(0,last) ≤ t(0,last)`
(rule `tR` at `(0,last)`). -/
theorem d2_le_t_last_of_row0 (I : MatrixInterp d) (hw : I.WeaklyOrients)
    (htt : ∀ j, j ≠ Fin.last d → I.mat .t 0 j ≤ I.mat .d2 0 j) :
    I.mat .d2 0 (Fin.last d) ≤ I.mat .t 0 (Fin.last d) := by
  have h := hw .tR 0 (Fin.last d)
  simp only [Rule.lhs, Rule.rhs, MatrixInterp.eval, Matrix.mul_one] at h
  rw [Matrix.mul_apply, Matrix.mul_apply,
    ← Finset.add_sum_erase _ _ (Finset.mem_univ (Fin.last d)),
    ← Finset.add_sum_erase _ _ (Finset.mem_univ (Fin.last d))] at h
  have hLL : I.mat .rmark (Fin.last d) (Fin.last d) = 1 := by
    rw [I.bottom_row]; simp
  rw [hLL, mul_one, mul_one] at h
  have hsum : ∑ j ∈ Finset.univ.erase (Fin.last d), I.mat .t 0 j * I.mat .rmark j (Fin.last d) ≤
      ∑ j ∈ Finset.univ.erase (Fin.last d), I.mat .d2 0 j * I.mat .rmark j (Fin.last d) :=
    Finset.sum_le_sum fun j hj =>
      mul_le_mul_of_nonneg_right (htt j (Finset.ne_of_mem_erase hj)) (I.nonneg _ _ _)
  linarith

/-- **Reduction of LU-C-row0-l0 to row-0 comparisons.** Kind (B) top state `m`, `◁(0,m) > 0`,
`f(0,0) ≥ 1`. If `t(0,j) ≤ 2(0,j)` for every `j ≠ last` (the LU-C-row0-tt2 shape) and every
middle row `0 < k < m` satisfies `◁(0,k)·2(k,last) ≤ ◁(0,k)·(f·t)(k,last)`, then
`0(m,last) ≤ t(m,last)` and the `l0` row-0 condition holds. -/
theorem l0_row0_of_tt2 (I : MatrixInterp d) (hT : I.IsUpperTriangular) (hw : I.WeaklyOrients)
    (m : Fin (d + 1)) (hm0 : m ≠ 0) (hml : m ≠ Fin.last d)
    (htop : ∀ b : Fin (d + 1), m < b → b = Fin.last d)
    (ht : I.mat .t m m = 0) (h1 : I.mat .d1 m m = 0) (h2 : I.mat .d2 m m = 0)
    (hC : 0 < I.mat .lmark 0 m) (hF0 : 1 ≤ I.mat .f 0 0)
    (htt : ∀ j, j ≠ Fin.last d → I.mat .t 0 j ≤ I.mat .d2 0 j)
    (hmid : ∀ k, k ≠ 0 → k ≠ m → k ≠ Fin.last d →
      I.mat .lmark 0 k * I.mat .d2 k (Fin.last d) ≤
        I.mat .lmark 0 k * (I.mat .f * I.mat .t) k (Fin.last d)) :
    I.mat .d0 m (Fin.last d) ≤ I.mat .t m (Fin.last d) ∧
      throughTop I m hml Rule.l0.lhs 0 ≤ throughTop I m hml Rule.l0.rhs 0 := by
  have hrest : ∀ k, k ≠ m → I.mat .lmark 0 k * I.mat .d2 k (Fin.last d) ≤
      I.mat .lmark 0 k * (I.mat .f * I.mat .t) k (Fin.last d) := by
    intro k hk
    by_cases hk0 : k = 0
    · subst hk0
      apply mul_le_mul_of_nonneg_left _ (I.nonneg _ _ _)
      have h0 := d2_le_t_last_of_row0 I hw htt
      have hft : I.mat .f 0 0 * I.mat .t 0 (Fin.last d) ≤
          (I.mat .f * I.mat .t) 0 (Fin.last d) := by
        rw [Matrix.mul_apply]
        exact Finset.single_le_sum (f := fun j => I.mat .f 0 j * I.mat .t j (Fin.last d))
          (fun j _ => mul_nonneg (I.nonneg _ _ _) (I.nonneg _ _ _)) (Finset.mem_univ 0)
      have := I.nonneg .t 0 (Fin.last d)
      nlinarith
    by_cases hkl : k = Fin.last d
    · subst hkl
      apply le_of_eq
      congr 1
      rw [Matrix.mul_apply]
      simp [I.bottom_row]
    exact hmid k hk0 hk hkl
  refine ⟨?_, l0_row0_of_rest I hT hw m hm0 hml htop ht h1 h2 hC hrest⟩
  have h := l0_of_rest I hT hw m hml htop ht h1 h2 hC hrest
  have := mul_nonneg (I.nonneg .d0 m m) (I.nonneg .t m (Fin.last d))
  linarith

end LogicUnity.Lanes.OpusC14

#print axioms LogicUnity.Lanes.OpusC14.l0_of_rest
#print axioms LogicUnity.Lanes.OpusC14.l0_row0_of_rest
#print axioms LogicUnity.Lanes.OpusC14.d2_le_t_last_of_row0
#print axioms LogicUnity.Lanes.OpusC14.l0_row0_of_tt2
