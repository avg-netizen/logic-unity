import LogicUnity.Lanes.OpusC3.KindC
import LogicUnity.Lanes.OpusC3.KindACore
import LogicUnity.Lanes.OpusC.Diagonal

/-!
# LogicUnity.Lanes.OpusC3.KindA

**A state of kind (A) is dead, dimension 2.** In an upper triangular weakly orienting
interpretation of dimension 2 with first entries `≥ 1`, if the middle state has
`f₁ = 0₁ = 1₁ = 0` and `f₁ ≠ t₁` (kind (A) of `OpusC.unequal_diag_cases`; `2₁` free), then
after `normMarkers` it is not both reachable and co-reachable (`kindA_dim2_dead`).
Real-arithmetic core: `KindACore.kindA_core`.

`kindAC_dim2_dead` combines both kinds; `no_strict_dim2_of_kindB_dead` states the consequence
for strictness: in dimension 2 only live states of kind (B) can stand in the way of the
equal-diagonal reduction of `OpusC.no_strict_of_dead_unequal'`.
-/

namespace LogicUnity.Lanes.OpusC3

open LogicUnity.TrackC LogicUnity.Lanes.OpusC Matrix

set_option maxHeartbeats 4000000 in
theorem kindA_dim2_dead_of (J : MatrixInterp 2) (hT : J.IsUpperTriangular)
    (h00 : ∀ σ, 1 ≤ J.mat σ 0 0) (hw : J.WeaklyOrients)
    (zL : ∀ j, J.mat .lmark 1 j = 0) (zR : ∀ i, J.mat .rmark i 1 = 0)
    (kf : J.mat .f 1 1 = 0) (hne : J.mat .f 1 1 ≠ J.mat .t 1 1)
    (k0 : J.mat .d0 1 1 = 0) (k1 : J.mat .d1 1 1 = 0) :
    ¬ (Reach J 1 ∧ CoReach J 1) := by
  rintro ⟨hr, hc⟩
  have ht : 0 < J.mat .t 1 1 := by
    rcases (J.nonneg .t 1 1).lt_or_eq with h | h
    · exact h
    · exact absurd (kf.trans h) hne
  obtain ⟨af, at', a0, a1, a2⟩ := first_entries_one J (colZero_of_tri J hT) h00 hw
  have z10 := tri10 J hT
  have z20 := bot20 J
  have z21 := bot21 J
  have z22 := bot22 J
  have hA : 0 < J.mat .lmark 0 0 := lt_of_lt_of_le one_pos (h00 _)
  have hreach : 0 < J.mat .d0 0 1 + J.mat .d1 0 1 + J.mat .d2 0 1 + J.mat .f 0 1 +
      J.mat .t 0 1 + J.mat .lmark 0 1 := by
    obtain ⟨σ, hσ⟩ := reach_one_letter J hr
    have n0 := J.nonneg .d0 0 1
    have n1 := J.nonneg .d1 0 1
    have n2 := J.nonneg .d2 0 1
    have nf := J.nonneg .f 0 1
    have nt := J.nonneg .t 0 1
    have nl := J.nonneg .lmark 0 1
    cases σ
    case rmark => rw [zR 0] at hσ; exact absurd hσ (lt_irrefl _)
    all_goals linarith
  have hco : 0 < J.mat .d0 1 2 + J.mat .d1 1 2 + J.mat .d2 1 2 + J.mat .f 1 2 +
      J.mat .t 1 2 + J.mat .rmark 1 2 := by
    obtain ⟨σ, hσ⟩ := coReach_one_letter J hT hc
    have n0 := J.nonneg .d0 1 2
    have n1 := J.nonneg .d1 1 2
    have n2 := J.nonneg .d2 1 2
    have nf := J.nonneg .f 1 2
    have nt := J.nonneg .t 1 2
    have nr := J.nonneg .rmark 1 2
    cases σ
    case lmark => rw [zL 2] at hσ; exact absurd hσ (lt_irrefl _)
    all_goals linarith
  have x_d1 := hw .f0 0 1
  have x_d2 := hw .f1 0 1
  have x_d3 := hw .f2 0 1
  have x_d4 := hw .t0 0 1
  have x_d5 := hw .t1 0 1
  have x_d6 := hw .t2 0 1
  have x_e1 := hw .f0 1 2
  have x_e2 := hw .f1 1 2
  have x_e3 := hw .f2 1 2
  have x_e4 := hw .t0 1 2
  have x_e5 := hw .t1 1 2
  have x_e6 := hw .t2 1 2
  have x_z1 := hw .f0 0 2
  have x_z2 := hw .f1 0 2
  have x_z3 := hw .f2 0 2
  have x_z4 := hw .t0 0 2
  have x_z5 := hw .t1 0 2
  have x_z6 := hw .t2 0 2
  have x_l0a := hw .l0 0 1
  have x_l1c := hw .l1 0 2
  have x_fRb := hw .fR 1 2
  have x_tRb := hw .tR 1 2
  have x_tRc := hw .tR 0 2
  simp only [Rule.lhs, Rule.rhs, MatrixInterp.eval, Matrix.mul_one] at x_fRb
  simp only [Rule.lhs, Rule.rhs, MatrixInterp.eval, Matrix.mul_one, Matrix.mul_apply,
    sum3, z10, z20, z21, z22, af, at', a0, a1, a2, kf, k0, k1, zero_mul,
    mul_zero, add_zero, zero_add, one_mul, mul_one] at x_d1 x_d2 x_d3 x_d4 x_d5 x_d6 x_e1 x_e2 x_e3 x_e4 x_e5 x_e6 x_z1 x_z2 x_z3 x_z4 x_z5 x_z6 x_l0a x_l1c x_fRb x_tRb x_tRc
  exact kindA_core (J.mat .d0 0 1) (J.mat .d1 0 1) (J.mat .d2 0 1) (J.mat .f 0 1) (J.mat .t 0 1) (J.mat .lmark 0 1) (J.mat .d0 0 2) (J.mat .d1 0 2) (J.mat .d2 0 2) (J.mat .f 0 2) (J.mat .t 0 2) (J.mat .d0 1 2) (J.mat .d1 1 2) (J.mat .d2 1 2) (J.mat .f 1 2) (J.mat .t 1 2) (J.mat .rmark 1 2) (J.mat .t 1 1) (J.mat .d2 1 1) (J.mat .lmark 0 0)
    (J.nonneg _ _ _) (J.nonneg _ _ _) (J.nonneg _ _ _) (J.nonneg _ _ _) (J.nonneg _ _ _)
    (J.nonneg _ _ _) (J.nonneg _ _ _) (J.nonneg _ _ _) (J.nonneg _ _ _) (J.nonneg _ _ _)
    (J.nonneg _ _ _) (J.nonneg _ _ _) (J.nonneg _ _ _) ht (J.nonneg _ _ _) hA
    (by linarith only [x_d1]) (by linarith only [x_d2]) (by linarith only [x_d3]) (by linarith only [x_d4]) (by linarith only [x_d5]) (by linarith only [x_d6])
    (by linarith only [x_e1]) (by linarith only [x_e2]) (by linarith only [x_e3]) (by linarith only [x_e4]) (by linarith only [x_e5]) (by linarith only [x_e6])
    (by linarith only [x_z1]) (by linarith only [x_z2]) (by linarith only [x_z3]) (by linarith only [x_z4]) (by linarith only [x_z5]) (by linarith only [x_z6])
    (by linarith only [x_l0a]) (by linarith only [x_l1c]) (by linarith only [x_fRb]) (by linarith only [x_tRb]) (by linarith only [x_tRc])
    hreach hco

/-- **Kind (A) is dead in dimension 2.** -/
theorem kindA_dim2_dead (I : MatrixInterp 2) (hT : I.IsUpperTriangular)
    (h00 : ∀ σ, 1 ≤ I.mat σ 0 0) (hw : I.WeaklyOrients)
    (kf : I.mat .f 1 1 = 0) (hne : I.mat .f 1 1 ≠ I.mat .t 1 1)
    (k0 : I.mat .d0 1 1 = 0) (k1 : I.mat .d1 1 1 = 0) :
    ¬ (Reach (normMarkers I) 1 ∧ CoReach (normMarkers I) 1) := by
  have e : ∀ σ : Sym, σ ≠ .lmark ∧ σ ≠ .rmark → (normMarkers I).mat σ = I.mat σ :=
    fun σ hσ => normMarkers_digit I σ hσ
  have ef := e .f (by simp)
  have et := e .t (by simp)
  have e0 := e .d0 (by simp)
  have e1 := e .d1 (by simp)
  refine kindA_dim2_dead_of (normMarkers I) (normMarkers_triangular I hT) (normMarkers_first I h00)
    (normMarkers_weak I hw) (normMarkers_row1 I) (normMarkers_col1 I) ?_ ?_ ?_ ?_
  · rw [ef]; exact kf
  · rw [ef, et]; exact hne
  · rw [e0]; exact k0
  · rw [e1]; exact k1

/-- **Kinds (A) and (C) are dead in dimension 2**: in an upper triangular weakly orienting
interpretation of dimension 2 with first entries `≥ 1`, if the middle state has
`f₁ ≠ t₁` and is live after `normMarkers`, it is of kind (B): `t₁ = 1₁ = 2₁ = 0`. -/
theorem live_unequal_is_kindB_dim2 (I : MatrixInterp 2) (hT : I.IsUpperTriangular)
    (h00 : ∀ σ, 1 ≤ I.mat σ 0 0) (hw : I.WeaklyOrients) (hne : I.mat .f 1 1 ≠ I.mat .t 1 1)
    (hlive : Reach (normMarkers I) 1 ∧ CoReach (normMarkers I) 1) :
    I.mat .t 1 1 = 0 ∧ I.mat .d1 1 1 = 0 ∧ I.mat .d2 1 1 = 0 := by
  rcases unequal_diag_cases I hT hw 1 hne with hA | hB | hC
  · exact absurd hlive (kindA_dim2_dead I hT h00 hw hA.1 hne hA.2.1 hA.2.2)
  · exact hB
  · exact absurd hlive (kindC_dim2_dead I hT h00 hw hC.1 hC.2.1 hne hC.2.2.1 hC.2.2.2.1 hC.2.2.2.2)

end LogicUnity.Lanes.OpusC3

#print axioms LogicUnity.Lanes.OpusC3.kindA_dim2_dead_of
#print axioms LogicUnity.Lanes.OpusC3.kindA_dim2_dead
#print axioms LogicUnity.Lanes.OpusC3.live_unequal_is_kindB_dim2
