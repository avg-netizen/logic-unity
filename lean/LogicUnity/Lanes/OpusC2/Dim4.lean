import LogicUnity.Lanes.OpusC2.KindB
import LogicUnity.Lanes.OpusC.Diagonal
import LogicUnity.TrackC.ProofsTriangular4

/-!
# LogicUnity.Lanes.OpusC2.Dim4

`TrackC.triangular_dim4_dead_unequal` with a weaker hypothesis: an unequal state may also be
live-looking a priori, provided it has `t_i = 0`, `f_i > 1`, and no state strictly between the
first state and it can be entered — `kindB_unreachable` shows it is then dead. (`t_i = 0`
with `f_i ≠ t_i` is kind (B) by `OpusC.unequal_diag_cases`.)
-/

namespace LogicUnity.Lanes.OpusC2

open LogicUnity.TrackC LogicUnity.Lanes.OpusC

/-- With `t_i = 0 ≠ f_i`, the state is of kind (B): `1_i = 2_i = 0`. -/
theorem kindB_of_t_zero {d : ℕ} (I : MatrixInterp d) (hT : I.IsUpperTriangular)
    (hw : I.WeaklyOrients) (i : Fin (d + 1)) (ht : I.mat .t i i = 0)
    (hf : 0 < I.mat .f i i) : I.mat .d1 i i = 0 ∧ I.mat .d2 i i = 0 := by
  have hne : I.mat .f i i ≠ I.mat .t i i := by rw [ht]; exact hf.ne'
  rcases unequal_diag_cases I hT hw i hne with h | h | h
  · exact absurd h.1 hf.ne'
  · exact ⟨h.2.1, h.2.2⟩
  · exact absurd ht h.2.1.ne'

/-- **Triangular dimension ≤ 4, extended.** Every state with `f_i ≠ t_i` is dead after
normalizing the markers, or has `t_i = 0`, `f_i > 1` and no enterable state strictly between
the first state and it. Then no rule is strict. -/
theorem triangular_dim4_kindB_first {d : ℕ} (hd : d ≤ 4) (I : MatrixInterp d)
    (hT : I.IsUpperTriangular) (h00 : ∀ σ, 1 ≤ I.mat σ 0 0) (hw : I.WeaklyOrients)
    (hcase : ∀ i, I.mat .t i i ≠ I.mat .f i i →
      (¬ Reach (normMarkers I) i ∨ ¬ CoReach (normMarkers I) i) ∨
      (I.mat .t i i = 0 ∧ 1 < I.mat .f i i ∧
        ∀ k : Fin (d + 1), 0 < k → k < i → ¬ Reach (normMarkers I) k)) :
    ∀ r : Rule, ¬ I.StrictlyOrients r := by
  apply triangular_dim4_dead_unequal hd I hT h00 hw
  intro i hi
  rcases hcase i hi with h | ⟨ht, hf, hbelow⟩
  · exact h
  · left
    obtain ⟨h1, h2⟩ := kindB_of_t_zero I hT hw i ht (by linarith)
    have hi0 : i ≠ 0 := by
      intro h; subst h
      obtain ⟨ef, et, -⟩ := triangular_first_entries_one I hT h00 hw
      rw [ht] at et; norm_num at et
    have hil : i ≠ Fin.last d := by
      intro h; subst h
      have := I.bottom_row .t (Fin.last d)
      rw [if_pos rfl] at this
      rw [ht] at this; norm_num at this
    exact kindB_unreachable I hT h00 hw i hi0 hil ht h1 h2 hf hbelow

end LogicUnity.Lanes.OpusC2

#print axioms LogicUnity.Lanes.OpusC2.kindB_of_t_zero
#print axioms LogicUnity.Lanes.OpusC2.triangular_dim4_kindB_first
