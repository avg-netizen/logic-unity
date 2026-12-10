import LogicUnity.Lanes.OpusC3.Restrict
import LogicUnity.TrackC.ProofsTriangular4

/-!
# LogicUnity.Lanes.OpusC3.Residual

What remains of upper triangular dimension `≤ 4` after this lane:
`triangular_dim4_residual` — a strict rule forces a live (after `normMarkers`) state with
`f_i ≠ t_i` which is of kind (B) or has a second live intermediate state beside it.
(Combines `TrackC.triangular_dim4_dead_unequal` with `kindAC_not_alone`.)
-/

namespace LogicUnity.Lanes.OpusC3

open LogicUnity.TrackC LogicUnity.Lanes.OpusC

theorem triangular_dim4_residual {d : ℕ} (hd : d ≤ 4) (I : MatrixInterp d)
    (hT : I.IsUpperTriangular) (h00 : ∀ σ, 1 ≤ I.mat σ 0 0) (hw : I.WeaklyOrients)
    {r : Rule} (hs : I.StrictlyOrients r) :
    ∃ i : Fin (d + 1), I.mat .f i i ≠ I.mat .t i i ∧
      Reach (normMarkers I) i ∧ CoReach (normMarkers I) i ∧
      ((I.mat .t i i = 0 ∧ I.mat .d1 i i = 0 ∧ I.mat .d2 i i = 0) ∨
        ∃ m : Fin (d + 1), m ≠ 0 ∧ m ≠ i ∧ m ≠ Fin.last d ∧
          Reach (normMarkers I) m ∧ CoReach (normMarkers I) m) := by
  by_contra hno
  refine triangular_dim4_dead_unequal hd I hT h00 hw ?_ r hs
  intro i hti
  by_contra hlive
  push Not at hlive
  have hne : I.mat .f i i ≠ I.mat .t i i := fun h => hti h.symm
  apply hno
  refine ⟨i, hne, hlive.1, hlive.2, ?_⟩
  rcases unequal_diag_cases I hT hw i hne with hA | hB | hC
  · exact Or.inr (kindAC_not_alone I hT h00 hw i hne (Or.inl hA) hlive)
  · exact Or.inl hB
  · exact Or.inr (kindAC_not_alone I hT h00 hw i hne (Or.inr hC) hlive)

end LogicUnity.Lanes.OpusC3

#print axioms LogicUnity.Lanes.OpusC3.triangular_dim4_residual
