import LogicUnity.TrackC.ProofsBitMoments4
import LogicUnity.Lanes.OpusC.Normalize

/-!
# LogicUnity.TrackC.ProofsTriangular4

Upper triangular interpretations of dimension at most 4 (C-R17): the degree-4 moment
certificate (`Moments4.triangular_equal_binary_diagonal`) combined with the reduction of
the Opus lane `lanes/opus/C-diagonal` (`Lanes.OpusC.no_strict_of_dead_unequal'`): states
where `f` and `t` have different diagonal entries are harmless when, after normalizing the
markers, they cannot be both entered from the first state and left to the last.
-/

namespace LogicUnity.TrackC

open LogicUnity.Lanes.OpusC

theorem triangular_dim4_dead_unequal {d : ℕ} (hd : d ≤ 4) (I : MatrixInterp d)
    (hT : I.IsUpperTriangular) (h00 : ∀ σ, 1 ≤ I.mat σ 0 0) (hw : I.WeaklyOrients)
    (hdead : ∀ i, I.mat .t i i ≠ I.mat .f i i →
      ¬ Reach (normMarkers I) i ∨ ¬ CoReach (normMarkers I) i) :
    ∀ r : Rule, ¬ I.StrictlyOrients r :=
  no_strict_of_dead_unequal'
    (fun J hJ h00' hw' hdiag => Moments4.triangular_equal_binary_diagonal hd J hJ hdiag h00' hw')
    I hT h00 hw hdead

end LogicUnity.TrackC

#print axioms LogicUnity.TrackC.triangular_dim4_dead_unequal
