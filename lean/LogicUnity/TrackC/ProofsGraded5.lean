import LogicUnity.TrackC.ProofsGraded
import LogicUnity.TrackC.ProofsTriangular4
import LogicUnity.Lanes.AstraC5.ProofsBitMoments5

/-!
# LogicUnity.TrackC.ProofsGraded5

Consequences of the degree-5 certificate (`Lanes.AstraC5.no_strict_of_bitDegree5`, lane
`lanes/astra/C-degree5`, reviewed) (C-R18):

* `graded_no_strict6` — every interpretation, of any dimension, with a grading with six
  levels has no strict rule;
* `triangular_dim5_dead_unequal` — upper triangular, dimension ≤ 5, every state where `f`
  and `t` differ on the diagonal dead after normalizing the markers ⇒ no strict rule.
-/

namespace LogicUnity.TrackC

open LogicUnity.Lanes.OpusC

theorem graded_no_strict6 {d : ℕ} (I : MatrixInterp d) (h : Fin (d + 1) → ℕ) (hb : ∀ i, h i ≤ 5)
    (hF : ∀ i j, I.mat .f i j ≠ 0 → h i ≤ h j)
    (hE : ∀ i j, I.mat .t i j ≠ I.mat .f i j → h i < h j)
    (h00 : ∀ σ, 1 ≤ I.mat σ 0 0) (hw : I.WeaklyOrients) : ∀ r : Rule, ¬ I.StrictlyOrients r :=
  LogicUnity.Lanes.AstraC5.no_strict_of_bitDegree5 I hw h00 (graded_bitDegree I h hb hF hE)

theorem triangular_dim5_dead_unequal {d : ℕ} (hd : d ≤ 5) (I : MatrixInterp d)
    (hT : I.IsUpperTriangular) (h00 : ∀ σ, 1 ≤ I.mat σ 0 0) (hw : I.WeaklyOrients)
    (hdead : ∀ i, I.mat .t i i ≠ I.mat .f i i →
      ¬ Reach (normMarkers I) i ∨ ¬ CoReach (normMarkers I) i) :
    ∀ r : Rule, ¬ I.StrictlyOrients r :=
  no_strict_of_dead_unequal'
    (fun J hJ h00' hw' hdiag =>
      LogicUnity.Lanes.AstraC5.triangular_equal_binary_diagonal hd J hJ hdiag h00' hw')
    I hT h00 hw hdead

end LogicUnity.TrackC

#print axioms LogicUnity.TrackC.graded_no_strict6
#print axioms LogicUnity.TrackC.triangular_dim5_dead_unequal
