import LogicUnity.Lanes.AstraC3.Result

namespace LogicUnity.Lanes.AstraC3
open LogicUnity.TrackC

example : NoStrict 4 ↔
    ∀ I : MatrixInterp 4, (∀ s, 1 ≤ I.mat s 0 0) → I.WeaklyOrients →
      remainingFamily I → ∀ r, ¬ I.StrictlyOrients r :=
  dim4_no_strict_iff_residual

end LogicUnity.Lanes.AstraC3

#print axioms LogicUnity.Lanes.AstraC3.dim4_no_strict_iff_residual
