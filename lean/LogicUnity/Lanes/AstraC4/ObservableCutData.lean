import LogicUnity.Lanes.AstraC3.RankF
import LogicUnity.Lanes.AstraC3.RankT
import LogicUnity.Lanes.AstraC3.RankA
import LogicUnity.Lanes.AstraC3.RankB
import LogicUnity.Lanes.AstraC3.RankC

namespace LogicUnity.Lanes.AstraC4

open LogicUnity.TrackC LogicUnity.Lanes.AstraC2 LogicUnity.Lanes.AstraC3

/-- The verified rewrite paths supply three marked cuts for each of the five digits. -/
theorem observable_cut_data {d : ℕ} (I : MatrixInterp (d+1)) (hw : I.WeaklyOrients)
    (h00 : ∀ a, 1 ≤ I.mat a 0 0) {r} (hs : I.StrictlyOrients r) (s : Sym)
    (hd : IsDigit s) : Nonempty (ObservableCutData I s) := by
  cases s with
  | f => exact observable_cuts_f I hw h00 hs
  | t => exact observable_cuts_t I hw h00 hs
  | d0 => exact observable_cuts_d0 I hw h00 hs
  | d1 => exact observable_cuts_d1 I hw h00 hs
  | d2 => exact observable_cuts_d2 I hw h00 hs
  | lmark | rmark => exact hd.elim

end LogicUnity.Lanes.AstraC4
