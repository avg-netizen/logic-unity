import LogicUnity.Lanes.AstraA8.HistoryFreshRelayReturn
import LogicUnity.Lanes.AstraA8.HistoryFreshExitRelayExample

namespace LogicUnity.Lanes.AstraA8.Transform.History.Sparse.PacketExample
open Relation LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA2
open LogicUnity.CrossRepo RawBLPWellFormed RawOrderedCopy RawMacroLeaves RawAffineTransient
open RawCallOrder RawTransientClosure LogicUnity.Lanes.AstraA8.Wide
set_option maxHeartbeats 1800000

def beforeRelay : Pat := [nodeRow 0 10,nodeRow 0 11]
def returnedRow : R := ([3,11,12,13],1)
def returnTape := relayTape++beforeRelay

/-- This is a genuine two-call head bounce 3 → 6 → 3,
not a uniformly decreasing two-step head measure.
The second return reads the old row at owner 9,
which was just beyond the first cut. -/
theorem literal_relay_returns_via_right_archive :
    M (relayTape++[relayOuter])=some (returnTape++[relayInner]) ∧
    M (returnTape++[relayInner])=some (returnTape++[returnedRow]) ∧
    History.needsTarget [6,5,3] relayTape relayOuter ∧
    History.needsTarget [10,9,6,5,4,3] returnTape relayInner ∧
    hd returnedRow=hd relayOuter ∧
    relayTail∈relayTape.drop (cutHi relayOuter-1) := by
  have v : Valid relayTape := valid_iff_syntax.mpr (by decide)
  have o : Valid (relayTape++[relayOuter]) := valid_iff_syntax.mpr (by decide)
  have p : Valid (relayTape++beforeRelay) := valid_iff_syntax.mpr (by decide)
  have t : Valid (relayTape++beforeRelay++[relayInner]) := valid_iff_syntax.mpr (by decide)
  have sub : beforeRelay⊆(spanRows relayTape relayOuter).map (mapRow (act relayOuter)) := by decide
  have loc := Worlds.relay_return_right_archive v o p t (by decide) (by decide) (by decide)
    (fits_of_copy o (by decide) (by decide)) sub (by decide) (by decide)
    (t:=relayTail) (by decide) (by decide)
  have nope : ¬ hd relayTail<hd relayOuter := by decide
  exact ⟨by decide,by decide,
    ⟨relayDonor,by decide,by decide,by decide,by decide⟩,
    ⟨relayTail,by decide,by decide,by decide,by decide⟩,
    by decide,loc.resolve_left nope⟩

#print axioms literal_relay_returns_via_right_archive
end LogicUnity.Lanes.AstraA8.Transform.History.Sparse.PacketExample
