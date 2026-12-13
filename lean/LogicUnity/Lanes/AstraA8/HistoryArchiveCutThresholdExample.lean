import LogicUnity.Lanes.AstraA8.HistoryArchiveCutThreshold
import LogicUnity.Lanes.AstraA8.HistoryArchiveMassGuardExample

namespace LogicUnity.Lanes.AstraA8.Transform.History.Sparse.PacketExample

open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA2
open LogicUnity.CrossRepo RawBLPWellFormed RawOrderedCopy RawMacroLeaves RawAffineTransient

def twoArchiveOwners : Pat := swapPrefix++[nodeRow 4 8,nodeRow 4 9,nodeRow 0 10]

/-- The threshold is set by the *last row* containing
the dormant name, and not by the name's address *4*.
The upper edge is exclusive and a role equal to the
new head never blocks. -/
theorem last_dormant_owner_sets_exact_cut :
    Unbounded.dormantBadOwners swapSaved {3} 7 5 11 twoArchiveOwners=[8,9] ∧
    Unbounded.leastQuietArchiveCut swapSaved {3} 7 5 11 twoArchiveOwners=10 ∧
    Unbounded.leastQuietArchiveCut swapSaved {3} 7 5 9 twoArchiveOwners=9 ∧
    Unbounded.leastQuietArchiveCut swapSaved {3} 7 5 8 twoArchiveOwners=1 ∧
    Unbounded.leastQuietArchiveCut swapSaved {3} 7 4 11 twoArchiveOwners=1 :=
  ⟨by decide,by decide,by decide,by decide,by decide⟩

#print axioms last_dormant_owner_sets_exact_cut
end LogicUnity.Lanes.AstraA8.Transform.History.Sparse.PacketExample
