import LogicUnity.Lanes.AstraA8.HistoryPacketArchiveExample
import LogicUnity.Lanes.AstraA8.HistoryPacketReturn

namespace LogicUnity.Lanes.AstraA8.Transform.History.Sparse.PacketExample
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA2
open LogicUnity.CrossRepo RawBLPWellFormed RawOrderedCopy RawMacroLeaves RawAffineTransient
open LogicUnity.Lanes.AstraA8.Wide

def testedDonor : R := ([3,4,7,8,9],2)
def queried : Pat := (control false).take 7++[testedDonor]++(control false).drop 8
def nextPrefix : Pat := queried++built.take 2
def ordinary : Pat := nextPrefix++(spanRows nextPrefix returning).map (mapRow (act returning))

/-- Even a queried, used, and non-preserved root need not open a
gap. The full archive check is stronger than the completion condition. -/
theorem queried_seam_failure_is_quiet :
    Valid (queried++[caller]) ∧ Valid (nextPrefix++[returning]) ∧ Stable nextPrefix ∧
    Raw.case (queried++[caller])=.M ∧
    M (queried++[caller])=some (nextPrefix++[returning]) ∧
    Raw.case (nextPrefix++[returning])=.M ∧
    testedDonor∈spanRows nextPrefix returning ∧ suitable testedDonor.1=true ∧
    gapHi testedDonor=7 ∧ 7∈inputs returning ∧
    predecessor nextPrefix (act returning 7)=12 ∧
    act returning (predecessor nextPrefix 7)=10 ∧
    act returning (gapLo testedDonor)=12 ∧
    copied (nextPrefix++[returning])=some ordinary ∧
    M (nextPrefix++[returning])=some ordinary := by
  have v : Valid (queried++[caller]) := valid_iff_syntax.mpr (by decide)
  have w : Valid (nextPrefix++[returning]) := valid_iff_syntax.mpr (by decide)
  have e : M (queried++[caller])=some (nextPrefix++[returning]) := by decide
  have stable := RawStableFrontier.stable_prefix w (RawStableSweep.M_stabilizes v e) (List.prefix_append ..)
  exact ⟨v,w,stable,by decide,e,by decide,by decide,by decide,by decide,by decide,by decide,by decide,
    by decide,by decide,by decide⟩

#print axioms queried_seam_failure_is_quiet
end LogicUnity.Lanes.AstraA8.Transform.History.Sparse.PacketExample
