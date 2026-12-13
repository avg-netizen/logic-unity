import LogicUnity.Lanes.AstraA8.HistoryUnboundedRewindMass
import LogicUnity.Lanes.AstraA8.HistoryFreshMovingReceiverStem

namespace LogicUnity.Lanes.AstraA8.Transform.History.Sparse.PacketExample
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA2
open LogicUnity.CrossRepo RawBLPWellFormed RawOrderedCopy RawMacroLeaves RawAffineTransient
open RawCallOrder RawTransientClosure LogicUnity.Lanes.AstraA8.Wide

def widerRewindDonor : R := ([3,4,5,6,7,8,9,10,11,12],4)
def widerRewindArchive : Pat :=
  base++Worlds.rootBuffer 2 8++[widerRewindDonor]++Worlds.rootBuffer 11 4
def widerRewindCaller : R := ([10,11,12,13,16,17],3)
def widerRewindChild : R := ([3,4,5,6,7,8,9,13,16,17],4)
def widerRewindReceipts : List ℕ := [13,11,10,9,8,7,6,5,4,3]

/-- Literal M geometry: a one-input caller rewinds
to an actual four-input row. The earlier fields
3,4,5,6 were all live before the cut. Live mass
drops from 8 to 4 anyway. No unranked caller is
claimed in this finite control. -/
theorem actual_wide_rewind_regrows_arity_but_spends_mass :
    Unbounded.Tape (widerRewindArchive++[widerRewindCaller]) ∧
    rawStep (widerRewindArchive++[widerRewindCaller]) 0=some (widerRewindArchive++[widerRewindChild]) ∧
    arity widerRewindCaller=1 ∧ arity widerRewindChild=4 ∧
    Unbounded.liveLowerReceipts widerRewindReceipts widerRewindArchive widerRewindCaller={3,4,5,6,7,8,9} ∧
    Unbounded.liveMass widerRewindReceipts widerRewindArchive widerRewindCaller=8 ∧
    Unbounded.liveMass widerRewindReceipts widerRewindArchive widerRewindChild=4 :=
  ⟨⟨valid_iff_syntax.mpr (by decide),by decide⟩,by decide,by decide,by decide,by decide,by decide,by decide⟩

#print axioms actual_wide_rewind_regrows_arity_but_spends_mass
end LogicUnity.Lanes.AstraA8.Transform.History.Sparse.PacketExample
