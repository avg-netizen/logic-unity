import LogicUnity.Lanes.AstraA8.HistoryFreshRelaySourceFork
import LogicUnity.Lanes.AstraA8.HistoryFreshRelayReturnExample

namespace LogicUnity.Lanes.AstraA8.Transform.History.Sparse.PacketExample
open Relation LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA2
open LogicUnity.CrossRepo RawBLPWellFormed RawOrderedCopy RawMacroLeaves RawAffineTransient
open RawCallOrder RawTransientClosure LogicUnity.Lanes.AstraA8.Wide
open Unbounded.Example (P₅)
set_option maxHeartbeats 2000000

def forkRelayDonor : R := ([3,5,7,8,9,10],3)
def forkAdvanceDonor : R := ([3,6,10,11],1)
def forkRewindDonor : R := ([3,4,11,12],1)
def forkArchive : Pat :=
  P₅++[nodeRow 0 6,nodeRow 0 7,nodeRow 0 8,forkRelayDonor,forkAdvanceDonor,forkRewindDonor]
def forkOuter : R := ([3,5,6,10,12,13],2)
def forkRelay : R := ([6,10,13,14,15,16],3)
def forkBody : Pat := [nodeRow 0 12,nodeRow 0 13,nodeRow 0 14]
def forkPrefix := forkArchive++forkBody
def advancingReturn : R := ([3,14,15,16],1)
def rewindingReturn : R := ([3,4,16,17],1)

/-- A single real step-two / step-three Fresh pair
writes both return shapes. Old head 3 returns with
advanced source 14 on one row and rewound source 4
on another. Neither head order nor source order is a
blanket descent for old-head bounces. -/
theorem literal_fresh_relay_writes_both_source_forks :
    M (forkArchive++[forkOuter])=some (forkPrefix++[forkRelay]) ∧
    M (forkPrefix++[forkRelay])=
      some (forkPrefix++[advancingReturn,rewindingReturn,nodeRow 0 17]) ∧
    History.needsTarget [6,5,3] forkArchive forkOuter ∧
    History.needsTarget [13,10,6,5,3] forkPrefix forkRelay ∧
    hd advancingReturn=hd forkOuter ∧ hd rewindingReturn=hd forkOuter ∧
    cutHi forkOuter < src advancingReturn ∧ src rewindingReturn < cutLo forkOuter ∧
    Worlds.RelaySourceFork forkOuter forkRelay (src forkAdvanceDonor) ∧
    Worlds.RelaySourceFork forkOuter forkRelay (src forkRewindDonor) := by
  have v : Valid (forkPrefix++[forkRelay]) := valid_iff_syntax.mpr (by decide)
  have row := rowAt_last v
  have fit := fits_of_copy v (by decide : 3≤hd forkRelay) (by decide)
  have ar : RowAt 10 forkAdvanceDonor := v.rows 9 (by decide)
  have re : RowAt 11 forkRewindDonor := v.rows 10 (by decide)
  have a := Worlds.relay_source_fork (q:=forkOuter) row (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (fit.dom _ (by decide) _ (src_mem ar))
  have b := Worlds.relay_source_fork (q:=forkOuter) row (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (fit.dom _ (by decide) _ (src_mem re))
  exact ⟨by decide,by decide,⟨forkRelayDonor,by decide,by decide,by decide,by decide⟩,
    ⟨forkAdvanceDonor,by decide,by decide,by decide,by decide⟩,
    by decide,by decide,by decide,by decide,a,b⟩

#print axioms literal_fresh_relay_writes_both_source_forks
end LogicUnity.Lanes.AstraA8.Transform.History.Sparse.PacketExample
