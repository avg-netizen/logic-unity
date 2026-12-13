import LogicUnity.Lanes.AstraA8.HistoryFreshExitRelay
import LogicUnity.Lanes.AstraA8.HistoryInterstitialFreshSlotsExample

namespace LogicUnity.Lanes.AstraA8.Transform.History.Sparse.PacketExample
open Relation LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA2
open LogicUnity.CrossRepo RawBLPWellFormed RawOrderedCopy RawMacroLeaves RawAffineTransient
open RawCallOrder RawTransientClosure LogicUnity.Lanes.AstraA8.Wide
open Unbounded.Example (P₅)
set_option maxHeartbeats 1800000

def relayDonor : R := ([3,5,6,7,8,9],3)
def relayTail : R := ([3,6,9,10],1)
def relayTape : Pat := P₅++[nodeRow 0 6,nodeRow 0 7,relayDonor,relayTail]
def relayOuter : R := ([3,5,6,9,10,11],2)
def relayInner : R := ([6,9,10,11,12,13],3)
def relayOutput : Pat := relayTape++[nodeRow 0 10,nodeRow 0 11,relayInner]

/-- A real step-two width-six caller relays from
(head 3, second input 5) to (head 6, source 9).
The relayed width-six row must use step three. -/
theorem actual_step_two_relays_to_step_three :
    M (relayTape++[relayOuter])=some relayOutput ∧
    Worlds.EarlierOrRelay relayOuter (src relayDonor) (hd relayDonor) ∧
    relayInner=mapRow (act relayOuter) relayDonor ∧
    3=relayInner.2 ∧ cutLo relayInner=History.receiving relayOuter := by
  have w : Valid (relayTape++[relayOuter]) := valid_iff_syntax.mpr (by decide)
  have lr : RowAt (fromEnd relayDonor.1 2) relayDonor := by
    change RowAt 8 relayDonor
    exact w.rows 7 (by decide)
  have ro := rowAt_last w
  have fit := fits_of_copy w (by decide : 3≤hd relayOuter) (by decide)
  have good : ∀ x∈relayDonor.1,Dom relayOuter x := fun x m=>fit.dom _ (by decide) _ m
  have cor := Worlds.step_two_relay_width_six_step_three ro (by decide) (by decide) (by decide)
    lr (by decide) (by decide) (by decide) good
  refine ⟨by decide,?_,by decide,cor.symm,by decide⟩
  exact Worlds.width_six_earlier_or_relay ro (by decide) (by decide) (by decide)
    (good _ (head_mem lr)) (good _ (src_mem lr))

#print axioms actual_step_two_relays_to_step_three
end LogicUnity.Lanes.AstraA8.Transform.History.Sparse.PacketExample
