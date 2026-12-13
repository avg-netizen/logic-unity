import LogicUnity.Lanes.AstraA8.HistoryFreshRelayBoundaryCharge
import LogicUnity.Lanes.AstraA8.HistoryFreshRelayAncestorExample

namespace LogicUnity.Lanes.AstraA8.Transform.History.Sparse.PacketExample

open Relation LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA2
open LogicUnity.CrossRepo RawBLPWellFormed RawOrderedCopy RawMacroLeaves RawAffineTransient
open RawCallOrder RawTransientClosure LogicUnity.Lanes.AstraA8.Wide
open Unbounded.Example (P₅)
set_option maxHeartbeats 4000000
set_option maxRecDepth 4096

private def roots₀ (first count : ℕ) : Pat :=
  (List.range count).map (fun j=>nodeRow 0 (first+j))

def boundaryRelaySeed : R := ([3,5,10,11,15,16],3)
def boundaryDonor : R := ([3,4,5,8,23,24],2)
def leftDonor : R := ([3,4,5,7,24,25],2)
def boundaryArchive : Pat :=
  P₅++roots₀ 6 9++[boundaryRelaySeed]++roots₀ 16 3++
  [([3,4,8,16,19,20],3),nodeRow 0 20,([3,4,8,20,21,22],2),nodeRow 0 22,
    boundaryDonor,leftDonor]
def boundaryOuter : R := ([3,5,8,16,25,26],2)
def boundaryRelay : R := ([8,16,27,28,32,33],3)
private def placed := roots₀ 25 7
private def relayP := boundaryArchive++placed
def boundaryReturn : R := ([3,4,5,28,39,40],2)
def leftReturn : R := ([3,4,5,7,40,41],2)
private def beforeBoundary :=
  relayP++roots₀ 32 3++
  [([3,4,28,32,35,36],3),nodeRow 0 36,([3,4,28,36,37,38],2),nodeRow 0 38]
private def beforeLeft := beforeBoundary++[boundaryReturn]
private def fullOutput := beforeLeft++[leftReturn,nodeRow 0 41,nodeRow 0 42]

/-- Two literal Fresh M calls write both types of
rewind. The boundary rewind increases numerical room
but still spends old same-head charge (4 → 2).
The strict left rewind passes through the genuinely
earlier upper cut and instead increases charge (4 → 8). -/
theorem boundary_and_strict_left_have_different_charges :
    rawStep (boundaryArchive++[boundaryOuter]) 0=some (relayP++[boundaryRelay]) ∧
    rawStep (relayP++[boundaryRelay]) 0=some fullOutput ∧
    History.needsTarget [8,5,3] boundaryArchive boundaryOuter ∧
    History.needsTarget [16,8,5,3] relayP boundaryRelay ∧
    cutHi boundaryDonor=hd boundaryRelay ∧ cutHi leftDonor<hd boundaryRelay ∧
    Worlds.rightRoom boundaryOuter < Worlds.rightRoom boundaryReturn ∧
    Worlds.sameHeadRight 3 (cutHi boundaryOuter) boundaryArchive=4 ∧
    Worlds.sameHeadRight 3 (cutHi boundaryReturn) beforeBoundary=2 ∧
    Worlds.sameHeadRight 3 (cutHi leftReturn) beforeLeft=8 ∧
    Worlds.sameHeadRight 3 (cutHi boundaryReturn) beforeBoundary<
      Worlds.sameHeadRight 3 (cutHi boundaryOuter) boundaryArchive := by
  have v : Valid boundaryArchive := valid_iff_syntax.mpr (by decide)
  have first : Valid (boundaryArchive++[boundaryOuter]) := valid_iff_syntax.mpr (by decide)
  have p : Valid relayP := valid_iff_syntax.mpr (by decide)
  have r : Valid (relayP++[boundaryRelay]) := valid_iff_syntax.mpr (by decide)
  have out : Valid (relayP++(spanRows relayP boundaryRelay).map (mapRow (act boundaryRelay))) :=
    valid_iff_syntax.mpr (by decide)
  let U := roots₀ 8 7
  have after : SparseMove [16] 25 ((U++[boundaryRelaySeed]).map (mapRow (act boundaryOuter))) id :=
    SparseMove.identity (by decide)
  have recv : boundaryArchive.length<History.receiving boundaryRelay :=
    Worlds.sparse_relay_receiving_in_new_band (rowAt_last first)
      (by decide) (by decide)
      (fun _ e=>(fits_of_copy first (by decide) (by decide)).dom _ (by decide) _ e)
      after (by decide) (by decide) (by decide) (rowAt_last r)
      (by decide) (by decide) (by decide) (by decide)
  have gap : Worlds.HeadGap placed 3 (hd boundaryRelay) := by
    intro z zm
    exact .inl ((by decide : ∀ z∈placed,hd z<3) _ zm)
  have e := Worlds.same_head_bounce_spends_or_strict_left (K:=beforeBoundary)
    (t:=boundaryDonor) v p r (by decide : 3≤3) (by decide) (by decide)
    gap (by decide) (by decide) recv (fits_of_copy r (by decide) (by decide))
    out (by decide) (by decide)
  have paid := e.resolve_right (fun u=>(by decide : ¬cutHi boundaryDonor<hd boundaryRelay) u.1)
  exact ⟨by decide,by decide,
    ⟨boundaryRelaySeed,by decide,by decide,by decide,by decide⟩,
    ⟨([3,4,8,20,21,22],2),by decide,by decide,by decide,by decide⟩,
    by decide,by decide,by decide,by decide,by decide,by decide,paid⟩

#print axioms boundary_and_strict_left_have_different_charges
end LogicUnity.Lanes.AstraA8.Transform.History.Sparse.PacketExample
