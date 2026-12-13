import LogicUnity.Lanes.AstraA7.OrbitCapTable
import LogicUnity.CrossRepo.RawFourPairHigherControl

/-! The arity-independent cap table runs on the literal
W13 and the later balanced W12 of the four-pair opening.
Changing just the older predecessor and the affected
donor row leaves every tape valid and stable but adds
one completion row in each relocated read. -/
namespace LogicUnity.CrossRepo.RawFourPairCapTable

open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA2 LogicUnity.Lanes.AstraA7
open LogicUnity.CrossRepo RawBLPWellFormed RawStableFrontier RawThreePairFirst
open LogicUnity.Lanes.AstraA7.Resumption.Frames.Saved.Tower.Nest.Activation.Uniform
open LogicUnity.Lanes.AstraA7.Resumption.Frames.Saved.Tower.Nest.Activation.Uniform.Two.Param.Orbit.Anchored

def spineRead13 : Pat := (mChain 4 (Stages.startTape 4)).getD []
def spineRead12 : Pat := (mChain 7 (Stages.startTape 4)).getD []

def changed13 : Pat :=
  (spineRead13.set 6 ([0,1,2,7,8],2)).set 12 ([0,1,2,7,12,13,14],3)

def changed12 : Pat :=
  (spineRead12.set 2 ([0,1,3,4],1)).set 7 ([0,1,3,8,9],2)

def terminal (P : Pat) : Row×ℕ := P.getLast?.getD ([],0)
def before (P : Pat) : Pat := P.dropLast
def headRows (P : Pat) (a : ℕ) : Pat := (before P).take (a-1)
def donor (P : Pat) (a b : ℕ) : Pat := ((before P).drop (a-1)).take (b-a)

def moved (P : Pat) (a b : ℕ) : Pat := before P++tr (CapMap (terminal P)) (donor P a b)

def table (P : Pat) (a b : ℕ) : List (ℕ×ℕ×ℕ) :=
  outsideTable (terminal P) (before P) (donor P a b)

private theorem replay {P : Pat} {a b : ℕ}
    (valid : Valid P) (stable : Stable P) (full : before P++[terminal P]=P)
    (al : cutLo (terminal P)=a) (bh : cutHi (terminal P)=b)
    (lo : 3 ≤ a) (ab : a≤b) (fit : b≤(before P).length+1)
    (check : bodyBit (terminal P) (donor P a b)=true) :
    M P=some (moved P a b) ↔ stopBit (terminal P) (before P) (donor P a b)=true := by
  let U := headRows P a
  let D := donor P a b
  have pp : U++D<+:before P := by
    unfold U D headRows donor
    rw [←List.take_add]
    exact List.take_prefix ..
  have ln : U.length=a-1 := by
    simp only [U,headRows,List.length_take]
    omega
  have ld : D.length=b-a := by
    simp only [D,donor,List.length_take,List.length_drop]
    omega
  have old : Stable (before P) := stable_prefix valid stable (List.dropLast_prefix P)
  have h := (cap_replay_iff pp (by rw [al,ln];omega) (by rw [bh,ln,ld];omega)
    (by rwa [al]) ((bodyBit_iff _ _).mp check) (full.symm ▸ valid) old).trans (stopBit_iff _ _ _).symm
  simpa only [full,moved,D] using h

set_option maxRecDepth 30000 in
set_option maxHeartbeats 7000000 in
theorem width_controls :
    terminal spineRead13=([0,1,2,3,7,11,15,19,20,21,22,23,24],6) ∧
    terminal spineRead12=([0,1,2,3,7,11,23,26,27,28,29,30],6) ∧
    terminal changed13=terminal spineRead13 ∧ terminal changed12=terminal spineRead12 ∧
    table spineRead13 11 15=[(21,22,21)] ∧ table changed13 11 15=[(20,22,21)] ∧
    table spineRead12 7 11=[(27,28,27)] ∧ table changed12 7 11=[(26,28,27)] := by decide

set_option maxRecDepth 30000 in
set_option maxHeartbeats 7000000 in
theorem tape_checks :
    Valid spineRead13 ∧ Stable spineRead13 ∧ Valid changed13 ∧ Stable changed13 ∧
    Valid spineRead12 ∧ Stable spineRead12 ∧ Valid changed12 ∧ Stable changed12 := by
  exact ⟨valid_iff_syntax.mpr (by decide),stable_of_local (by decide),
    valid_iff_syntax.mpr (by decide),stable_of_local (by decide),
    valid_iff_syntax.mpr (by decide),stable_of_local (by decide),
    valid_iff_syntax.mpr (by decide),stable_of_local (by decide)⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 7000000 in
theorem actual_replays :
    M spineRead13=some (moved spineRead13 11 15) ∧
    M spineRead12=some (moved spineRead12 7 11) := by
  have v := tape_checks
  constructor
  · exact (replay v.1 v.2.1 (by decide) (by decide : _=11) (by decide : _=15)
      (by decide) (by decide) (by decide) (by decide)).mpr (by decide)
  · exact (replay v.2.2.2.2.1 v.2.2.2.2.2.1 (by decide) (by decide : _=7) (by decide : _=11)
      (by decide) (by decide) (by decide) (by decide)).mpr (by decide)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 7000000 in
theorem changed_reads_cannot_replay :
    M changed13≠some (moved changed13 11 15) ∧
    M changed12≠some (moved changed12 7 11) := by
  have v := tape_checks
  constructor
  · intro bad
    have hit := (replay v.2.2.1 v.2.2.2.1 (by decide) (by decide : _=11) (by decide : _=15)
      (by decide) (by decide) (by decide) (by decide)).mp bad
    have no : stopBit (terminal changed13) (before changed13) (donor changed13 11 15)=false := by decide
    rw [no] at hit
    contradiction
  · intro bad
    have hit := (replay v.2.2.2.2.2.2.1 v.2.2.2.2.2.2.2 (by decide) (by decide : _=7) (by decide : _=11)
      (by decide) (by decide) (by decide) (by decide)).mp bad
    have no : stopBit (terminal changed12) (before changed12) (donor changed12 7 11)=false := by decide
    rw [no] at hit
    contradiction

set_option maxRecDepth 30000 in
set_option maxHeartbeats 7000000 in
theorem the_extra_rows :
    (M changed13).map List.length=some (moved changed13 11 15).length.succ ∧
    (M changed12).map List.length=some (moved changed12 7 11).length.succ := by decide

#print axioms actual_replays
#print axioms changed_reads_cannot_replay
#print axioms the_extra_rows
end LogicUnity.CrossRepo.RawFourPairCapTable
