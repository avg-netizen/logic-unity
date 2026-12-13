import LogicUnity.Lanes.AstraA8.HistoryFreshRelayNativeRight
import LogicUnity.Lanes.AstraA8.HistoryUnboundedExample

namespace LogicUnity.Lanes.AstraA8.Transform.History.Sparse.PacketExample

open Relation LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA2
open LogicUnity.CrossRepo RawBLPWellFormed RawOrderedCopy RawMacroLeaves RawAffineTransient
open RawCallOrder RawTransientClosure LogicUnity.Lanes.AstraA8.Wide
open Unbounded.Example (P₉)
set_option maxHeartbeats 3500000
set_option maxRecDepth 4096

private def originalNative : Pat :=
  [nodeRow 0 10,nodeRow 0 11,([3,4,12,13],1),([3,4,5,12,13,14],2),([7,12,14,15],1)]
def remintedSite : R := ([3,4,14,15],1)
def remintedTerminal : R := ([3,4,5,14,15,16],2)
private def remintedPrefix : Pat := originalNative.take 4++[remintedSite]
def remintArchive := P₉++originalNative++Worlds.rootBuffer 14 3
def remintRelay : R := ([8,10,15,16,18,19],3)
def remintMove (x : ℕ) : ℕ := if x=13 then 0 else if x<18 then x else x+3
private def remintBase := remintArchive++Worlds.rootBuffer 17 3
private def seen := remintBase++remintedPrefix.map (mapRow (remintMove∘act remintRelay))
private def activeNames := [10,8,7,5,4,3]
def remintFreshTerminal := mapRow (remintMove∘act remintRelay) remintedTerminal

private theorem remint_move :
    SparseMove activeNames 18
      ((remintedPrefix++[remintedTerminal]).map (mapRow (act remintRelay))) remintMove := by
  have unused {x : ℕ} (h : Names activeNames 18
      ((remintedPrefix++[remintedTerminal]).map (mapRow (act remintRelay))) x) : x≠13 := by
    rintro rfl
    rcases h with le|name|ge|⟨z,mz,mx⟩
    · omega
    · exact (by decide : 13∉activeNames) name
    · omega
    exact (by decide : ∀ z∈(remintedPrefix++[remintedTerminal]).map
      (mapRow (act remintRelay)),13∉z.1) _ mz mx
  refine ⟨by decide,by decide,?_,?_,?_⟩
  · intro x small
    simp [remintMove,show x≠13 by omega,show x<18 by omega]
  · intro k
    simp [remintMove,show 18+k≠13 by omega,show ¬18+k<18 by omega]
    omega
  intro x y nx ny lt
  simp only [remintMove,if_neg (unused nx),if_neg (unused ny)]
  split_ifs <;> omega

/-- A real native M makes both the terminal and the
only right donor anew. After relocating to a larger
archive with a nonmonotone unused coordinate, the
right suffix still pulls back to that same reminted
native row, not the first row that occupied its slot. -/
theorem actual_remint_keeps_native_right_ancestor :
    spanRows remintArchive remintRelay=originalNative ∧
    rawStep (P₉++originalNative) 0=some (P₉++remintedPrefix++[remintedTerminal]) ∧
    remintedSite∉originalNative ∧
    ¬Monotone remintMove ∧
    cutHi remintFreshTerminal=25 ∧
    seen.drop (cutHi remintFreshTerminal-1)=
      [mapRow (remintMove∘act remintRelay) remintedSite] ∧
    Valid (seen++[remintFreshTerminal]) ∧
    History.needsTarget activeNames seen remintFreshTerminal := by
  have v : Valid (remintArchive++[remintRelay]) := valid_iff_syntax.mpr (by decide)
  have tail := Worlds.reminted_affine_right_tail (K:=remintBase)
    (rowAt_last v) (by decide) remint_move (by decide) (by decide)
  have eq : (remintedPrefix.drop (cutHi remintedTerminal-cutLo remintRelay)).map
     (mapRow (remintMove∘act remintRelay))=[mapRow (remintMove∘act remintRelay) remintedSite] :=
    by decide
  have bad : ¬Monotone remintMove := fun h=>(by decide : ¬remintMove 12≤remintMove 13) (h (by decide))
  exact ⟨by decide,by decide,by decide,bad,by decide,tail.trans eq,
    valid_iff_syntax.mpr (by decide),⟨nodeRow 4 6,by decide,by decide,by decide,by decide⟩⟩

#print axioms actual_remint_keeps_native_right_ancestor
end LogicUnity.Lanes.AstraA8.Transform.History.Sparse.PacketExample
