import LogicUnity.Lanes.AstraA8.HistoryShadowLimit
import LogicUnity.Lanes.AstraA8.HistoryShadowCopyExample

namespace LogicUnity.Lanes.AstraA8.Transform.History.Sparse.PacketExample
open Relation LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA2
open LogicUnity.CrossRepo RawBLPWellFormed RawOrderedCopy RawMacroLeaves RawAffineTransient
open RawCallOrder LogicUnity.Lanes.AstraA8.Wide
open Unbounded.Example (P₆)
set_option maxHeartbeats 1000000

def limitNative : R := nodeRow 5 7
def limitReceiver : R := nodeRow 5 8
def fourNative : Pat := duplicateIter 5 P₆ 2
def fourReceiver : Pat := duplicateIter 5 insertedMiddle 2

/-- A single actual E call with index 1 makes four copies.
The receiving copy is padded at the end of every replica.
All native owners and the next virtual owner still align. -/
theorem actual_limit_repeats_trailing_padding :
    rawStep (P₆++[limitNative]) 1=some fourNative ∧
    rawStep (insertedMiddle++[limitReceiver]) 1=some fourReceiver ∧
    fourNative.length=12 ∧ fourReceiver.length=16 ∧
    ∃ f,RoleShadow f fourNative fourReceiver ∧
      f (fourNative.length+1)=fourReceiver.length+1 ∧
      ∀ i ≤ fourNative.length,f i < fourReceiver.length := by
  let g := insertShift P₆ insertedMiddle
  have h₀ : Valid P₆ := valid_iff_syntax.mpr (by decide)
  have h : RoleShadow g P₆ insertedMiddle := by
    have old := roleShadow_insert (H:=P₆) (I:=[nodeRow 0 7]) (U:=[])
      (by decide) (by simpa only [List.append_nil] using h₀)
    simpa only [List.append_nil,List.map_nil,g,insertedMiddle] using old
  have v : Unbounded.Tape P₆ := ⟨h₀,by decide⟩
  have w : Unbounded.Tape insertedMiddle := ⟨valid_iff_syntax.mpr (by decide),by decide⟩
  obtain ⟨f,shadow,vf,_,virtual,_⟩ := shadow_E_copies h (by decide) v w
    (a:=5) (by decide) (by decide) 2
  change RoleShadow f fourNative fourReceiver at shadow
  have endLt : f fourNative.length≠fourReceiver.length := by
    intro eq
    have x : fourNative.length-1<fourNative.length := by decide
    have e := (shadow.atRow (fourNative.length-1) x).2
    have n : fourNative.length-1+1=fourNative.length := by decide
    rw [n,eq] at e
    have lengths := congrArg (fun r : R=>r.1.length) e
    have b := (vf.1.rows (fourNative.length-1) x).nontrivial
    change 3≤fourNative[fourNative.length-1].1.length at b
    have positive : 0<fourNative[fourNative.length-1].1.length := by omega
    rw [role_length (g:=f) positive] at lengths
    change 5=6 at lengths
    omega
  exact ⟨by decide,by decide,by decide,by decide,f,shadow,virtual,
    shadow.padding_terminal (by decide) endLt⟩

#print axioms actual_limit_repeats_trailing_padding
end LogicUnity.Lanes.AstraA8.Transform.History.Sparse.PacketExample
