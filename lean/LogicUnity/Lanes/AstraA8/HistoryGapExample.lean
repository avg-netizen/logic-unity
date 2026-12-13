import LogicUnity.Lanes.AstraA8.HistoryGapTransport
import LogicUnity.Lanes.AstraA8.HistoryBuild

/-! A clean width-six copy compresses two genuinely used donor addresses,
so total increasing history maps cannot cover even this literal transfer. -/
namespace LogicUnity.Lanes.AstraA8.Transform.History.GapExample
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA2
open LogicUnity.CrossRepo RawBLPWellFormed RawOrderedCopy RawMacroLeaves RawAffineTransient
open LogicUnity.Lanes.AstraA6.BlockAmplification

def W : Pat :=
  base++[nodeRow 0 3,nodeRow 0 4,nodeRow 0 5,nodeRow 3 6,nodeRow 0 7,nodeRow 0 8]
def tag : R := ([3,6,7,8,9,10],3)
def donor : Pat := [nodeRow 3 6]

local macro "checkSix" : tactic =>
  `(tactic| exact ⟨valid_iff_syntax.mpr (by decide),by decide,by unfold Width;decide⟩)

theorem actual : Six (W++[tag]) ∧ Raw.case (W++[tag])=.M ∧
    spanRows W tag=donor ∧ M (W++[tag])=some (W++[nodeRow 8 9]) := by
  exact ⟨by checkSix,by decide,by decide,by decide⟩

theorem compresses : act tag 3=8 ∧ act tag 6=9 := by decide

theorem no_move :
    ¬∃ g, Move 6 g ∧ donor.map (mapRow g)=donor.map (mapRow (act tag)) := by
  rintro ⟨g,e,h⟩
  have a : g 3=8 := by
    simpa [donor,nodeRow,mapRow,compresses.1,compresses.2,show act tag 7=10 by decide] using
      congrArg (fun D : Pat=>((D.headD ([],0)).1.getD 3 0)) h
  have b : g 6=9 := by
    simpa [donor,nodeRow,mapRow,compresses.1,compresses.2,show act tag 7=10 by decide] using
      congrArg (fun D : Pat=>((D.headD ([],0)).1.getD 4 0)) h
  have g₁ := e.mono (by decide : 3<4)
  have g₂ := e.mono (by decide : 4<5)
  have g₃ := e.mono (by decide : 5<6)
  omega

#print axioms actual
#print axioms compresses
#print axioms no_move
end LogicUnity.Lanes.AstraA8.Transform.History.GapExample
