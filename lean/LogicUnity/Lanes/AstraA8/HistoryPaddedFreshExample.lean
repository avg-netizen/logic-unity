import LogicUnity.Lanes.AstraA8.HistoryPaddedFresh
import LogicUnity.Lanes.AstraA8.HistoryShadowCopyExample

namespace LogicUnity.Lanes.AstraA8.Transform.History.Sparse.PacketExample
open Relation LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA2
open LogicUnity.CrossRepo RawBLPWellFormed RawOrderedCopy RawMacroLeaves RawAffineTransient
open RawCallOrder RawTransientClosure LogicUnity.Lanes.AstraA8.Wide
open Unbounded.Example (P₆ P₉)
open Worlds.CleanMatchedDebtExample (tag literal_old_fresh)
set_option maxHeartbeats 2000000

def freshTail : Pat := [nodeRow 0 7,nodeRow 0 8,nodeRow 0 9]
def freshPlacement := insertShift P₆ insertedMiddle
def freshTape := insertedMiddle++freshTail.map (mapRow freshPlacement)
def freshActual := roleRow freshPlacement tag

/-- The extra root is inside a literal Fresh donor
interval but is not the debt witness. The source remains
4; its new debt is at actual address 9, the image of
native address 8. The receiving caller is ranked. -/
theorem padded_actual_fresh_target :
    History.needsTarget [5,4,3] freshTape freshActual ∧
    nodeRow 0 7∈spanRows freshTape freshActual ∧
    act freshActual 4=9 ∧ Ranked (freshTape++[freshActual]) := by
  have v0 : Valid P₉ := valid_iff_syntax.mpr (by decide)
  have v := literal_old_fresh.2.1
  have w : Unbounded.Tape (freshTape++[freshActual]) :=
    ⟨valid_iff_syntax.mpr (by decide),by decide⟩
  have h : RoleShadow freshPlacement P₉ freshTape :=
    roleShadow_insert (H:=P₆) (I:=[nodeRow 0 7]) (U:=freshTail) (by decide) v0
  have roots : RootPadding freshPlacement P₉ freshTape := by
    intro j hj no
    have jl : j<10 := hj
    classical
    by_cases gap : j=6
    · subst j
      exact ⟨7,8,rfl⟩
    rcases show j<6 ∨ 6<j by omega with lo|hi
    · have e : freshPlacement (j+1)=j+1 := by
        unfold freshPlacement insertShift Raw.sh
        have sz : P₆.length=6 := by decide
        rw [if_pos (by omega)]
      exact (no (j+1) (by omega) (by change j+1≤9;omega) e).elim
    have e : freshPlacement j=j+1 := by
      unfold freshPlacement insertShift Raw.sh
      have sz : P₆.length=6 := by decide
      rw [if_neg (by omega)]
      rfl
    exact (no j (by omega) (by change j≤9;omega) e).elim
  have fit := fits_of_copy w.1 (by decide) (by decide)
  have before : History.needsTarget [5,4,3] P₉ tag :=
    ⟨nodeRow 4 6,by decide,by decide,by decide,by decide⟩
  have fresh : History.needsTarget ([5,4,3].map freshPlacement) freshTape freshActual :=
    (padded_fresh_iff h roots v w (by decide) fit).mpr before
  have sv : Saved ([5,4,3].map freshPlacement) freshActual := by unfold Saved;decide
  have hz : Horizon ([5,4,3].map freshPlacement) freshActual := by unfold Horizon;decide
  have result := padded_fresh_frontier h (by decide) roots v w (by decide)
    (by decide) fit sv hz fresh
  exact ⟨fresh,by decide,by decide,result.2.2.2.2 literal_old_fresh.2.2.2.2.2⟩

#print axioms padded_actual_fresh_target
end LogicUnity.Lanes.AstraA8.Transform.History.Sparse.PacketExample
