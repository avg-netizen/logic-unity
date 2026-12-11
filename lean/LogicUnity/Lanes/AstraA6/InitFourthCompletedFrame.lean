import LogicUnity.Lanes.AstraA6.InitFourthCompletion

/-! The exact two-row insert at move 144 extends the reference
chart without changing any of its three original cutoffs. -/
namespace LogicUnity.Lanes.AstraA6

open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA2
open BlockAmplification GapCopy

def fourthAddedRows : Pat :=
  [([383,384,385,387,388,389],3),([383,384,385,386,387,388,389,390],4)]

def fourthCompletedTail : Row × ℕ := ([383,384,385,386,387,388,389,390,391],4)

private theorem fourth_sorted (n : ℕ) :
    ([386+3*n,385+3*n] : List ℕ).insertionSort (·≤·)=[385+3*n,386+3*n] := by
  simp [List.insertionSort,List.orderedInsert,show 386+3*n > 385+3*n by omega]

theorem init_fourth_completed_rows (n : ℕ) :
    initFourthState n=fourthPrefix n++fourthAddedRows.map (mapRow (thirdGapMap n))++
      [mapRow (thirdGapMap n) fourthCompletedTail] := by
  unfold initFourthState comp
  dsimp only
  rw [fourth_sorted]
  simp only [List.length_cons,List.length_nil]
  rw [if_neg (by decide : ¬(2:ℕ)=0),Nat.add_sub_cancel,
      List.getElem?_append_right le_rfl,Nat.sub_self,List.getElem?_cons_zero]
  rw [show (fourthPrefix n++[fourthCopiedRow n]).take (fourthPrefix n).length=fourthPrefix n by simp,
      show (fourthPrefix n++[fourthCopiedRow n]).drop ((fourthPrefix n).length+1)=[] by simp]
  simp only [fourthPrefix_length,List.map_nil,List.append_nil,fourthAddedRows,fourthCompletedTail,mapRow,
    List.map_cons,List.map_nil,map_three_full n 383 (by decide),map_three_full n 384 (by decide),
    map_three_full n 385 (by decide),map_three_full n 386 (by decide),map_three_full n 387 (by decide),
    map_three_full n 388 (by decide),map_three_full n 389 (by decide),map_three_full n 390 (by decide),
    map_three_full n 391 (by decide)]
  have A : 387+3*n+1+1=389+3*n := by omega
  rw [A]
  simp [fourthCopiedRow,List.range',List.append_assoc,show List.range 2=[0,1] by decide,
    show 389+3*n+1=390+3*n by omega,show 390+3*n+1=391+3*n by omega]

theorem init_fourth_completed_frame (n : ℕ) :
    initFourthState n=thirdGapFrame n (thirdFill 0++fourthAddedRows)++
      [mapRow (thirdGapMap n) fourthCompletedTail] := by
  have H : thirdGapFrame n (thirdFill 0)=fourthPrefix n := by
    have T := init_third_completed_frame n
    rw [init_third_completed_rows,shifted_third_terminal] at T
    exact List.append_cancel_right T.symm
  rw [init_fourth_completed_rows,thirdGapFrame_rows,List.map_append,←List.append_assoc (thirdGapBody n)]
  rw [←thirdGapFrame_rows,H,List.append_assoc]

end LogicUnity.Lanes.AstraA6

#print axioms LogicUnity.Lanes.AstraA6.init_fourth_completed_frame
