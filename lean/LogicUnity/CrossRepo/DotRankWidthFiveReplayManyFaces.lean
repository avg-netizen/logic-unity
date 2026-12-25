import LogicUnity.CrossRepo.DotRankWidthFiveReplayGrow

namespace LogicUnity.CrossRepo.DotRankWidthFiveReplay
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA2 LogicUnity.Lanes.AstraA7
open LogicUnity.CrossRepo RawBLPWellFormed RawOrderedCopy RawAffineTransient
open RawStableCopy RawPairEncoding RawPairWords Band Packets RawCompletionPrefix
open Stages RoadRank.LinkFrame

/-- Completing the cap by ANY list of labels extends its
root packet by the entire list, not just one or two aims.
This is a literal list identity, no ordinal assumptions. -/
theorem root_extend_many (N T:Row) (a k j:ℕ) (len:N.length=j+2):
    evens N a k j++compBlock (cap N a k j) (k+j) T=
      block (N++T) a k (j+T.length) 0 := by
  have old:evens (N++T) a k j=evens N a k j:=by
    unfold evens
    apply List.map_congr_left
    intro m hm
    rw [List.mem_range] at hm
    unfold face
    rw [List.take_append_of_le_length (by omega)]
  have core (U:Row):completedCore (cap N a k j) U=
      N++U++[a]++List.range' k (j+1):=by
    simp only [completedCore,cap,List.append_assoc,←len,List.take_left,List.drop_left]
    rw [len,List.range'_1_concat,←List.append_assoc [a],List.dropLast_concat]
  have e : evens (N++T) a k (j+T.length)=evens N a k j++
      (List.range T.length).map (fun i=>
        (completedCore (cap N a k j) (T.take (i+1))++List.range' (k+j+1) (i+1),
          (cap N a k j).2+i+1)) := by
    unfold evens
    rw [List.range_add,List.map_append,List.map_map]
    change evens (N++T) a k j++_=evens N a k j++_
    rw [old]
    congr 1
    apply List.map_congr_left
    intro i hi
    simp only [Function.comp_apply,face]
    rw [core]
    simp only [cap,Prod.mk.injEq]
    constructor
    · have take:(N++T).take (j+i+3)=N++T.take (i+1):=by
        rw [List.take_append,List.take_of_length_le (by omega : N.length≤j+i+3)]
        rw [show j+i+3-N.length=i+1 by omega]
      rw [take,show j+i+2=(j+1)+(i+1) by omega,←List.range'_append_1]
      simp [List.append_assoc,Nat.add_assoc]
    · omega
  have c : cap (N++T) a k (j+T.length)=
      (completedCore (cap N a k j) T++List.range' (k+j+1) (T.length+1),
        (cap N a k j).2+T.length):=by
    rw [core]
    simp only [cap,Prod.mk.injEq]
    constructor
    · rw [show j+T.length+2=(j+1)+(T.length+1) by omega,←List.range'_append_1]
      simp [List.append_assoc,Nat.add_assoc]
    · omega
  rw [show block (N++T) a k (j+T.length) 0=
      evens (N++T) a k (j+T.length)++[cap (N++T) a k (j+T.length)] by simp [block,pairs]]
  rw [e,c,compBlock,List.append_assoc]

theorem root_faces_extend (N T:Row) (a k j:ℕ) (len:N.length=j+2) :
    evens N a k j++faces (cap N a k j) (k+j) T=
      block (N++T.insertionSort (·≤·)) a k (j+T.length) 0 := by
  by_cases e:T=[]
  · subst T
    simp [faces,block,pairs]
  rw [faces,if_neg e,root_extend_many _ _ _ _ _ len]
  simp

#print axioms root_extend_many
#print axioms root_faces_extend
end LogicUnity.CrossRepo.DotRankWidthFiveReplay
