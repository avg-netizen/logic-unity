import LogicUnity.CrossRepo.DotRankWidthFiveReplayCopy

namespace LogicUnity.CrossRepo.DotRankWidthFiveReplay
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA2 LogicUnity.Lanes.AstraA7
open LogicUnity.CrossRepo RawBLPWellFormed RawOrderedCopy RawAffineTransient
open RawStableCopy RawPairEncoding RawPairWords Band Packets RawCompletionPrefix
open Stages RoadRank.LinkFrame
open private first from LogicUnity.Lanes.AstraA7.Stages
open private skip from LogicUnity.Lanes.AstraA7.Packets

/-- The copied cap must insert exactly its two older aims,
in predecessor order; stability supplies the stop below b. -/
theorem close2_cap_plan {H W:Pat} {N:Row} {b c j a:ℕ}
    (hc:H.length+1=c) (len:N.length=j+2) (bc:b<c) (c3:3≤c)
    (ha:c+(j+1+W.length)=a)
    (v:Valid (H++block N b c j 0++W++[pair b c a]))
    (st:Stable (H++block N b c j 0++W++[pair b c a])) :
    let Z:=H++block N b c j 0++W++[pair b c a]
    plan Z (close2 b c a) (Z.length+j) (cap N a (a+1) j)=[c,b] := by
  intro Z
  let Z0:=H++block N b c j 0
  let Y:=Z0++W
  let l:=N.getD (j+1) 0
  have z:Z=Y++[pair b c a]:=rfl
  have az:Y.length+1=a:=by simp [Y,Z0,List.length_append];omega
  have zz:Z.length=a:=by rw [z];simp;omega
  have q:Z0.length+1=c+j+1:=by simp [Z0,List.length_append];omega
  have mem:cap N b c j∈Z:=by simp [Z,block,List.mem_append]
  have tr:Triv Z (cap N b c j):=by simpa only [List.append_nil] using st [] _ mem (awake len b c)
  obtain ⟨i,hi,eq⟩:=List.getElem_of_mem mem
  have row:=v.rows i hi
  rw [eq] at row
  have lt: l<b:=by
    have J:gapLo (cap N b c j)<gapHi (cap N b c j):=(gap_bounds row (awake len b c)).1
    rwa [(gap len b c).1,(gap len b c).2] at J
  have stop:predecessor Z b≤l:=by
    have J:gapLo (cap N b c j)<gapHi (cap N b c j):=(gap_bounds row (awake len b c)).1
    have K:gapHi (cap N b c j)≤Z.length:=by rw [(gap len b c).2,zz];omega
    have L:predecessor Z (gapHi (cap N b c j))≤gapLo (cap N b c j):=(triv_iff_predecessor v J K).mp tr
    rwa [(gap len b c).1,(gap len b c).2] at L
  have pa:predecessor Z a=c:=by
    unfold predecessor
    rw [z,show a-1=Y.length by omega,List.getD_append_right _ _ _ _ le_rfl,Nat.sub_self]
    rfl
  have pc:predecessor Z c=b:=by
    have P:predecessor Z0 c=b:=first (q:=0) hc
    unfold predecessor at P ⊢
    rw [z,List.getD_append _ _ _ _ (by simp [Y];omega),show Y=Z0++W from rfl,
      List.getD_append _ _ _ _ (by omega)]
    exact P
  have atJ:Z.getD (c-1+j) ([],0)=cap N b c j:=by
    have el:(evens N b c j).length=j:=by simp [evens]
    rw [z,List.getD_append _ _ _ _ (by simp [Y];omega),show Y=Z0++W from rfl,
      List.getD_append _ _ _ _ (by omega)]
    unfold Z0 block
    rw [List.getD_append_right _ _ _ _ (by omega),List.getD_append_right _ _ _ _ (by omega),
      show c-1+j-H.length-(evens N b c j).length=0 by omega]
    rfl
  have mv:moved (close2 b c a) b:=⟨le_rfl,bc⟩
  have cl:cutLo (close2 b c a)=c:=rfl
  simp only [plan,cl,Nat.add_sub_cancel_left,atJ,(gap len b c).2,if_pos mv,
    (gap len a (a+1)).1,(gap len a (a+1)).2]
  change inserted Z l a=[c,b]
  rw [inserted,chain_head Z (by omega:l<a),pa]
  have a3:3≤a:=by omega
  rw [show a-1=(a-3+1)+1 by omega,chainXs,if_pos (by omega:l<c)]
  change (c::chainXs Z l (a-3+1) (predecessor Z c)).dropLast=[c,b]
  rw [pc,chainXs,if_pos lt]
  change (c::b::chainXs Z l (a-3) (predecessor Z b)).dropLast=[c,b]
  rw [show a-3=a-4+1 by omega,chainXs,if_neg (show ¬l<predecessor Z b by omega)]
  rfl

/-- The sorted two insertions add two actual faces and a cap,
exactly the root with two more aims. -/
theorem close2_extend {N:Row} {j b c a:ℕ} (len:N.length=j+2) (bc:b<c) :
    evens N a (a+1) j++faces (cap N a (a+1) j) (a+1+j) [c,b]=
      block (N++[b,c]) a (a+1) (j+2) 0 := by
  have sort:[c,b].insertionSort (·≤·)=[b,c]:=by simp [List.insertionSort,List.orderedInsert,bc.not_ge]
  have old:evens (N++[b,c]) a (a+1) j=evens N a (a+1) j:=by
    unfold evens
    apply List.map_congr_left
    intro m hm
    rw [List.mem_range] at hm
    unfold face
    rw [List.take_append_of_le_length (by omega)]
  have stepE:evens (N++[b,c]) a (a+1) (j+2)=
      evens N a (a+1) j++[face (N++[b,c]) a (a+1) j,face (N++[b,c]) a (a+1) (j+1)]:=by
    simp only [evens,List.range_succ,List.map_append,List.map_singleton]
    change (evens (N++[b,c]) a (a+1) j++[_])++[_]=_
    rw [old,List.append_assoc]
    rfl
  have core (T:Row):completedCore (cap N a (a+1) j) T=
      N++T++[a]++List.range' (a+1) (j+1):=by
    simp only [completedCore,cap,List.append_assoc,←len,List.take_left,List.drop_left]
    rw [len,List.range'_1_concat,←List.append_assoc [a],List.dropLast_concat]
  rw [faces,if_neg (by simp),sort,compBlock,
    show block (N++[b,c]) a (a+1) (j+2) 0=
      evens (N++[b,c]) a (a+1) (j+2)++[cap (N++[b,c]) a (a+1) (j+2)] by simp [block,pairs],stepE]
  simp only [List.length_cons,List.length_nil,List.range_succ_eq_map,List.map_cons,List.map_nil,
    List.map_map,Function.comp_apply,Nat.zero_add,List.take_zero,List.take_succ_cons,List.take_nil,
    core,List.append_assoc,List.singleton_append,Prod.mk.injEq]
  simp [face,cap,len,List.take_append,List.range'_1_concat,List.append_assoc,Nat.add_assoc]

#print axioms close2_cap_plan
#print axioms close2_extend
end LogicUnity.CrossRepo.DotRankWidthFiveReplay
