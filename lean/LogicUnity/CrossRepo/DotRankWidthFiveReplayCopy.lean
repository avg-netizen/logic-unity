import LogicUnity.CrossRepo.RoadRankThreeLeftDouble

namespace LogicUnity.CrossRepo.DotRankWidthFiveReplay

open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA2 LogicUnity.Lanes.AstraA7
open LogicUnity.CrossRepo RawBLPWellFormed RawOrderedCopy RawAffineTransient
open RawStableCopy RawPairEncoding RawPairWords Band Packets RawCompletionPrefix
open Stages RoadRank.LinkFrame
open private skip from LogicUnity.Lanes.AstraA7.Packets
open private stage_support from LogicUnity.Lanes.AstraA7.OrbitAllNativeStages

variable {b c a x j:ℕ}

def close2 (b c a : ℕ) : R := ([b,c,a,a+1,a+2],2)

def move2 (b c a x : ℕ) : ℕ :=
  if x < b then x else if x < c then a else x+(a+1-c)

def raise2 (b c k a x : ℕ) : ℕ :=
  if x < b then x else if x < c then a else if x < k then x+(a+1-c) else x+(a+1-c)+2

theorem apEntry_close2 (bc:b<c) (ca:c≤a) (hx:x≤a)
    (dom:x≤b∨c≤x) :
    apEntry (close2 b c a).1 2 x=some (move2 b c a x) := by
  have na:¬a<x:=by omega
  unfold apEntry close2 move2
  simp only [fromEnd,List.length_cons,List.length_nil,Nat.reduceAdd,Nat.reduceSub,
    List.getD_cons_zero,List.getD_cons_succ,List.headD_cons,if_neg na]
  by_cases xb:x<b
  · simp [xb]
  rw [if_neg xb,if_neg xb]
  by_cases xc:x<c
  · have eq:x=b:=by omega
    subst x
    simp [bc]
  simp [xc]
  omega

theorem move2_root (N:Row) (bc:b<c) (ca:c≤a) (lo:∀ x∈N,x<b) :
    (block N b c j 0).map (mapRow (move2 b c a))=block N a (a+1) j 0 := by
  let f:=move2 b c a
  have fb:f b=a:=by simp [f,move2,bc]
  have up (x:ℕ) (h:c≤x):f x=x+(a+1-c):=by simp [f,move2,show ¬x<b by omega,show ¬x<c by omega]
  have seg (m:ℕ):(List.range' c m).map f=List.range' (a+1) m:=by
    rw [List.range'_eq_map_range,List.range'_eq_map_range,List.map_map]
    apply List.map_congr_left
    intro x _
    simp only [Function.comp_apply,up _ (by omega:c≤c+x)]
    omega
  have same (A:Row) (h:∀ x∈A,x∈N):A.map f=A:=by
    conv_rhs=>rw [←List.map_id (l:=A)]
    apply List.map_congr_left
    intro x hx
    exact if_pos (lo x (h x hx))
  have E:(evens N b c j).map (mapRow f)=evens N a (a+1) j:=by
    unfold evens
    rw [List.map_map]
    apply List.map_congr_left
    intro m _
    simp [mapRow,face,same _ (fun _ h=>List.mem_of_mem_take h),fb,seg]
  have C:mapRow f (cap N b c j)=cap N a (a+1) j:=by
    simp [mapRow,cap,same N (fun _ h=>h),fb,seg]
  change (block N b c j 0).map (mapRow f)=_
  simp only [block,List.map_append,List.map_cons,E,C,pairs,List.range'_zero,List.map_nil]

/-- Literal copied packet (before completion) for every
number of old aims and every tail supported by the root and its base. -/
theorem close2_copy {H W:Pat} {N:Row} {b c j a:ℕ}
    (hc:H.length+1=c) (lo:∀ x∈N,x<b) (bc:b<c) (c3:3≤c)
    (fit:RowsFit b c (c+j+1) W) (ha:c+(j+1+W.length)=a)
    (v:Valid (H++block N b c j 0++W++[pair b c a,close2 b c a])) :
    let Z:=H++block N b c j 0++W++[pair b c a]
    copied (Z++[close2 b c a]) =
      some (Z++(block N a (a+1) j 0++W.map (mapRow (move2 b c a)))) := by
  intro Z
  let B:=block N b c j 0++W
  have zz:Z=H++B++[pair b c a]:=by simp [Z,B,List.append_assoc]
  have eq:(H++B).length+1=a:=by simp [B,List.length_append];omega
  have pre:H++B<+:H++block N b c j 0++W++[pair b c a,close2 b c a]:=by
    simpa [B,List.append_assoc] using List.prefix_append (H++B) [pair b c a,close2 b c a]
  have vz:Valid (H++B):=v.prefix (List.prefix_of_prefix_length_le v.starts pre (by change 2≤(H++B).length;omega)) pre
  have bd:=RawReplicaSweep.valid_suffix_bounds vz (U:=H) (B:=B) rfl hc
  have sz:c+B.length=a:=by simp [B,List.length_append];omega
  rw [sz] at bd
  have dom:∀ r∈B,∀ x∈r.1,x≤b∨c≤x:=by
    intro r hr x hx
    rcases List.mem_append.mp hr with h|h
    · rcases stage_support h x hx with h|h|h
      · exact .inl (lo x h).le
      · exact .inl h.le
      · exact .inr h
    · rcases (fit r h).1 x hx with h|h|h <;> omega
  have mapok:optMap (fun r:R=>(ap r.1 (close2 b c a).1 2).map (fun s=>(s,r.2))) B=
      some (B.map (mapRow (move2 b c a))) := by
    apply optMap_eq_map
    intro r hr
    unfold ap
    rw [if_neg (by change ¬(5<4∨c=0);omega)]
    rw [optMap_eq_map (g:=move2 b c a) (fun x hx=>apEntry_close2 bc (by omega) (bd r hr x hx) (dom r hr x hx))]
    rfl
  have cp:=copied_block (pre:=H) (blk:=B) (mid:=[pair b c a])
    (t:=(close2 b c a).1) (l:=2) (by simp [close2])
    (by simpa [close2,fromEnd] using hc)
    (by change B.length=a-c;omega)
    (by change H.length+B.length+1≠1;omega) mapok
  rw [zz]
  simpa [close2,B,List.map_append,move2_root N bc (by omega:c≤a) lo,List.append_assoc] using cp

#print axioms apEntry_close2
#print axioms move2_root
#print axioms close2_copy
end LogicUnity.CrossRepo.DotRankWidthFiveReplay
