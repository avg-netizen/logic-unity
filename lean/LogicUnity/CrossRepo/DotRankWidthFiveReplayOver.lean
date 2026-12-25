import LogicUnity.CrossRepo.DotRankWidthFiveReplayManyFaces

namespace LogicUnity.CrossRepo.DotRankWidthFiveReplay
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA2 LogicUnity.Lanes.AstraA7
open LogicUnity.CrossRepo RawBLPWellFormed RawOrderedCopy RawAffineTransient
open RawStableCopy RawPairEncoding RawPairWords Band Packets RawCompletionPrefix
open Stages RoadRank.LinkFrame
open private skip from LogicUnity.Lanes.AstraA7.Packets
open private stage_support from LogicUnity.Lanes.AstraA7.OrbitAllNativeStages

variable {b c a k x j:ℕ}

/-- An arbitrary intervening history separates the end
a of a donor and the new receiver k. -/
def closeOver (b c a k:ℕ):R:=([b,c,a,k,k+1],2)

def moveOver (b c a k x:ℕ):ℕ:=if x<b then x else if x<c then a else x+(k-c)

def raiseOver (b c a k e m x:ℕ):ℕ:=
  if x<b then x else if x<c then a else if x<e then x+(k-c) else x+(k-c)+m

theorem apEntry_over (bc:b<c) (ca:c≤a) (ak:a<k) (hx:x≤a)
    (dom:x≤b∨c≤x) : apEntry (closeOver b c a k).1 2 x=some (moveOver b c a k x) := by
  have na:¬a<x:=by omega
  unfold apEntry closeOver moveOver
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

theorem moveOver_root (N:Row) (bc:b<c) (ck:c≤k) (lo:∀ x∈N,x<b):
    (block N b c j 0).map (mapRow (moveOver b c a k))=block N a k j 0:=by
  let f:=moveOver b c a k
  have fb:f b=a:=by simp [f,moveOver,bc]
  have up (x:ℕ) (h:c≤x):f x=x+(k-c):=by simp [f,moveOver,show ¬x<b by omega,show ¬x<c by omega]
  have seg (m:ℕ):(List.range' c m).map f=List.range' k m:=by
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
  have E:(evens N b c j).map (mapRow f)=evens N a k j:=by
    unfold evens
    rw [List.map_map]
    apply List.map_congr_left
    intro m _
    simp [mapRow,face,same _ (fun _ h=>List.mem_of_mem_take h),fb,seg]
  have C:mapRow f (cap N b c j)=cap N a k j:=by
    simp [mapRow,cap,same N (fun _ h=>h),fb,seg]
  change (block N b c j 0).map (mapRow f)=_
  simp only [block,List.map_append,List.map_cons,E,C,pairs,List.range'_zero,List.map_nil]

private theorem quietOver (f:ℕ→R→Row) (i:ℕ) (B:Pat)
    (h:∀ m w,B[m]?=some w→suitable w.1=true→f (i+m) w=[]):
    attach f i B=B:=by
  induction B generalizing i with
  | nil=>rfl
  | cons a B ih=>
    have r:=ih (i+1) (fun m w e su=>by rw [show i+1+m=i+(m+1) by omega];exact h (m+1) w e su)
    by_cases su:suitable a.1=true
    · have e:=h 0 a rfl su
      rw [Nat.add_zero] at e
      simp [attach,su,e,faces,later_zero,r]
    · simp [attach,su,faces,later_zero,r]

/-- Full-chain relay over an arbitrary middle history.
The literal result inserts the complete predecessor
chain from a down to the old gap, in increasing order,
and raises the old tail by the exact number inserted.
The two-aim result is the special case with a single pair
as middle history. -/
theorem over_grow {H W V:Pat} {N:Row} {b c j a k:ℕ}
    (hc:H.length+1=c) (len:N.length=j+2) (lo:∀ x∈N,x<b) (bc:b<c) (c3:3≤c)
    (fit:RowsFit b c (c+j+1) W) (ha:c+(j+1+W.length)=a)
    (hk:a+V.length=k) (ak:a<k)
    (v:Valid (H++block N b c j 0++W++V++[closeOver b c a k]))
    (st:Stable (H++block N b c j 0++W++V)):
    let Z:=H++block N b c j 0++W++V
    let T:=inserted Z (N.getD (j+1) 0) a
    Raw.case (Z++[closeOver b c a k])=.M∧
      M (Z++[closeOver b c a k])=some
        (Z++(block (N++T.insertionSort (·≤·)) a k (j+T.length) 0++
          W.map (mapRow (raiseOver b c a k (c+j+1) T.length)))) := by
  intro Z T
  let Z0:=H++block N b c j 0
  let B:=block N b c j 0++W
  let g:=moveOver b c a k
  have Z':Z=H++B++V:=by simp [Z,B,List.append_assoc]
  have z0:Z0.length+1=c+j+1:=by simp [Z0,List.length_append];omega
  have zlen:Z.length+1=k:=by simp [Z,List.length_append];omega
  have sz:c+B.length=a:=by simp [B,List.length_append];omega
  have pre:H++B<+:Z++[closeOver b c a k]:=by rw [Z'];simp [List.append_assoc]
  have vz:Valid (H++B):=v.prefix (List.prefix_of_prefix_length_le v.starts pre (by
    change 2≤(H++B).length
    simp [B,List.length_append];omega)) pre
  have bd:=RawReplicaSweep.valid_suffix_bounds vz (U:=H) (B:=B) rfl hc
  rw [sz] at bd
  have dom:∀ r∈B,∀ x∈r.1,x≤b∨c≤x:=by
    intro r hr x hx
    rcases List.mem_append.mp hr with h|h
    · rcases stage_support h x hx with h|h|h
      · exact .inl (lo x h).le
      · exact .inl h.le
      · exact .inr h
    · rcases (fit r h).1 x hx with h|h|h <;> omega
  have mapok:optMap (fun r:R=>(ap r.1 (closeOver b c a k).1 2).map (fun s=>(s,r.2))) B=
      some (B.map (mapRow g)):=by
    apply optMap_eq_map
    intro r hr
    unfold ap
    rw [if_neg (by change ¬(5<4∨c=0);omega)]
    rw [optMap_eq_map (g:=g) (fun x hx=>apEntry_over bc (by omega) ak (bd r hr x hx) (dom r hr x hx))]
    rfl
  have cp:=copied_block (pre:=H) (blk:=B) (mid:=V) (t:=(closeOver b c a k).1) (l:=2)
    (by simp [closeOver]) (by simpa [closeOver,fromEnd] using hc)
    (by change B.length=a-c;omega)
    (by omega) mapok
  have cp':copied (Z++[closeOver b c a k])=some
      (Z++(evens N a k j++cap N a k j::W.map (mapRow g))) := by
    rw [Z']
    have eq : B.map (mapRow g)=evens N a k j++cap N a k j::W.map (mapRow g):=by
      rw [show B=block N b c j 0++W from rfl,List.map_append,show (block N b c j 0).map (mapRow g)=block N a k j 0 from moveOver_root N bc (by omega:c≤k) lo]
      simp only [block,pairs,List.range'_zero,List.map_nil,List.cons_append,List.append_assoc,List.singleton_append,List.nil_append]
    rw [eq] at cp
    exact cp
  constructor
  · unfold Raw.case
    rw [if_neg (by simp;omega),cp',if_neg (by simp),closeOver,kind_concat (by omega)]
    simp <;> omega
  have el:(evens N a k j).length=j:=by simp [evens]
  have atJ:Z.getD (c-1+j) ([],0)=cap N b c j:=by
    rw [Z',List.getD_append _ _ _ _ (by simp [B];omega),List.getD_append_right _ _ _ _ (by omega),
      show c-1+j-H.length=j by omega]
    unfold B block
    rw [List.getD_append _ _ _ _ (by simp [evens])]
    simp [evens,List.getD_eq_getElem?_getD]
  have cl:cutLo (closeOver b c a k)=c:=rfl
  have mv:moved (closeOver b c a k) b:=⟨le_rfl,bc⟩
  have P:plan Z (closeOver b c a k) (Z.length+j) (cap N a k j)=T:=by
    simp only [plan,cl,Nat.add_sub_cancel_left,atJ,(gap len b c).2,if_pos mv,(gap len a k).1,(gap len a k).2,T]
  have rest:attach (plan Z (closeOver b c a k)) (Z.length+j+1) (W.map (mapRow g))=W.map (mapRow g):=by
    apply quietOver
    intro m w e su
    obtain ⟨r,er,rfl⟩:=List.getElem?_map .. ▸ e |> Option.map_eq_some_iff.mp
    have mr:=List.mem_of_getElem? er
    have ml:m<W.length:=(List.getElem?_eq_some_iff.mp er).1
    have sr:suitable r.1=true:=by simpa [mapRow,suitable] using su
    have at':Z.getD (c-1+(j+1+m)) ([],0)=r:=by
      rw [Z',List.getD_append _ _ _ _ (by simp [B];omega),
        show H++B=Z0++W by simp [Z0,B,List.append_assoc],List.getD_append_right _ _ _ _ (by omega),
        show c-1+(j+1+m)-Z0.length=m by omega]
      simp [List.getD_eq_getElem?_getD,er]
    simp only [plan,cl,show Z.length+j+1+m-Z.length=j+1+m by omega,at']
    exact if_neg (fun h=>by have lt:=h.2;rw [cl] at lt;have :=(fit r mr).2 sr;omega)
  rw [M_attach v st cp',skip _ _ (inert_even len a k),attach,if_pos (awake len a k),el,P,rest]
  have bumped:(W.map (mapRow g)).map (laterRow (Z.length+j+1) T.length)=
      W.map (mapRow (raiseOver b c a k (c+j+1) T.length)):=by
    rw [List.map_map]
    apply List.map_congr_left
    intro r hr
    simp only [Function.comp_apply,laterRow,mapRow,List.map_map,Prod.mk.injEq,and_true]
    apply List.map_congr_left
    intro x hx
    simp only [Function.comp_apply,bump,g,moveOver,raiseOver]
    rcases (fit r hr).1 x hx with h|h|h <;> split_ifs <;> omega
  rw [bumped,show Z.length+j+1=k+j by omega]
  change some (Z++(evens N a k j++(faces (cap N a k j) (k+j) T++
    W.map (mapRow (raiseOver b c a k (c+j+1) T.length)))))=_
  rw [←List.append_assoc (evens N a k j),root_faces_extend _ _ _ _ _ len]

#print axioms apEntry_over
#print axioms moveOver_root
#print axioms over_grow
end LogicUnity.CrossRepo.DotRankWidthFiveReplay
