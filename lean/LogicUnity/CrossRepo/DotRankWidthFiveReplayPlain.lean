import LogicUnity.CrossRepo.DotRankWidthFiveReplayGrow

namespace LogicUnity.CrossRepo.DotRankWidthFiveReplay
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA2 LogicUnity.Lanes.AstraA7
open LogicUnity.CrossRepo RawBLPWellFormed RawOrderedCopy RawAffineTransient
open RawStableCopy RawPairEncoding RawPairWords Band Packets RawCompletionPrefix
open Stages RoadRank.LinkFrame
open private skip from LogicUnity.Lanes.AstraA7.Packets

private theorem attach_quiet (f : ℕ → R → Row) (i : ℕ) (B : Pat)
    (h : ∀ m w,B[m]?=some w→suitable w.1=true→f (i+m) w=[]):
    attach f i B=B := by
  induction B generalizing i with
  | nil=>rfl
  | cons a B ih=>
    have r:=ih (i+1) (fun m w e su=>by rw [show i+1+m=i+(m+1) by omega];exact h (m+1) w e su)
    by_cases su:suitable a.1=true
    · have e:=h 0 a rfl su
      rw [Nat.add_zero] at e
      simp [attach,su,e,faces,later_zero,r]
    · simp [attach,su,faces,later_zero,r]

/-- Plain relay across every supported block with no moved
suitable gap, irrespective of its lengths or individual
strides. In particular this covers all movable Clear blocks. -/
theorem pair_plain {H B:Pat} {b c a:ℕ} (hc:H.length+1=c)
    (bc:b<c) (ca:c<a) (c3:3≤c) (ha:c+B.length=a)
    (fit:LogicUnity.Lanes.AstraA7.Resumption.Frames.Saved.Tower.Nest.Activation.Uniform.Two.Param.Clear b c B) (v:Valid (H++B++[pair b c a])) (st:Stable (H++B)):
    Raw.case (H++B++[pair b c a])=.M∧
      M (H++B++[pair b c a])=some (H++B++B.map (mapRow (att b c (a-c)))) := by
  let Z:=H++B
  have zn:Z.length+1=a:=by simp [Z,List.length_append];omega
  have vz:Valid Z:=by
    have h:=v.dropLast (by simp;omega)
    rwa [List.dropLast_concat] at h
  have bd:=RawReplicaSweep.valid_suffix_bounds vz (U:=H) (B:=B) rfl hc
  rw [ha] at bd
  let g:=att b c (a-c)
  have mapok:optMap (fun r:R=>(ap r.1 (pair b c a).1 1).map (fun s=>(s,r.2))) B=some (B.map (mapRow g)):=by
    apply optMap_eq_map
    intro r hr
    rw [pair,ap_pair (by omega),optMap_eq_map (g:=g)
       (fun x hx=>apEntry_pair_keep bc ca (bd r hr x hx) ((fit r hr).1 x hx))]
    rfl
  have cp:copied (Z++[pair b c a])=some (Z++B.map (mapRow g)):=by
    simpa only [Z,List.append_nil,pair] using
      copied_block (pre:=H) (blk:=B) (mid:=[]) (t:=[b,c,a,a+1]) (l:=1)
        (by simp) hc (by change B.length=a-c;omega) (by simp;omega) mapok
  have az:2<Z.length:=by omega
  change Raw.case (Z++[pair b c a])=.M∧M (Z++[pair b c a])=some (Z++B.map (mapRow g))
  constructor
  · unfold Raw.case
    rw [if_neg (by simp;omega),cp,if_neg (by simp),pair,kind_concat (by omega)]
    simp
  have rest:attach (plan Z (pair b c a)) Z.length (B.map (mapRow g))=B.map (mapRow g):=by
    apply attach_quiet
    intro m w e su
    obtain ⟨r,er,rfl⟩:=List.getElem?_map .. ▸ e |> Option.map_eq_some_iff.mp
    have mr:=List.mem_of_getElem? er
    have sr:suitable r.1=true:=by simpa [mapRow,suitable] using su
    have at':Z.getD (c-1+m) ([],0)=r:=by
      change (H++B).getD (c-1+m) ([],0)=r
      rw [List.getD_append_right _ _ _ _ (by omega),show c-1+m-H.length=m by omega]
      simp [List.getD_eq_getElem?_getD,er]
    have cl:cutLo (pair b c a)=c:=rfl
    simp only [plan,cl,Nat.add_sub_cancel_left,at']
    exact if_neg (fun h=>by have :=(fit r mr).2 sr;exact (not_lt_of_ge this) h.2)
  rw [M_attach v st cp,rest]

/-- A close2 relay across the same kind of movable block
retains the intermediate pair and writes the ordinary
translated block. Unlike a native-root packet, no aim is
inserted because no suitable gap high is in the moved zone. -/
theorem close2_plain {H B:Pat} {b c a:ℕ} (hc:H.length+1=c)
    (bc:b<c) (ca:c<a) (c3:3≤c) (ha:c+B.length=a)
    (fit:LogicUnity.Lanes.AstraA7.Resumption.Frames.Saved.Tower.Nest.Activation.Uniform.Two.Param.Clear b c B)
    (v:Valid (H++B++[pair b c a,close2 b c a]))
    (st:Stable (H++B++[pair b c a])):
    let Z:=H++B++[pair b c a]
    Raw.case (Z++[close2 b c a])=.M∧
      M (Z++[close2 b c a])=some (Z++B.map (mapRow (move2 b c a))) := by
  intro Z
  have zn:Z.length=a:=by simp [Z,List.length_append];omega
  have vp:Valid (Z++[close2 b c a]):=by simpa [Z,List.append_assoc] using v
  have pre:H++B<+:Z++[close2 b c a]:=by simp [Z,List.append_assoc]
  have vz:Valid (H++B):=vp.prefix (List.prefix_of_prefix_length_le vp.starts pre (by change 2≤(H++B).length;simp [List.length_append];omega)) pre
  have bd:=RawReplicaSweep.valid_suffix_bounds vz (U:=H) (B:=B) rfl hc
  rw [ha] at bd
  let g:=move2 b c a
  have mapok:optMap (fun r:R=>(ap r.1 (close2 b c a).1 2).map (fun s=>(s,r.2))) B=some (B.map (mapRow g)):=by
    apply optMap_eq_map
    intro r hr
    unfold ap
    rw [if_neg (by change ¬(5<4∨c=0);omega)]
    rw [optMap_eq_map (g:=g) (fun x hx=>apEntry_close2 bc ca.le (bd r hr x hx) ((fit r hr).1 x hx))]
    rfl
  have cp:copied (Z++[close2 b c a])=some (Z++B.map (mapRow g)):=by
    simpa only [Z,close2] using
      copied_block (pre:=H) (blk:=B) (mid:=[pair b c a]) (t:=[b,c,a,a+1,a+2]) (l:=2)
        (by simp) hc (by change B.length=a-c;omega) (by change H.length+B.length+1≠1;omega) mapok
  constructor
  · unfold Raw.case
    rw [if_neg (by simp;omega),cp,if_neg (by simp),close2,kind_concat (by omega)]
    simp <;> omega
  have rest:attach (plan Z (close2 b c a)) Z.length (B.map (mapRow g))=B.map (mapRow g):=by
    apply attach_quiet
    intro m w e su
    obtain ⟨r,er,rfl⟩:=List.getElem?_map .. ▸ e |> Option.map_eq_some_iff.mp
    have mr:=List.mem_of_getElem? er
    have ml:m<B.length:=(List.getElem?_eq_some_iff.mp er).1
    have sr:suitable r.1=true:=by simpa [mapRow,suitable] using su
    have at':Z.getD (c-1+m) ([],0)=r:=by
      change (H++B++[pair b c a]).getD (c-1+m) ([],0)=r
      rw [List.getD_append _ _ _ _ (by simp;omega),List.getD_append_right _ _ _ _ (by omega),
        show c-1+m-H.length=m by omega]
      simp [List.getD_eq_getElem?_getD,er]
    have cl:cutLo (close2 b c a)=c:=rfl
    simp only [plan,cl,Nat.add_sub_cancel_left,at']
    exact if_neg (fun h=>by have :=(fit r mr).2 sr;exact (not_lt_of_ge this) h.2)
  rw [M_attach vp st cp,rest]

#print axioms pair_plain
#print axioms close2_plain
end LogicUnity.CrossRepo.DotRankWidthFiveReplay
