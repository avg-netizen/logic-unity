import LogicUnity.CrossRepo.DotRankMovingHeaderRoute
import LogicUnity.CrossRepo.DotRankWidthFiveReplayManyFaces

/-! A moving wide column with any finite predecessor-route defect
writes the actual larger native root packet and the transported
entire tail.  No isolated fixed-seam normalization is assumed. -/
namespace LogicUnity.Lanes.AstraA7.Resumption.Frames.Saved.Tower.Nest.Activation.Uniform.Two.Param.Orbit.Anchored
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA2 LogicUnity.Lanes.AstraA7
open LogicUnity.CrossRepo RawBLPWellFormed RawOrderedCopy RawAffineTransient RawStableCopy
open RawStableFrontier RawCallOrder RawMacroLeaves RawTransientClosure RawCompletionPrefix
open LogicUnity.Lanes.AstraA
open Stages Packets Band RoadRank.LinkFrame DotRankWidthFiveReplay
open private skip from LogicUnity.Lanes.AstraA7.Packets

variable {Z U W : Pat} {t:R} {N:Row} {b c j z:ℕ} {C:List ℕ}

private theorem quiet_native (f:ℕ→R→Row) (i:ℕ) (B:Pat)
    (h:∀ k w,B[k]?=some w→suitable w.1=true→f (i+k) w=[]) :
    attach f i B=B := by
  induction B generalizing i with
  | nil=>rfl
  | cons a B ih=>
    have r:=ih (i+1) (fun k w e su=>by rw [show i+1+k=i+(k+1) by omega];exact h (k+1) w e su)
    by_cases su:suitable a.1=true
    · have e:=h 0 a rfl su
      rw [Nat.add_zero] at e
      simp [attach,su,e,faces,later_zero,r]
    · simp [attach,su,faces,later_zero,r]

/-- Exact wide-table native growth. A route of any finite length can
be supplied; the Stages.cap uses only the initial segment above its actual
mapped lower gap. All other rows in the arbitrary tail are copied
without completion, with their later-address shifts accounted for. -/
theorem wide_native_route
    (pin:U.length+1=c) (len:N.length=j+2) (lo:∀ a∈N,a<b) (bc:b<c)
    (pre:U++(Stages.block N b c j 0++W)<+:Z)
    (atLo:cutLo t=c) (atHi:cutHi t=c+(Stages.block N b c j 0++W).length)
    (pos:3≤c) (mv:t.1.headD 0≤b)
    (fit:AdmittedBody t (Stages.block N b c j 0++W))
    (tail:RowsFit b c (c+j+1) W)
    (v:Valid (Z++[t])) (s:Stable Z)
    (route:PredRoute Z (CapMap t b) C z)
    (stop:z≤CapMap t (N.getD (j+1) 0)) :
    let g:=CapMap t
    let T:=C.takeWhile (fun a=>decide (g (N.getD (j+1) 0)<a))
    M (Z++[t])=some
      (Z++(Stages.block (N.map g++T.insertionSort (·≤·)) (g b) (g c) (j+T.length) 0++
        (tr g W).map (laterRow (g c+j) T.length))) := by
  intro g T
  have row:=rowAt_last v
  obtain ⟨gc,tc⟩:=table_tail row
  rw [atLo] at gc tc
  change g c=Z.length+1 at gc
  have zn:2≤Z.length:=by have :=pre.length_le;simp only [List.length_append] at this;omega
  have vz:=v.prefix (List.prefix_of_prefix_length_le v.starts (List.prefix_append ..) zn) (List.prefix_append ..)
  have cp:=actual_table_copy pre (atLo.trans pin.symm) (by omega) (by omega) fit v
  change copied (Z++[t])=some (Z++tr g (Stages.block N b c j 0++W)) at cp
  have nm:(N.map g).length=j+2:=by rw [List.length_map,len]
  have mp:tr g (Stages.block N b c j 0)=Stages.block (N.map g) (g b) (g c) j 0:=stage_map N tc j 0
  rw [tr_add,mp] at cp
  have blk:(Stages.block N b c j 0)=Stages.evens N b c j++[Stages.cap N b c j]:=by simp [Stages.block,Stages.pairs]
  have blk':(Stages.block (N.map g) (g b) (g c) j 0)=
      Stages.evens (N.map g) (g b) (g c) j++[Stages.cap (N.map g) (g b) (g c) j]:=by simp [Stages.block,Stages.pairs]
  have ca:Stages.cap N b c j∈Stages.block N b c j 0++W:=by rw [blk];simp
  have bfit:Admitted t b:=fit _ ca _ (by simp [Stages.cap])
  have cfit:Admitted t c:=⟨by omega,.inr (.inr (by omega))⟩
  have lowMem:N.getD (j+1) 0∈N:=by
    rw [List.getD_eq_getElem _ _ (by omega)]
    exact List.getElem_mem ..
  have lowfit:Admitted t (N.getD (j+1) 0):=fit _ ca _ (List.mem_append_left _ (List.mem_append_left _ lowMem))
  have gLow:g (N.getD (j+1) 0)<g b:=
    apEntry_strict row.increasing row.step_pos row.step_fits (lo _ lowMem)
      (actual_table_entry lowfit) (actual_table_entry bfit)
  have gb:g b<g c:=apEntry_strict row.increasing row.step_pos row.step_fits bc
      (actual_table_entry bfit) (actual_table_entry cfit)
  have oldCap:Z.getD (cutLo t-1+(Z.length+j-Z.length)) ([],0)=Stages.cap N b c j:=by
    have h:U.length+j<(U++(Stages.block N b c j 0++W)).length:=by simp;omega
    have hz:=h.trans_le pre.length_le
    have idx:cutLo t-1+(Z.length+j-Z.length)=U.length+j:=by omega
    rw [idx,List.getD_eq_getElem _ _ hz]
    calc
      _=(U++(Stages.block N b c j 0++W))[U.length+j]'h:=(pre.getElem h).symm
      _=Stages.cap N b c j:=by
        rw [List.getElem_append_right (by omega)]
        simp only [Nat.add_sub_cancel_left]
        rw [List.getElem_append_left (by simp)]
        apply Option.some.inj
        rw [←List.getElem?_eq_getElem (by simp : j<(Stages.block N b c j 0).length),blk,List.getElem?_append_right (by simp [evens])]
        simp [evens]
  have move:moved t (gapHi (Stages.cap N b c j)):=by rw [(Stages.gap len b c).2];exact ⟨mv,by omega⟩
  have planCap:plan Z t (Z.length+j) (Stages.cap (N.map g) (g b) (g c) j)=T:=by
    unfold plan
    rw [oldCap,if_pos move,(Stages.gap nm (g b) (g c)).1,(Stages.gap nm (g b) (g c)).2,map_getD g _ (by omega)]
    exact inserted_of_route vz route stop gLow (by omega)
  have cp':copied (Z++[t])=some (Z++(Stages.evens (N.map g) (g b) (g c) j++
      Stages.cap (N.map g) (g b) (g c) j::tr g W)):=by
    rw [blk'] at cp
    simpa only [List.append_assoc,List.singleton_append] using cp
  have quiet:attach (plan Z t) (Z.length+j+1) (tr g W)=tr g W:=by
    apply quiet_native
    intro k w e su
    obtain ⟨r,er,rfl⟩:=List.getElem?_map .. ▸ e |> Option.map_eq_some_iff.mp
    have mem:=List.mem_of_getElem? er
    have sr:suitable r.1=true:=by simpa [mapRow,suitable] using su
    have ml:k<W.length:=(List.getElem?_eq_some_iff.mp er).1
    have old:Z.getD (cutLo t-1+(Z.length+j+1+k-Z.length)) ([],0)=r:=by
      have hh:U.length+(j+1+k)<(U++(Stages.block N b c j 0++W)).length:=by simp;omega
      have hz:=hh.trans_le pre.length_le
      have idx:cutLo t-1+(Z.length+j+1+k-Z.length)=U.length+(j+1+k):=by omega
      rw [idx,List.getD_eq_getElem _ _ hz]
      calc
        _=(U++(Stages.block N b c j 0++W))[U.length+(j+1+k)]'hh:=(pre.getElem hh).symm
        _=W[k]:=by
          rw [List.getElem_append_right (by omega)]
          simp only [Nat.add_sub_cancel_left]
          rw [List.getElem_append_right (by simp)]
          simp
        _=r:=(Option.some.inj (er.symm.trans (List.getElem?_eq_getElem ml))).symm
    have outside:c+j+1≤gapHi r:=(tail r mem).2 sr
    unfold plan
    rw [old,if_neg (fun h=>by have :=h.2;omega)]
  rw [M_attach v s cp',skip _ _ (Stages.inert_even nm (g b) (g c)),attach,
    if_pos (Stages.awake nm (g b) (g c)),show (Stages.evens (N.map g) (g b) (g c) j).length=j by simp [Stages.evens],
    planCap,quiet,show Z.length+j+1=g c+j by omega]
  rw [←List.append_assoc (Stages.evens (N.map g) (g b) (g c) j),root_faces_extend _ _ _ _ _ nm]

#print axioms wide_native_route
end LogicUnity.Lanes.AstraA7.Resumption.Frames.Saved.Tower.Nest.Activation.Uniform.Two.Param.Orbit.Anchored
