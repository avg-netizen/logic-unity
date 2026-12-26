import LogicUnity.CrossRepo.DotRankD2VirtualRoute

/-! The padded pair table may read any recursively certified
pair donor, including an arbitrarily deep moving alias. -/
namespace LogicUnity.Lanes.AstraA7.Resumption.Frames.Saved.Tower.Nest.Activation.Uniform.Two.Param.Orbit.Anchored.LinkFrame.DotD2Virtual
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA2 LogicUnity.Lanes.AstraA7 LogicUnity.Lanes.AstraA8
open LogicUnity.CrossRepo RawBLPWellFormed RawOrderedCopy RawAffineTransient RawStableCopy
open RawStableFrontier RawCallOrder RawMacroLeaves RawTransientClosure
open RawCompletionPrefix RawReplicaSweep RawPersistentPrefix RawSpineCompletion
open LogicUnity.Lanes.AstraA
open Packets Band
open private cap_M_case from LogicUnity.Lanes.AstraA7.OrbitRootedCapReplay

theorem aligned_map {L R:Row} {i j:ℕ} {f:ℕ→ℕ}
    (q:AlignedColumn L R i j) : AlignedColumn (L.map f) (R.map f) (f i) (f j) := by
  obtain ⟨k,h,g⟩:=q
  exact ⟨k,by simp [List.getElem?_map,h],by simp [List.getElem?_map,g]⟩

theorem padded_pair_read_any {K:DotPairClass} {X:DotPairDonor K} {o:Site} {V P:Pat}
    {b i a:ℕ} {L R:Row}
    (pr:DotPairPrior X o) (cb:o.c≤b) (bi:b< i) (ia:i<a)
    (ctx:o.real V) (pre:V<+:P) (pin:P.length+1=a)
    (len:L.length=R.length) (wide:2≤L.length) (head:L.headD 0=X.site.h)
    (hc:AlignedColumn L R X.site.h o.h) (lc:AlignedColumn L R X.site.b o.b)
    (bc:AlignedColumn L R X.base b) (ic:AlignedColumn L R X.root i)
    (v:Valid (P++[columns L R X.source [X.source+1] a]))
    (s:Stable (P++[columns L R X.source [X.source+1] a])) :
    Branch (P++[columns L R X.source [X.source+1] a]) (fun _=>P++[Stages.pair b i a]) := by
  let r:=columns L R X.source [X.source+1] a
  let g:=CapMap r
  have donor:=dot_pair_per X V P (pr.real.real ctx) pre
  obtain ⟨V0,U,_,_,atU,srcPre⟩:=donor
  have lo:cutLo r=X.source:=columns_cutLo _ _ _ _ _ len
  have hi:cutHi r=X.source+1:=by
    rw [show r=columns L R X.source [X.source+1] a from rfl,
      columns_cutHi _ _ _ _ _ len (by intro e;rw [len,e] at wide; simp at wide)]
    rfl
  have hdEq:LogicUnity.Lanes.AstraA8.hd r=X.site.h:=by
    rw [show r=columns L R X.source [X.source+1] a from rfl,
      columns_head _ _ _ _ _ (by intro e;rw [e] at wide;simp at wide),head]
  have source3:3≤X.source:=by have :=X.cb;have :=X.bi;have :=X.ia;have :=X.site.ord.2.2;omega
  have fit:AdmittedBody r [X.tile]:=by
    intro z mz u mu
    obtain rfl:=List.mem_singleton.mp mz
    obtain ⟨bound,m|m|m|m|m|m⟩:=K.support X.mode X.cb X.bi X.ia u mu
    · exact ⟨by rwa [hi],.inl (hdEq.symm ▸ m)⟩
    · refine ⟨by rwa [hi],.inr (.inl ?_)⟩
      rw [m];simp [r,columns,hc.left_mem]
    · refine ⟨by rwa [hi],.inr (.inl ?_)⟩
      rw [m];simp [r,columns,lc.left_mem]
    · refine ⟨by rwa [hi],.inr (.inl ?_)⟩
      rw [m];simp [r,columns,bc.left_mem]
    · refine ⟨by rwa [hi],.inr (.inl ?_)⟩
      rw [m];simp [r,columns,ic.left_mem]
    · exact ⟨by rwa [hi],.inr (.inr (lo.symm ▸ m))⟩
  have row:=rowAt_last v
  have img:L.map g=R:=columns_image _ _ _ _ _ len row.increasing
  have gh:g X.site.h=o.h:=hc.image img
  have gl:g X.site.b=o.b:=lc.image img
  have gb:g X.base=b:=bc.image img
  have gi:g X.root=i:=ic.image img
  have ga:g X.source=a:=by
    change CapMap r X.source=a
    rw [←lo,(table_tail row).1,pin]
  have prev:Stable P:=stable_prefix v s (List.prefix_append ..)
  have cp:=actual_table_copy srcPre (lo.trans atU.symm) (by rw [hi];simp;omega) (by omega) fit v
  have p2:2 ≤ P.length:=by have :=o.ord.2.2;omega
  have wide':7≤r.1.length:=by rw [columns_width _ _ _ _ _ len];simp;omega
  have ca:=cap_M_case p2 wide' cp
  have su:suitable (mapRow g X.tile).1=false:=by simpa [mapRow,suitable] using K.even X.mode
  have ma:M (P++[r])=some (P++[mapRow g X.tile]):=by
    rw [M_attach v prev cp]
    change some (P++Packets.attach (plan P r) P.length [mapRow g X.tile])=_
    simp [Packets.attach,su,Packets.faces,later_zero]
  have prior:Prior X.site o g:=pr.substitute g (fun u hu=>by
    change CapMap r u=u;rw [CapMap,if_pos (hdEq.symm ▸ hu)])
  have mode:=K.rebase X.mode prior gh gl (lo ▸ (table_tail row).2)
  rw [gb,gi,ga] at mode
  have call:RawCallOrder.StepR rawStep (P++[mapRow g X.tile]) (P++[r]):=
    ⟨0,by rw [rawStep,ca];exact ma⟩
  have vv:=M_valid v ma
  have ss:=raw_stable v s call
  rcases K.read mode cb bi ia ctx pre pin vv ss with equal|br
  · rw [equal] at ma
    exact ⟨fun _=>.single ⟨0,by rw [rawStep,ca];exact ma⟩,
      by rw [forall_const];exact transRank ca ma⟩
  · exact ⟨fun m=>(br.call m).trans (.single call),(transRank ca ma).trans br.iff_rank⟩

#print axioms aligned_map
#print axioms padded_pair_read_any
end LogicUnity.Lanes.AstraA7.Resumption.Frames.Saved.Tower.Nest.Activation.Uniform.Two.Param.Orbit.Anchored.LinkFrame.DotD2Virtual
