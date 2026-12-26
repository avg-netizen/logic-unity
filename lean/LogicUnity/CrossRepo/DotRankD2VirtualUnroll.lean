import LogicUnity.CrossRepo.DotRankD2VirtualReplacement

/-! Exact read of one loose macro alias layer, independent of any
rooted proof for its receiving stack. The latter is needed only
to discharge the direct leaf, not to perform the preceding reads. -/
namespace LogicUnity.Lanes.AstraA7.Resumption.Frames.Saved.Tower.Nest.Activation.Uniform.Two.Param.Orbit.Anchored.LinkFrame.DotD2Virtual
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA2 LogicUnity.Lanes.AstraA7 LogicUnity.Lanes.AstraA8
open LogicUnity.CrossRepo RawBLPWellFormed RawOrderedCopy RawAffineTransient RawStableCopy
open RawStableFrontier RawCallOrder RawMacroLeaves RawTransientClosure
open RawCompletionPrefix RawReplicaSweep RawPersistentPrefix RawSpineCompletion
open LogicUnity.Lanes.AstraA
open Packets Band
open private cap_M_case from LogicUnity.Lanes.AstraA7.OrbitRootedCapReplay

theorem loose_alias_read_layer {K:DotMacroClass} {X:DotAliasDonor K} {o:Site}
    {C:List ℕ} {p:ℕ} {V P:Pat}
    (pr:DotLooseAliasPrior X o) (size:X.older.length≤C.length)
    (ctx:o.real V) (pre:V<+:P) (pin:P.length+1=p)
    (v:Valid (P++[dotLooseAliasMacro X o C p]))
    (stable:Stable (P++[dotLooseAliasMacro X o C p])):
    ∃ s:Row×ℕ,K.mode o C p s ∧
      Raw.case (P++[dotLooseAliasMacro X o C p])=.M ∧
      M (P++[dotLooseAliasMacro X o C p])=some (P++[s]) := by
  let r:=dotLooseAliasMacro X o C p
  have st:Stable P:=stable_prefix v stable (List.prefix_append ..)
  have donor:=dot_loose_alias_per X V P (pr.real.real ctx) pre
  obtain ⟨V0,U,_,_,atU,pref⟩:=donor
  let l:=X.mark.site
  let L:=X.older
  let A:=(stageNames o C).take (L.length+2)
  let b:=C.headD o.c
  let g:=CapMap r
  have layout:r=columns (columnNames l L) (A++[b]) X.source [X.stop] p:=rfl
  have al:A.length=L.length+2:=by
    change ((stageNames o C).take (L.length+2)).length=L.length+2
    have ls:L.length≤C.length:=size
    rw [List.length_take,stageNames_len,Nat.min_eq_left (by omega)]
  have len:(columnNames l L).length=(A++[b]).length:=by simp [columnNames,al]
  have lo':cutLo r=X.source:=by rw [layout,columns_cutLo _ _ _ _ _ len]
  have hi':cutHi r=X.stop:=by rw [layout,columns_cutHi _ _ _ _ _ len (by simp)];rfl
  have hd':LogicUnity.Lanes.AstraA8.hd r=l.h:=by
    rw [layout,columns_head _ _ _ _ _ (by simp [columnNames])];rfl
  have p3:3≤X.source:=by have :=X.mark.earlier _ X.src_mem;have :=X.mark.site.ord.2.2;omega
  have zn:2≤P.length:=by
    have :=o.ord.2.2
    have k:=pref.length_le
    simp only [List.length_append,List.length_singleton] at k
    omega
  have wide:7≤r.1.length:=by rw [layout,columns_width _ _ _ _ _ len];simp [columnNames];omega
  have row:=rowAt_last v
  have img:(columnNames l L).map g=A++[b]:=by
    change (columnNames l L).map (CapMap r)=_
    rw [layout]
    exact columns_image _ _ _ _ _ len (layout ▸ row.increasing)
  rw [dot_column_split,List.map_append,List.map_singleton] at img
  obtain ⟨names,gb⟩:=List.append_inj img (by simp [stageNames_len,al])
  have base:g (L.headD l.c)=b:=List.singleton_inj.mp gb
  have keys:∀ u∈columnNames l L,u∈r.1:=by
    intro u hu
    rw [layout,columns]
    exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ hu)))
  have fit:AdmittedBody r [X.tile]:=by
    intro q mq u mu
    obtain rfl:=List.mem_singleton.mp mq
    obtain ⟨bound,a|a|a⟩:=X.support _ mu
    · exact ⟨by rwa [hi'],.inl (hd'.symm ▸ a)⟩
    · exact ⟨by rwa [hi'],.inr (.inl (keys _ a))⟩
    · exact ⟨by rwa [hi'],.inr (.inr (lo'.symm ▸ a))⟩
  have cp:=actual_table_copy pref (lo'.trans atU.symm) (by rw [hi'];have :=X.length;simp only [List.length_singleton];omega) (by omega) fit v
  have ca:=cap_M_case zn wide cp
  have su:suitable (mapRow g X.tile).1=false:=by simpa [mapRow,suitable] using K.even X.mode
  have ma:M (P++[r])=some (P++[mapRow g X.tile]):=by
    rw [M_attach v st cp]
    change some (P++Packets.attach (plan P r) P.length [mapRow g X.tile])=_
    simp [Packets.attach,su,Packets.faces,later_zero]
  have prior:Prior l o g:=pr.substitute g (fun u hu=>by change CapMap r u=u;rw [CapMap,if_pos (hd'.symm ▸ hu)])
  have tg:=table_tail row
  have gp:g X.source=p:=by rw [←lo'];exact tg.1.trans pin
  have mode:=K.rebase X.mode prior (lo' ▸ tg.2) size names base
  rw [gp] at mode
  exact ⟨mapRow g X.tile,mode,ca,ma⟩

/-- Any finite tower of alias layers arrives at a direct macro in
the same actual receiving prefix, preserving rank existence.
No independent rooted certificate is used for the receiving aims. -/
theorem loose_tower_unroll (n:ℕ) {o:Site} {C:List ℕ} {p:ℕ} {V P:Pat}
    {r:Row×ℕ} (mode:(dotLooseMacroTower n).mode o C p r)
    (ctx:o.real V) (pre:V<+:P) (pin:P.length+1=p)
    (vp:Valid (P++[r])) (stable:Stable (P++[r])) :
    ∃ s:Row×ℕ,DotLooseDirectMode o C p s ∧
      (s=r ∨ Branch (P++[r]) (fun _=>P++[s])) := by
  induction n generalizing r with
  | zero => exact ⟨r,mode,.inl rfl⟩
  | succ n ih =>
    change DotLooseAliasMode (dotLooseMacroTower n) o C p r at mode
    obtain ⟨X,pr,sz,rfl⟩:=mode
    obtain ⟨u,md,ca,ma⟩:=loose_alias_read_layer pr sz ctx pre pin vp stable
    have move:StepR rawStep (P++[u]) (P++[dotLooseAliasMacro X o C p]):=
      ⟨0,by rw [rawStep,ca];exact ma⟩
    have vq:=M_valid vp ma
    have sq:=raw_stable vp stable move
    have branch:Branch (P++[dotLooseAliasMacro X o C p]) (fun _=>P++[u]):=
      ⟨fun _=>.single move,by rw [forall_const];exact transRank ca ma⟩
    obtain ⟨s,direct,eq|more⟩:=ih md vq sq
    · subst s
      exact ⟨u,direct,.inr branch⟩
    · exact ⟨s,direct,.inr ⟨fun m=>(more.call m).trans (branch.call 0),
        (transRank ca ma).trans more.iff_rank⟩⟩

theorem loose_any_unroll {o:Site} {C:List ℕ} {p:ℕ} {V P:Pat} {r:Row×ℕ}
    (mode:DotLooseAnyMacroMode o C p r)
    (ctx:o.real V) (pre:V<+:P) (pin:P.length+1=p)
    (vp:Valid (P++[r])) (stable:Stable (P++[r])) :
    ∃ s:Row×ℕ,DotLooseDirectMode o C p s ∧ (s=r ∨ Branch (P++[r]) (fun _=>P++[s])) := by
  obtain ⟨n,m⟩:=mode
  exact loose_tower_unroll n m ctx pre pin vp stable

#print axioms loose_alias_read_layer
#print axioms loose_tower_unroll
end LogicUnity.Lanes.AstraA7.Resumption.Frames.Saved.Tower.Nest.Activation.Uniform.Two.Param.Orbit.Anchored.LinkFrame.DotD2Virtual
