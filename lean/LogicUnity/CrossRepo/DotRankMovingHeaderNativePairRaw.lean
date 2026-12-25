import LogicUnity.CrossRepo.DotRankMovingHeaderRouteNative
import LogicUnity.CrossRepo.DotRankMovingHeaderNativePairTable

namespace LogicUnity.Lanes.AstraA7.Resumption.Frames.Saved.Tower.Nest.Activation.Uniform.Two.Param.Orbit.Anchored
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA2 LogicUnity.Lanes.AstraA7
open LogicUnity.CrossRepo RawBLPWellFormed RawOrderedCopy RawAffineTransient RawStableCopy
open RawStableFrontier RawCallOrder RawMacroLeaves RawTransientClosure RawCompletionPrefix
open RawReplicaSweep RawPersistentPrefix RawSpineCompletion
open LogicUnity.Lanes.AstraA
open DotRankWidthFiveReplay RoadRank.LinkFrame
open private stage_support from LogicUnity.Lanes.AstraA7.OrbitAllNativeStages
open private cap_M_case from LogicUnity.Lanes.AstraA7.OrbitRootedCapReplay

variable {X:DotNativeDonor} {o:Site} {C:List ℕ} {p:ℕ} {V S Z:Pat}

/-- A pair above a native balanced macro is not an unclassified
new rooted mark: it has two actual M calls, the second of which
inserts the skipped receiver predecessor into the native packet.
This works at arbitrary column arity. -/
theorem dot_native_pair_read
    (old:DotNativeDonor.real X Z) (pin:V.length+1=o.c) (eq:Z=V++S)
    (recv:rooted C.length o C S) (front:dotNativeWorld.top X<o.h)
    (size:X.older.length=C.length) (ad:o.c+S.length=p)
    (v:Valid (Z++[dotNativeRibbon X o C p,Stages.pair (C.headD o.c) p (p+1)]))
    (s:Stable (Z++[dotNativeRibbon X o C p,Stages.pair (C.headD o.c) p (p+1)])) :
    Branch (Z++[dotNativeRibbon X o C p,Stages.pair (C.headD o.c) p (p+1)])
      (fun _=>Z++[dotNativeRibbon X o C p]++proposedStage o (p::C) (p+1) 0) := by
  let b:=C.headD o.c
  let r:=dotNativeRibbon X o C p
  let r':=dotNativePairRibbon X o C p
  let Z':=Z++[r]
  have zp:Z.length+1=p:=by rw [eq,List.length_append];omega
  have oz:=o.ord
  have ci:o.c<p:=by have :=((rooted_usable _).rich recv).pos;omega
  have low:∀ a∈C,a<p:=by
    intro a ma
    cases C with
    | nil=>simp at ma
    | cons h C=>
      obtain ⟨_,old,A,D,ee,pin',_,q,_⟩:=recv
      rw [ee,List.length_append] at ad
      have :=q.1
      rcases List.mem_cons.mp ma with rfl|ma
      · omega
      · have :=old a ma;omega
  have base:o.c≤b:=by
    dsimp [b];cases C with
    | nil=>rfl
    | cons a C=>exact ((rooted_order recv).2.2 _ (by simp)).le
  have bp:b<p:=by
    dsimp [b];cases C with
    | nil=>exact ci
    | cons a C=>exact low _ (by simp)
  have oldBase:=X.mark.base_bound
  change X.mark.aims.headD X.mark.site.c<o.h at front
  have lOrd:=X.mark.site.ord
  have lb:∀ a∈X.older,a≤X.mark.aims.headD X.mark.site.c:=fun a ma=>X.mark.mem_bound (X.older_mem ma)
  have max:∀ a∈C,a≤b:=by
    intro a ma
    cases C with
    | nil=>simp at ma
    | cons z C=>
      rcases List.mem_cons.mp ma with rfl|ma
      · exact le_rfl
      · exact ((List.pairwise_cons.mp (rooted_order recv).2.1).1 _ ma).le
  have fit:Clear b p [r]:=by
    intro w hw
    obtain rfl:=List.mem_singleton.mp hw
    refine ⟨fun u hu=>?_,?_⟩
    · simp only [r,dotNativeRibbon,balancedRibbon,columns,columnNames,List.mem_append,List.mem_cons,
        List.mem_nil_iff,or_false,List.mem_reverse] at hu
      rcases hu with (((((rfl|rfl|rfl)|hh)|rfl)|rfl)|((rfl|rfl|rfl)|hh))|(rfl|rfl)
      all_goals try have :=X.mark.mem_bound X.src_mem
      all_goals try have :=X.mark.mem_bound X.dst_mem
      all_goals first | omega | (have :=lb _ hh;omega) | exact .inl (max _ hh)
    · have un:suitable r.1=false:=columns_balanced_even _ _ _ _ _ (by simp [columnNames,size])
      rw [un];simp
  have v1:Valid (Z++[r]++[Stages.pair b p (p+1)]):=by
    simpa only [List.append_assoc,List.singleton_append] using v
  have st1:Stable (Z++[r]++[Stages.pair b p (p+1)]):=by
    simpa only [List.append_assoc,List.singleton_append] using s
  have stZ':Stable Z':=stable_prefix v1 st1 (List.prefix_append ..)
  obtain ⟨k1,m1⟩:=pair_plain zp bp (by omega:p<p+1) (by omega:3≤p) rfl fit v1 stZ'
  have pairM:M (Z++[r]++[Stages.pair b p (p+1)])=some (Z'++[r']):=by
    simpa [Z',r',dotNativePairRibbon,dotNativePairMap,b,Nat.add_sub_cancel_left] using m1
  have v2:Valid (Z'++[r']):=M_valid v1 pairM
  have lay:=dot_native_pair_layout front ci low base
  have len:(columnNames X.mark.site X.older).length=((columnNames o C).map (dotNativePairMap o C p)).length:=by
    simp [columnNames,size]
  have lo':cutLo r'=X.source:=by
    rw [show r'=dotNativePairRibbon X o C p from rfl,lay,columns_cutLo _ _ _ _ _ len]
  have hi':cutHi r'=X.stop:=by
    rw [show r'=dotNativePairRibbon X o C p from rfl,lay,columns_cutHi _ _ _ _ _ len (by simp [columnNames])]
    rfl
  have hd':r'.1.headD 0=X.mark.site.h:=by
    rw [show r'=dotNativePairRibbon X o C p from rfl,lay]
    rfl
  have wide:7≤r'.1.length:=by
    rw [show r'=dotNativePairRibbon X o C p from rfl,lay,columns_width _ _ _ _ _ len]
    simp [columnNames];omega
  let l:=X.mark.site
  let L:=X.older
  let N:=stageNames l L
  let b0:=L.headD l.c
  let g:=CapMap r'
  have mapp:=dot_native_pair_columns (V:=V) recv size front ci low (rowAt_last v2).increasing
  obtain ⟨names,gb0⟩:=mapp
  change N.map g=stageNames o C at names
  change g b0=p at gb0
  have ⟨⟨U0,K,_,uPin,w,oldPre⟩,U,atU,srcPre⟩:=old
  have shape':X.mark.aims=(X.newer++[X.stop,X.source])++L:=by simpa [L,List.append_assoc] using X.shape
  rw [shape'] at w
  have oldStack:rooted (X.newer++[X.stop,X.source]++L).length l (X.newer++[X.stop,X.source]++L) K:=w
  obtain ⟨A,apre,oldRoot⟩:=rooted_drop_newer (X.newer++[X.stop,X.source]) oldStack
  have nlo:∀ a∈N,a<b0:=stageNames_low oldRoot
  have b0c:b0<X.source:=by
    dsimp [b0,L]
    cases B':X.older with
    | nil=>exact X.mark.earlier _ X.src_mem
    | cons a B=>
      have od:=X.mark.order
      rw [X.shape,B'] at od
      exact (List.pairwise_cons.mp ((List.pairwise_cons.mp (List.pairwise_append.mp od).2.1).2)).1 _ (by simp)
  have cpos:3≤X.source:=by have :=X.mark.earlier _ X.src_mem;omega
  have srcPre':U++(Stages.block N b0 X.source L.length 0++[])<+:Z':=by
    simpa [Z',proposedStage,N,b0,l,L] using srcPre.trans (List.prefix_append Z [r])
  have cutHi':cutHi r'=X.source+(Stages.block N b0 X.source L.length 0++[]).length:=by
    rw [hi',List.append_nil,Stages.size]
    have :=X.length
    change X.stop=X.source+(X.older.length+1+0)
    omega
  have before:U++Stages.block N b0 X.source L.length 0<+:Z'++[r']:=by
    simpa using srcPre'.trans (List.prefix_append ..)
  have srcV:Valid (U++Stages.block N b0 X.source L.length 0):=
    v2.prefix (List.prefix_of_prefix_length_le v2.starts before (by change 2≤(U++Stages.block N b0 X.source L.length 0).length; simp only [List.length_append];omega)) before
  have key:∀ a∈columnNames l L,a∈r'.1:=by
    intro a ma
    rw [show r'=dotNativePairRibbon X o C p from rfl,lay,columns]
    exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ ma)))
  have fitD:AdmittedBody r' (Stages.block N b0 X.source L.length 0++[]):=by
    intro q mq u mu
    simp only [List.append_nil] at mq
    have bd:=valid_suffix_bounds srcV rfl atU q mq u mu
    refine ⟨by rw [cutHi'];simpa only [List.append_nil] using bd,?_⟩
    rcases stage_support mq u mu with a|rfl|a
    · exact .inr (.inl (key _ (by rw [dot_column_split];simp [N,a])))
    · exact .inr (.inl (key _ (by rw [dot_column_split];simp [b0])))
    · exact .inr (.inr (lo'.symm ▸ a))
  have edgeP:predecessor Z' p=b:=
    (dot_native_ribbon_head X o C p).edge zp (List.prefix_refl _)
  have edgeB:predecessor Z' b=(stageNames o C).getD (C.length+1) 0:=
    dot_rooted_base_pred recv pin (by rw [←eq];exact List.prefix_append ..)
  let z:ℕ:=(stageNames o C).getD (C.length+1) 0
  have eZ:z=g (N.getD (L.length+1) 0):=by
    rw [←map_getD g _ (by simp [N,stageNames_len]),names]
    simp [z,L,size]
  have zb:z<b:=stageNames_low recv _ (by
    dsimp [z];rw [List.getD_eq_getElem _ _ (by simp [stageNames_len])]
    exact List.getElem_mem ..)
  have route:PredRoute Z' (g b0) [b] z:=by
    rw [gb0]
    exact ⟨edgeP,edgeB⟩
  have gI:g X.source=p+1:=by
    change CapMap r' X.source=p+1
    rw [←lo',(table_tail (rowAt_last v2)).1]
    simp [Z',zp]
  have base0:l.c≤b0:=by
    change l.c≤L.headD l.c
    cases e:L with
    | nil=>simp
    | cons a J=>
      have mem:L.headD l.c∈L:=by rw [e];simp
      simpa only [e] using ((rooted_order oldRoot).2.2 _ mem).le
  have hdlow:r'.1.headD 0≤b0:=by rw [hd'];change l.h≤b0;have :=l.ord;omega
  have rootM:=wide_native_route atU (stageNames_len l L) nlo b0c srcPre' lo' cutHi' cpos
    hdlow
    fitD (by simp [RowsFit]) v2 stZ' route eZ.le
  change M (Z'++[r'])=some (Z'++(Stages.block (N.map g++
      ([b].takeWhile (fun a=>decide (g (N.getD (L.length+1) 0)<a))).insertionSort (·≤·))
      (g b0) (g X.source) (L.length+([b].takeWhile (fun a=>decide (g (N.getD (L.length+1) 0)<a))).length) 0++_)) at rootM
  rw [←eZ,names,gb0,gI] at rootM
  simp [zb,L,size,stageNames_push,proposedStage,Z'] at rootM
  have m2:M (Z'++[r'])=some (Z'++proposedStage o (p::C) (p+1) 0):=by
    simpa [Z',b,proposedStage,stageNames_push,tr] using rootM
  have cp:=actual_table_copy srcPre' (lo'.trans atU.symm) (by omega) (by omega) fitD v2
  have k2:Raw.case (Z'++[r'])=.M:=cap_M_case (by simp [Z',zp];omega) wide cp
  have step1:RawCallOrder.StepR rawStep (Z'++[r']) (Z++[r]++[Stages.pair b p (p+1)]) :=
    ⟨0,by rw [rawStep,k1];exact pairM⟩
  have step2:RawCallOrder.StepR rawStep (Z'++proposedStage o (p::C) (p+1) 0) (Z'++[r']) :=
    ⟨0,by rw [rawStep,k2];exact m2⟩
  have br:Branch (Z++[r]++[Stages.pair b p (p+1)]) (fun _=>Z'++proposedStage o (p::C) (p+1) 0):=by
    refine ⟨fun _=>(Relation.TransGen.single step2).trans (Relation.TransGen.single step1),?_⟩
    rw [forall_const]
    exact (transRank k1 pairM).trans (transRank k2 m2)
  simpa only [List.append_assoc,List.singleton_append,Z',r,b] using br

#print axioms dot_native_pair_read
end LogicUnity.Lanes.AstraA7.Resumption.Frames.Saved.Tower.Nest.Activation.Uniform.Two.Param.Orbit.Anchored
