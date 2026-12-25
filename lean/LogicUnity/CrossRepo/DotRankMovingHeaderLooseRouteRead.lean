import LogicUnity.CrossRepo.DotRankMovingHeaderLooseNativeWorld
import LogicUnity.CrossRepo.DotRankMovingHeaderRouteNative

namespace LogicUnity.Lanes.AstraA7.Resumption.Frames.Saved.Tower.Nest.Activation.Uniform.Two.Param.Orbit.Anchored
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA2 LogicUnity.Lanes.AstraA7
open LogicUnity.CrossRepo RawBLPWellFormed RawOrderedCopy RawAffineTransient RawStableCopy
open RawStableFrontier RawCallOrder RawMacroLeaves RawTransientClosure RawCompletionPrefix
open RawReplicaSweep RawPersistentPrefix RawSpineCompletion
open LogicUnity.Lanes.AstraA
open RoadRank.LinkFrame
open private stage_support from LogicUnity.Lanes.AstraA7.OrbitAllNativeStages
open private cap_M_case from LogicUnity.Lanes.AstraA7.OrbitRootedCapReplay

variable {X:DotNativeDonor} {o:Site} {C:List ℕ} {p:ℕ} {V S Z:Pat}

private theorem names_strict (w:rooted C.length o C S) :
    (stageNames o C).Pairwise (·<·) := by
  have oo:=o.ord
  have ord:C.reverse.Pairwise (·<·):=by
    apply List.pairwise_reverse.mpr
    exact (rooted_order w).2.1
  have whole:(columnNames o C).Pairwise (·<·):=by
    unfold columnNames
    apply List.pairwise_append.mpr
    refine ⟨by simp;omega,ord,?_⟩
    intro x mx y my
    have yy:=(rooted_order w).2.2 y (List.mem_reverse.mp my)
    simp at mx
    rcases mx with rfl|rfl|rfl <;> omega
  rw [dot_column_split] at whole
  exact (List.pairwise_append.mp whole).1

private theorem clip_all (T:List ℕ) (z:ℕ) (h:∀ a∈T,z<a) :
    T.takeWhile (fun u=>decide (z<u))=T := by
  induction T with
  | nil=>rfl
  | cons a T ih=>
    have ha:z<a:=h a (by simp)
    have ht:∀ u∈T,z<u:=fun u hu=>h u (by simp [hu])
    simp [ha,ih ht]

private theorem sort_reverse (T:List ℕ) (h:T.Pairwise (·<·)) :
    T.reverse.insertionSort (·≤·)=T :=
  List.Perm.eq_of_pairwise (fun _ _ _ _ a b=>Nat.le_antisymm a b)
    (List.pairwise_insertionSort ..) (h.imp Nat.le_of_lt)
    ((List.perm_insertionSort ..).trans (List.reverse_perm _))

/-- The macro is read with all omitted receiver marks restored at
once. Its actual M child is the native zero-stage at the complete
rooted stack, not a hypothetical unexpanded copy. -/
theorem dot_loose_route_macro_read
    (old:DotNativeDonor.looseReal X Z) (pin:V.length+1=o.c) (eq:Z=V++S)
    (recv:rooted C.length o C S) (front:dotNativeWorld.top X<o.h)
    (size:X.older.length≤C.length) (ad:o.c+S.length=p)
    (v:Valid (Z++[dotRouteMacro X o C p])) (s:Stable Z) :
    Branch (Z++[dotRouteMacro X o C p]) (fun _=>Z++proposedStage o C p 0) := by
  let r:=dotRouteMacro X o C p
  let b:=C.headD o.c
  let l:=X.mark.site
  let L:=X.older
  let N:=stageNames l L
  let b0:=L.headD l.c
  let g:=CapMap r
  let A:=(stageNames o C).take (L.length+2)
  let T:=(stageNames o C).drop (L.length+2)
  have zp:Z.length+1=p:=by rw [eq,List.length_append];omega
  have lay:r=columns (columnNames l L) (A++[b]) X.source [X.stop] p:=rfl
  have ⟨al,whole,path,above⟩:=dot_rooted_route_split (Z:=Z) recv pin (by rw [←eq]) L.length size
  change A.length=L.length+2 at al
  change A++T=stageNames o C at whole
  change PredRoute Z b T.reverse (A.getD (L.length+1) 0) at path
  change ∀ u∈T,A.getD (L.length+1) 0<u at above
  have ln:(columnNames l L).length=(A++[b]).length:=by simp [columnNames,al]
  have lo':cutLo r=X.source:=by rw [lay,columns_cutLo _ _ _ _ _ ln]
  have hi':cutHi r=X.stop:=by
    rw [lay,columns_cutHi _ _ _ _ _ ln (by simp)]
    rfl
  have hd':r.1.headD 0=l.h:=by rw [lay];rfl
  have wide:7≤r.1.length:=by rw [lay,columns_width _ _ _ _ _ ln];simp [columnNames];omega
  have row:=rowAt_last v
  have img:(columnNames l L).map g=A++[b]:=by
    change (columnNames l L).map (CapMap r)=_
    rw [lay]
    exact columns_image _ _ _ _ _ ln (lay ▸ row.increasing)
  rw [dot_column_split,List.map_append,List.map_singleton] at img
  obtain ⟨names,bb⟩:=List.append_inj img (by simp [N,stageNames_len,al])
  have gb0:g b0=b:=List.singleton_inj.mp bb
  obtain ⟨V0,U,_,_,atU,srcPre⟩:=old
  have nlo:∀ a∈N,a<b0:=by
    intro u mu
    change u∈stageNames l L at mu
    change u<L.headD l.c
    have ord:L.Pairwise (fun a b=>b<a):=by
      have e:=X.mark.order
      rw [X.shape] at e
      exact (List.pairwise_cons.mp ((List.pairwise_cons.mp (List.pairwise_append.mp e).2.1).2)).2
    have earlier:∀ u∈L,l.c<u:=fun u hu=>X.mark.earlier _ (X.older_mem hu)
    have oo:=l.ord
    cases e:L with
    | nil=>
      rw [e] at mu
      change u<l.c
      simp [stageNames] at mu
      rcases mu with rfl|rfl <;> omega
    | cons h J=>
      rw [e] at mu ord earlier
      change u<h
      rw [stageNames_push] at mu
      have below:∀ v∈l.c::J.reverse,v<h:=by
        intro v mv
        rcases List.mem_cons.mp mv with rfl|mv
        · exact earlier _ (by simp)
        · exact (List.pairwise_cons.mp ord).1 _ (List.mem_reverse.mp mv)
      rcases List.mem_append.mp mu with mu|mu
      · simp only [stageNames,List.mem_append,List.mem_cons,List.mem_nil_iff,or_false] at mu
        rcases mu with (rfl|rfl)|mu
        · have :=earlier h (by simp);omega
        · have :=earlier h (by simp);omega
        · exact below _ (List.mem_of_mem_dropLast mu)
      · obtain rfl:=List.mem_singleton.mp mu
        cases J with
        | nil=>exact earlier h (by simp)
        | cons a J=>exact (List.pairwise_cons.mp ord).1 _ (by simp)
  have b0c:b0<X.source:=by
    dsimp [b0,L]
    cases e:X.older with
    | nil=>exact X.mark.earlier _ X.src_mem
    | cons a B=>
      have od:=X.mark.order
      rw [X.shape,e] at od
      exact (List.pairwise_cons.mp ((List.pairwise_cons.mp (List.pairwise_append.mp od).2.1).2)).1 _ (by simp)
  have cpos:3≤X.source:=by have :=X.mark.earlier _ X.src_mem;have :=X.mark.site.ord.2.2;omega
  have srcPre':U++(Stages.block N b0 X.source L.length 0++[])<+:Z:=by
    simpa [proposedStage,N,b0,l,L] using srcPre
  have cutHi':cutHi r=X.source+(Stages.block N b0 X.source L.length 0++[]).length:=by
    rw [hi',List.append_nil,Stages.size]
    have :=X.length
    change X.stop=X.source+(X.older.length+1+0)
    omega
  have before:U++Stages.block N b0 X.source L.length 0<+:Z++[r]:=by
    simpa using srcPre'.trans (List.prefix_append ..)
  have srcV:Valid (U++Stages.block N b0 X.source L.length 0):=
    v.prefix (List.prefix_of_prefix_length_le v.starts before
      (by change 2≤(U++Stages.block N b0 X.source L.length 0).length;simp only [List.length_append];omega)) before
  have key:∀ a∈columnNames l L,a∈r.1:=by
    intro a ma
    rw [lay,columns]
    exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ ma)))
  have fitD:AdmittedBody r (Stages.block N b0 X.source L.length 0++[]):=by
    intro q mq u mu
    simp only [List.append_nil] at mq
    have bd:=valid_suffix_bounds srcV rfl atU q mq u mu
    refine ⟨by rw [cutHi'];simpa only [List.append_nil] using bd,?_⟩
    rcases stage_support mq u mu with a|rfl|a
    · exact .inr (.inl (key _ (by rw [dot_column_split];simp [N,a])))
    · exact .inr (.inl (key _ (by rw [dot_column_split];simp [b0])))
    · exact .inr (.inr (lo'.symm ▸ a))
  let z:ℕ:=A.getD (L.length+1) 0
  have eZ:z=g (N.getD (L.length+1) 0):=by
    rw [←map_getD g _ (by simp [N,stageNames_len]),names]
  have rr:PredRoute Z (g b0) T.reverse z:=by rw [gb0];exact path
  have base0:l.c≤b0:=by
    change l.c≤L.headD l.c
    cases e:L with
    | nil=>simp
    | cons a J=>
      have mem:L.headD l.c∈L:=by rw [e];simp
      have k:= X.mark.earlier _ (X.older_mem mem)
      simpa only [e] using k.le
  have hdlow:r.1.headD 0≤b0:=by rw [hd'];have :=l.ord;omega
  have gI:g X.source=p:=by
    change CapMap r X.source=p
    rw [←lo',(table_tail row).1,zp]
  have clip:T.reverse.takeWhile (fun a=>decide (z<a))=T.reverse:=
    clip_all _ _ (by intro a ma;exact above _ (List.mem_reverse.mp ma))
  have sort:T.reverse.insertionSort (·≤·)=T:=sort_reverse T (by
    exact (names_strict recv).sublist (List.drop_sublist ..))
  have rootM:=wide_native_route atU (stageNames_len l L) nlo b0c srcPre' lo' cutHi' cpos hdlow
    fitD (by simp [RowsFit]) v s rr eZ.le
  change M (Z++[r])=some (Z++(Stages.block (N.map g++
      (T.reverse.takeWhile (fun a=>decide (g (N.getD (L.length+1) 0)<a))).insertionSort (·≤·))
      (g b0) (g X.source) (L.length+(T.reverse.takeWhile (fun a=>decide (g (N.getD (L.length+1) 0)<a))).length) 0++_)) at rootM
  rw [←eZ,clip,sort,names,whole,gb0,gI] at rootM
  have ln':L.length+T.reverse.length=C.length:=by
    have e:=congrArg List.length whole
    rw [List.length_append,al,stageNames_len] at e
    rw [List.length_reverse];omega
  rw [ln'] at rootM
  have m2:M (Z++[r])=some (Z++proposedStage o C p 0):=by
    simpa [proposedStage,b,tr] using rootM
  have cp:=actual_table_copy srcPre' (lo'.trans atU.symm) (by omega) (by omega) fitD v
  have p3:3≤p:=by have :=((rooted_usable _).rich recv).pos;have :=o.ord.2.2;omega
  have k2:Raw.case (Z++[r])=.M:=cap_M_case (by omega) wide cp
  refine ⟨fun _=>Relation.TransGen.single ⟨0,?_⟩,?_⟩
  · rw [rawStep,k2];exact m2
  · rw [forall_const]
    exact transRank k2 m2

#print axioms dot_loose_route_macro_read
end LogicUnity.Lanes.AstraA7.Resumption.Frames.Saved.Tower.Nest.Activation.Uniform.Two.Param.Orbit.Anchored
