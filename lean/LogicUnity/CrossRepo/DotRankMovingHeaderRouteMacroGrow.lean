import LogicUnity.CrossRepo.DotRankMovingHeaderRouteMacro
import LogicUnity.CrossRepo.DotRankWidthFiveReplayPlain

namespace LogicUnity.Lanes.AstraA7.Resumption.Frames.Saved.Tower.Nest.Activation.Uniform.Two.Param.Orbit.Anchored
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA2 LogicUnity.Lanes.AstraA7
open LogicUnity.CrossRepo RawBLPWellFormed RawOrderedCopy RawAffineTransient RawStableCopy
open RawStableFrontier RawCallOrder RawMacroLeaves RawTransientClosure RawCompletionPrefix
open LogicUnity.Lanes.AstraA
open DotRankWidthFiveReplay

variable {X:DotNativeDonor} {o:Site} {C:List ℕ} {p q n:ℕ} {S Z:Pat}

private theorem route_base_le (w:rooted C.length o C S) :
    o.c≤C.headD o.c := by
  cases C with
  | nil=>rfl
  | cons a C=>exact ((rooted_order w).2.2 _ (by simp)).le

private theorem route_old_names (w:rooted C.length o C S)
    (front:dotNativeWorld.top X<o.h) :
    ∀ u∈columnNames X.mark.site X.older,u<C.headD o.c := by
  intro u m
  have base:=route_base_le w
  have oldBase:=X.mark.base_bound
  have oldOrd:=X.mark.site.ord
  have oo:=o.ord
  change X.mark.aims.headD X.mark.site.c<o.h at front
  simp only [columnNames,List.mem_append,List.mem_cons,List.mem_nil_iff,or_false,List.mem_reverse] at m
  rcases m with (rfl|rfl|rfl)|m
  all_goals first | omega | (have :=X.mark.mem_bound (X.older_mem m);omega)

theorem dot_route_macro_clear (w:rooted C.length o C S)
    (front:dotNativeWorld.top X<o.h) (bp:C.headD o.c<p)
    (sz:X.older.length≤C.length) :
    Clear (C.headD o.c) p [dotRouteMacro X o C p] := by
  intro r mr
  obtain rfl:=List.mem_singleton.mp mr
  have old:=route_old_names w front
  refine ⟨fun u hu=>?_,?_⟩
  · simp only [dotRouteMacro,columns,List.mem_append,List.mem_cons,List.mem_nil_iff,or_false] at hu
    rcases hu with (((m|rfl)|rfl)|(m|rfl))|(rfl|rfl)
    · exact .inl (old _ m).le
    · have e:=X.mark.mem_bound X.src_mem
      have base:=route_base_le w
      have oo:=o.ord
      change X.mark.aims.headD X.mark.site.c<o.h at front
      omega
    · have e:=X.mark.mem_bound X.dst_mem
      have base:=route_base_le w
      have oo:=o.ord
      change X.mark.aims.headD X.mark.site.c<o.h at front
      omega
    · exact .inl (stageNames_low w _ (List.mem_of_mem_take m)).le
    · exact .inl le_rfl
    · exact .inr le_rfl
    · exact .inr (by omega)
  · have ln:(columnNames X.mark.site X.older).length=
        ((stageNames o C).take (X.older.length+2)++[C.headD o.c]).length:=by
      simp [columnNames,List.length_take,stageNames_len,Nat.min_eq_left (by omega:X.older.length+2≤C.length+2)]
    rw [dotRouteMacro,columns_balanced_even _ _ _ _ _ ln]
    simp

/-- A relay across the defective macro preserves the old native
source and every old named column. It moves only the receiver base,
thereby adding one more omitted receiver mark to its route. -/
theorem dot_route_stage_move (w:rooted C.length o C S) (front:dotNativeWorld.top X<o.h)
    (bp:C.headD o.c<p) (sz:X.older.length≤C.length) (pn:p≤n) :
    tr (RawPairWords.att (C.headD o.c) p (n-p)) (dotRouteStage X o C p q)=
      dotRouteStage X o (p::C) n q := by
  let b:=C.headD o.c
  let g:=RawPairWords.att b p (n-p)
  let A:=(stageNames o C).take (X.older.length+2)
  have old:=route_old_names w front
  have fx:∀ u,u<b→g u=u:=fun _ h=>if_pos h
  have gb:g b=p:=by
    change RawPairWords.att b p (n-p) b=p
    unfold RawPairWords.att
    split_ifs <;> omega
  have gp:g p=n:=by
    change RawPairWords.att b p (n-p) p=n
    unfold RawPairWords.att
    split_ifs <;> omega
  have add:∀ k,g (p+k)=n+k:=by
    intro k
    change RawPairWords.att b p (n-p) (p+k)=n+k
    unfold RawPairWords.att
    split_ifs <;> omega
  have tg:Tail p g:=by
    refine ⟨by rw [gp];exact pn,fun u hu=>?_⟩
    rw [gp,show u=p+(u-p) by omega,add]
    omega
  have src:X.source<b:=by
    have e:=X.mark.mem_bound X.src_mem
    have o0:=o.ord
    have base:=route_base_le w
    change X.mark.aims.headD X.mark.site.c<o.h at front
    omega
  have dst:X.stop<b:=by
    have e:=X.mark.mem_bound X.dst_mem
    have o0:=o.ord
    have base:=route_base_le w
    change X.mark.aims.headD X.mark.site.c<o.h at front
    omega
  have fixOld:(columnNames X.mark.site X.older).map g=columnNames X.mark.site X.older:=
    (List.map_congr_left (g:=id) (fun u m=>fx u (old _ m))).trans (List.map_id _)
  have fixA:A.map g=A:=(List.map_congr_left (g:=id)
    (fun u m=>fx u (stageNames_low w _ (List.mem_of_mem_take m)))).trans (List.map_id _)
  have take':(stageNames o (p::C)).take (X.older.length+2)=A:=by
    rw [stageNames_push,List.take_append_of_le_length (by rw [stageNames_len];omega)]
  have mac:tr g [dotRouteMacro X o C p]=[dotRouteMacro X o (p::C) n]:=by
    unfold dotRouteMacro
    change tr g [columns (columnNames X.mark.site X.older) (A++[b]) X.source [X.stop] p]=_
    rw [columns_translate _ _ _ _ _ _ tg,fixOld,List.map_append,List.map_singleton,
      fixA,gb,fx _ src,gp,take']
    simp only [List.map_singleton,fx _ dst,List.headD_cons]
  unfold dotRouteStage
  rw [tr_add,mac]
  congr 1
  unfold Stages.pairs tr
  rw [List.range'_eq_map_range,List.range'_eq_map_range,List.map_map,List.map_map,List.map_map]
  apply List.map_congr_left
  intro k _
  simp only [Function.comp_apply,mapRow,Stages.pair,List.map_cons,List.map_nil,List.headD_cons]
  change ([g b,g p,g (p+1+k),g (p+1+k+1)],1)=_
  rw [gb,gp,show p+1+k=p+(1+k) by omega,add,show p+(1+k)+1=p+(1+k+1) by omega,add]
  simp [Nat.add_assoc]

/-- The final relay can be consumed over an arbitrary number of
previous relays and arbitrary omitted native columns. This is the
actual self-similar growth step needed for induction on relay count. -/
theorem dot_route_stage_grow (w:rooted C.length o C S)
    (front:dotNativeWorld.top X<o.h) (bp:C.headD o.c<p)
    (sz:X.older.length≤C.length) (pin:Z.length+1=p) (p3:3≤p)
    (v:Valid (Z++dotRouteStage X o C p q++[Stages.pair (C.headD o.c) p (p+1+q)]))
    (s:Stable (Z++dotRouteStage X o C p q)) :
    Raw.case (Z++dotRouteStage X o C p q++[Stages.pair (C.headD o.c) p (p+1+q)])=.M ∧
    M (Z++dotRouteStage X o C p q++[Stages.pair (C.headD o.c) p (p+1+q)])=
      some (Z++dotRouteStage X o C p q++dotRouteStage X o (p::C) (p+1+q) q) := by
  have fit:Clear (C.headD o.c) p (dotRouteStage X o C p q):=by
    intro r mr
    rcases List.mem_append.mp mr with a|a
    · exact dot_route_macro_clear w front bp sz _ a
    · obtain ⟨u,um,rfl⟩:=List.mem_map.mp a
      have bound:p+1≤u:=by
        have :=List.mem_range'.mp um
        omega
      simp [Stages.pair,suitable];omega
  obtain ⟨ca,ma⟩:=pair_plain pin bp (by omega:p<p+1+q) p3
    (by simp;omega) fit v s
  refine ⟨ca,?_⟩
  rw [show (dotRouteStage X o C p q).map (mapRow (RawPairWords.att (C.headD o.c) p (p+1+q-p)))=
      tr (RawPairWords.att (C.headD o.c) p (p+1+q-p)) (dotRouteStage X o C p q) from rfl,
      dot_route_stage_move w front bp sz (by omega)] at ma
  exact ma

#print axioms dot_route_macro_clear
#print axioms dot_route_stage_move
#print axioms dot_route_stage_grow
end LogicUnity.Lanes.AstraA7.Resumption.Frames.Saved.Tower.Nest.Activation.Uniform.Two.Param.Orbit.Anchored
