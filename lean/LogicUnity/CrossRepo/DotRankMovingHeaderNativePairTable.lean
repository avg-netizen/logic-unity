import LogicUnity.CrossRepo.DotRankMovingHeaderNativeRibbon
import LogicUnity.CrossRepo.DotRankWidthFiveReplayPlain

namespace LogicUnity.Lanes.AstraA7.Resumption.Frames.Saved.Tower.Nest.Activation.Uniform.Two.Param.Orbit.Anchored
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA2 LogicUnity.Lanes.AstraA7
open LogicUnity.CrossRepo RawBLPWellFormed RawOrderedCopy RawAffineTransient RawStableCopy
open RawStableFrontier RawCallOrder RawMacroLeaves RawTransientClosure RawCompletionPrefix
open LogicUnity.Lanes.AstraA
open DotRankWidthFiveReplay

theorem dot_column_split (l:Site) (L:List ℕ) :
    columnNames l L=stageNames l L++[L.headD l.c] := by
  induction L with
  | nil=>rfl
  | cons a L ih=>
    rw [stageNames_push,←ih]
    simp [columnNames,List.reverse_cons,List.append_assoc]

theorem dot_rooted_base_pred {l:Site} {L:List ℕ} {V S Z:Pat}
    (w:rooted L.length l L S) (pin:V.length+1=l.c) (pr:V++S<+:Z) :
    predecessor Z (L.headD l.c)=(stageNames l L).getD (L.length+1) 0 := by
  cases L with
  | nil=>
    have pe:=((rooted_usable _).rich w).get.anchor.predecessor pin
    have p:0<l.c:=by have :=l.ord.2.2;omega
    have q:l.c-1<(V++S).length:=by
      have :=((rooted_usable _).rich w).pos;simp only [List.length_append];omega
    obtain ⟨W,e⟩:=pr
    rw [←e]
    change predecessor (V++S++W) l.c=l.b
    unfold predecessor at *
    rwa [List.getD_append _ _ _ _ q]
  | cons b L=>
    have e:predecessor Z b=L.headD l.c:=(rooted_edges w pin pr).1
    rw [stageNames_push]
    change predecessor Z b=(stageNames l L++[L.headD l.c]).getD ((b::L).length+1) 0
    rw [List.getD_append_right _ _ _ _ (by rw [stageNames_len];simp),stageNames_len]
    simp [e]

variable {X:DotNativeDonor} {o:Site} {C:List ℕ} {p:ℕ}

def dotNativePairMap (o:Site) (C:List ℕ) (p:ℕ) : ℕ→ℕ :=
  RawPairWords.att (C.headD o.c) p 1

def dotNativePairRibbon (X:DotNativeDonor) (o:Site) (C:List ℕ) (p:ℕ) : Row×ℕ :=
  mapRow (dotNativePairMap o C p) (dotNativeRibbon X o C p)

/-- The moved macro is still an actual equal-column table. The old
columns are fixed; the recipient's last named column moves to p. -/
theorem dot_native_pair_layout
    (front:dotNativeWorld.top X<o.h)
    (ci:o.c<p) (lo:∀ u∈C,u<p)
    (base:o.c≤C.headD o.c) :
    dotNativePairRibbon X o C p =
      columns (columnNames X.mark.site X.older)
        ((columnNames o C).map (dotNativePairMap o C p)) X.source [X.stop] (p+1) := by
  let b:=C.headD o.c
  have bp:b<p:=by
    dsimp [b];cases C with
    | nil=>exact ci
    | cons a C=>exact lo a (by simp)
  let g:=dotNativePairMap o C p
  have fix:∀ u,u<b→g u=u:=fun _ h=>if_pos h
  have gp:g p=p+1:=by
    change RawPairWords.att b p 1 p=p+1
    unfold RawPairWords.att
    split_ifs <;> omega
  have tg:Tail p g:=by
    refine ⟨by rw [gp];omega,fun u hu=>?_⟩
    rw [gp]
    change RawPairWords.att b p 1 u=u+(p+1-p)
    unfold RawPairWords.att
    split_ifs <;> omega
  change X.mark.aims.headD X.mark.site.c<o.h at front
  have bounds:∀ u∈columnNames X.mark.site X.older,u<b:=by
    intro u m
    have sitebound:=X.mark.base_bound
    have a:=X.mark.site.ord
    have oo:=o.ord
    simp only [columnNames,List.mem_append,List.mem_cons,List.mem_nil_iff,or_false,List.mem_reverse] at m
    rcases m with (rfl|rfl|rfl)|m
    all_goals first | omega | (have :=X.mark.mem_bound (X.older_mem m);omega)
  have source:X.source<b:=by have :=X.mark.mem_bound X.src_mem;have :=o.ord;omega
  have stop:X.stop<b:=by have :=X.mark.mem_bound X.dst_mem;have :=o.ord;omega
  unfold dotNativePairRibbon dotNativeRibbon balancedRibbon
  change mapRow g (columns (columnNames X.mark.site X.older) (columnNames o C) X.source [X.stop] p)=_
  have eq:(columnNames X.mark.site X.older).map g=columnNames X.mark.site X.older:=
    (List.map_congr_left (g:=id) (fun u m=>fix u (bounds _ m))).trans (List.map_id _)
  have rr:=List.singleton_inj.mp (columns_translate g (columnNames X.mark.site X.older) (columnNames o C) [X.stop] X.source p tg)
  change mapRow g (columns (columnNames X.mark.site X.older) (columnNames o C) X.source [X.stop] p)=_ at rr
  rw [eq,fix _ source,List.map_singleton,fix _ stop,gp] at rr
  exact rr

/-- Its recipient columns name the old prefix unchanged, with the
latest old cut b replaced by the actual new mark p. -/
theorem dot_native_pair_columns {V S:Pat}
    (recv:rooted C.length o C S) (size:X.older.length=C.length)
    (front:dotNativeWorld.top X<o.h)
    (ci:o.c<p) (lo:∀ u∈C,u<p)
    (inc:Increasing (dotNativePairRibbon X o C p).1) :
    let g:=CapMap (dotNativePairRibbon X o C p)
    (stageNames X.mark.site X.older).map g=stageNames o C ∧
      g (X.older.headD X.mark.site.c)=p := by
  intro g
  have base:o.c≤C.headD o.c:=by
    cases C with
    | nil=>rfl
    | cons a C=>exact ((rooted_order recv).2.2 _ (by simp)).le
  have bp:C.headD o.c<p:=by
    cases C with
    | nil=>exact ci
    | cons a C=>exact lo a (by simp)
  have layout:=dot_native_pair_layout front ci lo base
  have ln:(columnNames X.mark.site X.older).length=((columnNames o C).map (dotNativePairMap o C p)).length:=by
    simp [columnNames,size]
  have img: (columnNames X.mark.site X.older).map g=(columnNames o C).map (dotNativePairMap o C p):=by
    change (columnNames X.mark.site X.older).map (CapMap (dotNativePairRibbon X o C p))=_
    rw [layout]
    exact columns_image _ _ _ _ _ ln (layout ▸ inc)
  have old:(stageNames o C).map (dotNativePairMap o C p)=stageNames o C:=
    (List.map_congr_left (g:=id) (fun u m=>if_pos (stageNames_low recv _ m))).trans (List.map_id _)
  have new:dotNativePairMap o C p (C.headD o.c)=p:=by
    change RawPairWords.att (C.headD o.c) p 1 (C.headD o.c)=p
    rw [RawPairWords.att,if_neg (by omega),if_pos bp]
  rw [dot_column_split,dot_column_split,List.map_append,List.map_append,List.map_singleton,List.map_singleton,old,new] at img
  obtain ⟨a,b⟩:=List.append_inj img (by simp [stageNames_len,size])
  exact ⟨a,List.singleton_inj.mp b⟩

#print axioms dot_column_split
#print axioms dot_rooted_base_pred
#print axioms dot_native_pair_layout
#print axioms dot_native_pair_columns
end LogicUnity.Lanes.AstraA7.Resumption.Frames.Saved.Tower.Nest.Activation.Uniform.Two.Param.Orbit.Anchored
