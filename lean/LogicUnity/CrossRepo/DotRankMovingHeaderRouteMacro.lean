import LogicUnity.CrossRepo.DotRankMovingHeaderRootedRoute

namespace LogicUnity.Lanes.AstraA7.Resumption.Frames.Saved.Tower.Nest.Activation.Uniform.Two.Param.Orbit.Anchored
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA2 LogicUnity.Lanes.AstraA7
open LogicUnity.CrossRepo RawBLPWellFormed RawOrderedCopy RawAffineTransient RawStableCopy
open RawStableFrontier RawCallOrder RawMacroLeaves RawTransientClosure RawCompletionPrefix
open LogicUnity.Lanes.AstraA

/-- The actual native donor world is projected into the *prior*
sample of the recipient, not merely the recipient arena. Thus every
old source column is strictly below the recipient's first header. -/
def DotNativePrior (x:DotNativeDonor) : Site→Prop
  | .start=>False
  | .up d=>View dotNativeWorld x d.M.world d.x

theorem dot_native_prior_initial {X:DotNativeDonor} {h b c:ℕ}
    (hh:dotNativeWorld.top X<h) (hb:h<b) (bc:b<c) :
    DotNativePrior X (.up (dotNativeDeck X hh hb bc)):=visit_view dot_native_per X []

theorem DotNativePrior.front {X:DotNativeDonor} {l:Site} (q:DotNativePrior X l) :
    dotNativeWorld.top X<l.h := by
  cases l with
  | start=>exact False.elim q
  | up d=>exact (View.size q).trans_lt d.hh

theorem DotNativePrior.real {X:DotNativeDonor} {l:Site} (q:DotNativePrior X l) :
    View dotNativeWorld X arena l := by
  cases l with
  | start=>exact False.elim q
  | up d=>exact (show View dotNativeWorld X d.M.world d.x from q).trans (prior_view d)

theorem DotNativePrior.map {X:DotNativeDonor} {l o:Site} {f:ℕ→ℕ}
    (q:DotNativePrior X l) (a:Across l o f) :
    ∃ Y:DotNativeDonor,DotNativeDonor.Mor X Y f ∧ DotNativePrior Y o := by
  cases l with
  | start=>exact False.elim q
  | up d=>
    cases o with
    | start=>exact False.elim a.prev
    | up e=>
      obtain ⟨y,m,v⟩:=a.prev
      obtain ⟨z,rel,projection⟩:=(show View dotNativeWorld X d.M.world d.x from q).back m
      exact ⟨z,rel,projection.trans v⟩

/-- A balanced native macro with any number of omitted newest
receiver columns. The last named column remains the newest actual
mark; the omissions are carried by predecessor routes, not hidden. -/
def dotRouteMacro (X:DotNativeDonor) (o:Site) (L:List ℕ) (p:ℕ) : Row×ℕ :=
  columns (columnNames X.mark.site X.older)
    ((stageNames o L).take (X.older.length+2)++[L.headD o.c])
    X.source [X.stop] p

def dotRouteStage (X:DotNativeDonor) (o:Site) (L:List ℕ) (p q:ℕ) : Pat :=
  [dotRouteMacro X o L p]++Stages.pairs (L.headD o.c) p (p+1) q

@[simp] theorem dot_route_stage_len (X:DotNativeDonor) (o:Site) (L:List ℕ) (p q:ℕ) :
    (dotRouteStage X o L p q).length=1+q:=by simp [dotRouteStage,Stages.pairs] <;> omega

theorem dot_route_macro_map {X Y:DotNativeDonor} {l o:Site} {L:List ℕ} {p:ℕ} {f:ℕ→ℕ}
    (m:DotNativeDonor.Mor X Y f) (a:Across l o f) (t:Tail p f) :
    tr f [dotRouteMacro X l L p]=[dotRouteMacro Y o (L.map f) (f p)] := by
  unfold dotRouteMacro
  rw [columns_translate _ _ _ _ _ _ t,columnNames_move m.stack.site,List.map_append,List.map_take,
    stageNames_map a,m.older,m.src,List.map_singleton,←headD_relocate a L]
  simp only [List.map_cons,List.map_nil,m.dst,←m.older,List.length_map]

theorem dot_route_stage_map {X Y:DotNativeDonor} {l o:Site} {L:List ℕ} {p:ℕ} {f:ℕ→ℕ}
    (m:DotNativeDonor.Mor X Y f) (a:Across l o f) (t:Tail p f) (q:ℕ) :
    tr f (dotRouteStage X l L p q)=dotRouteStage Y o (L.map f) (f p) q := by
  unfold dotRouteStage
  rw [tr_add,dot_route_macro_map m a t]
  congr 1
  unfold Stages.pairs tr
  rw [List.range'_eq_map_range,List.range'_eq_map_range,List.map_map,List.map_map,List.map_map]
  apply List.map_congr_left
  intro n _
  simp only [Function.comp_apply,mapRow,Stages.pair,List.map_cons,List.map_nil,←headD_relocate a L]
  rw [show p+1+n=p+(1+n) by omega,t.add,show p+(1+n)+1=p+(1+n+1) by omega,t.add]
  simp [Nat.add_assoc]

theorem dot_route_split_last (X:DotNativeDonor) (o:Site) (L:List ℕ) (p q:ℕ) :
    dotRouteStage X o L p (q+1)=
      dotRouteStage X o L p q++[Stages.pair (L.headD o.c) p (p+1+q)] := by
  simp [dotRouteStage,Stages.pairs,List.range'_1_concat,List.append_assoc]

#print axioms DotNativePrior.map
#print axioms dot_route_macro_map
#print axioms dot_route_stage_map
end LogicUnity.Lanes.AstraA7.Resumption.Frames.Saved.Tower.Nest.Activation.Uniform.Two.Param.Orbit.Anchored
