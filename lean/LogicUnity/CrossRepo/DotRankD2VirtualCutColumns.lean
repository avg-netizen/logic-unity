import LogicUnity.CrossRepo.DotRankD2VirtualCutReplay

/-! Native prepared columns over independently rooted older aims,
ending at a FLEXIBLE terminal root. A rank proof for the terminal
root is not needed for these earlier donor reads. -/
namespace LogicUnity.Lanes.AstraA7.Resumption.Frames.Saved.Tower.Nest.Activation.Uniform.Two.Param.Orbit.Anchored.LinkFrame.DotD2Virtual
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA2 LogicUnity.Lanes.AstraA7 LogicUnity.Lanes.AstraA8
open LogicUnity.CrossRepo RawBLPWellFormed RawOrderedCopy RawAffineTransient RawStableCopy
open RawStableFrontier RawCallOrder RawMacroLeaves RawTransientClosure
open LogicUnity.Lanes.AstraA
open private balanced_head from LogicUnity.Lanes.AstraA7.OrbitPreparedColumns

def CutStackPrior (X:StackMark) : Site → Prop
  | .start=>False
  | .up d=>View cutStackWorld X d.M.world d.x

theorem CutStackPrior.front {X:StackMark} {l:Site} (q:CutStackPrior X l) :
    cutStackWorld.top X<l.h := by
  cases l with
  | start=>exact False.elim q
  | up d=>exact (View.size q).trans_lt d.hh

theorem CutStackPrior.real {X:StackMark} {l:Site} (q:CutStackPrior X l) :
    View cutStackWorld X arena l := by
  cases l with
  | start=>exact False.elim q
  | up d=>exact (show View cutStackWorld X d.M.world d.x from q).trans (prior_view d)

theorem CutStackPrior.rebase {X:StackMark} {l o:Site} {f:ℕ → ℕ}
    (q:CutStackPrior X l) (a:Prior l o f) :
    ∃ Y:StackMark,StackMap X Y f ∧ CutStackPrior Y o := by
  cases l with
  | start=>exact False.elim q
  | up d=>
    cases o with
    | start=>exact False.elim a
    | up e=>
      obtain ⟨y,m,v⟩:=a
      obtain ⟨z,rel,projection⟩:=(show View cutStackWorld X d.M.world d.x from q).back m
      exact ⟨z,rel,projection.trans v⟩

theorem CutStackPrior.substitute {X:StackMark} {o:Site} (q:CutStackPrior X o)
    (f:ℕ → ℕ) (fix:∀ u,u<X.site.h → f u=u) : Prior X.site o f := by
  cases o with
  | start=>exact False.elim q
  | up d=>
    exact prior_substitution (f:=id) (s:=f) (Across.fixed X.site (fun _ _=>rfl))
      ((cut_stack_forget X).trans q) fix

theorem cut_balanced_sound {X:StackMark} {o:Site} {S:Pat} {H B C:List ℕ} {i j p:ℕ}
    (pr:CutStackPrior X o) (shape:X.aims=H++j::i::B) (size:B.length=C.length)
    (recv:rooted C.length o C S) (ad:o.c+S.length=p) :
    AnchorSound o (S++[balancedRibbon X.site o B C i j p]) := by
  let l:=X.site
  have ord:=X.order
  rw [shape] at ord
  have ij:i<j:=(List.pairwise_cons.mp (List.pairwise_append.mp ord).2.1).1 _ (by simp)
  have stop:=pr.front
  have jh:j<o.h:=(X.mem_bound (by simp [shape] : j∈X.aims)).trans_lt stop
  have lc:l.c< i:=X.earlier _ (by simp [shape])
  have oo:=o.ord
  have sl:X.site.c<o.h:=X.base_bound.trans_lt stop
  have sh:=X.site.ord.1
  have sb:=X.site.ord.2.1
  have rp:o.c<p:=by have :=((rooted_usable _).rich recv).pos;omega
  let r:=balancedRibbon l o B C i j p
  have ln:(columnNames l B).length=(columnNames o C).length:=by simp [columnNames,size]
  have uns:suitable r.1=false:=columns_balanced_even _ _ _ _ _ ln
  have hs:=((rooted_usable _).rich recv).get
  refine ⟨hs.anchor.append _,?_,?_,?_⟩
  · intro z hz
    rcases List.mem_append.mp hz with yes|yes
    · exact hs.safe _ yes
    obtain rfl:=List.mem_singleton.mp yes
    refine ⟨fun u hu=>?_,by rw [uns];simp⟩
    simp only [r,balancedRibbon,columns,columnNames,List.mem_append,List.mem_cons,List.mem_nil_iff,
      or_false,List.mem_reverse] at hu
    rcases hu with (((((rfl|rfl|rfl)|m)|rfl)|rfl)|((rfl|rfl|rfl)|m))|(rfl|rfl)
    all_goals try omega
    · have uJ:u≤cutStackWorld.top X:=X.mem_bound (by simp [shape,m])
      exact .inl (uJ.trans stop.le)
    · have ru:o.c<u:=(rooted_order recv).2.2 _ m
      exact .inr (oo.2.1.le.trans ru.le)
  · intro z hz su
    rcases List.mem_append.mp hz with yes|yes
    · exact hs.high _ yes su
    obtain rfl:=List.mem_singleton.mp yes
    rw [uns] at su;contradiction
  apply ready_step
  intro V ctx pin valid stable
  rw [←List.append_assoc] at valid stable
  let Z:=V++S
  have stableZ:Stable Z:=stable_prefix valid stable (List.prefix_append ..)
  have realized:StackMark.cutReal X V:=pr.real.real ctx
  obtain ⟨U,W,_,uPin,w,atJ,oldPre⟩:=cut_interval realized shape
  have pold:U++W<+:Z:=oldPre.trans (List.prefix_append V S)
  obtain ⟨D,_,branch,next⟩:=terminal_column_replay w atJ recv pold uPin pin size
    (by rfl : j=([j]:List ℕ).headD o.h) r rfl valid stableZ (pr.substitute)
  exact ⟨_,by rw [←List.append_assoc];exact branch,
    fun _=>⟨S++tr (CapMap r) D,List.append_assoc ..,(rooted_usable _).rich next⟩⟩

theorem cut_balanced_allows {X:StackMark} {o:Site} {H B C:List ℕ} {i j p:ℕ}
    (pr:CutStackPrior X o) (shape:X.aims=H++j::i::B) (size:B.length=C.length) :
    Allows (rooted C.length) o C p [balancedRibbon X.site o B C i j p] := by
  refine ⟨by simp,fun e f a t _ _ S ad recv=>?_⟩
  obtain ⟨Y,m,view⟩:=pr.rebase a.prev
  have sh:Y.aims=H.map f++(f j)::(f i)::B.map f:=by
    rw [←m.aims,shape,List.map_append];rfl
  have sz:(B.map f).length=(C.map f).length:=by simpa only [List.length_map] using size
  have q:rooted (C.map f).length e (C.map f) S:=by simpa only [List.length_map] using recv
  have r:tr f [balancedRibbon X.site o B C i j p]=
    [balancedRibbon Y.site e (B.map f) (C.map f) (f i) (f j) (f p)]:=by
    unfold balancedRibbon
    rw [columns_translate _ _ _ _ _ _ t,columnNames_move m.site,columnNames_move a]
    rfl
  rw [r]
  exact cut_balanced_sound view sh sz q ad

theorem cut_prepared_columns {X:StackMark} {o:Site} {H B:List ℕ} {j:ℕ} {F:Row×ℕ}
    (pr:CutStackPrior X o) (shape:X.aims=H++j::B)
    (seed:AnchorRich o [F]) :
    rooted B.length o (slotColumns o.c B.length) ([F]++prepareColumns X.site o B j) := by
  induction B generalizing H j with
  | nil => exact ⟨rfl,seed⟩
  | cons i B ih =>
    have sh:X.aims=(H++[j])++i::B:=by simpa [List.append_assoc] using shape
    have q:=ih sh
    let C:=slotColumns o.c B.length
    let p:=o.c+B.length+1
    let S:Pat:=[F]++prepareColumns X.site o B i
    let r:=balancedRibbon X.site o B C i j p
    have act:Allows (rooted B.length) o C p [r]:=by
      have w:=cut_balanced_allows (p:=p) (C:=C) pr shape (by simp [C])
      rwa [show C.length=B.length by simp [C]] at w
    change rooted (B.length+1) o (slotColumns o.c (B.length+1))
      ([F]++(prepareColumns X.site o B i++[r]))
    rw [slotColumns_step,←List.append_assoc]
    exact ⟨by omega,fun _ m=>slotColumns_below m,S,[r],rfl,by simp [S];omega,q,act,balanced_head ..⟩

#print axioms cut_balanced_allows
#print axioms cut_prepared_columns
end LogicUnity.Lanes.AstraA7.Resumption.Frames.Saved.Tower.Nest.Activation.Uniform.Two.Param.Orbit.Anchored.LinkFrame.DotD2Virtual
