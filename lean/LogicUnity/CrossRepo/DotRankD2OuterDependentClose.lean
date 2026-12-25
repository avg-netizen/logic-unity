import LogicUnity.CrossRepo.DotRankD2OuterDirectRich
import LogicUnity.CrossRepo.DotRankD2OuterAliasGrowth
import LogicUnity.CrossRepo.DotRankD2OuterCloseRead

/-! A literal odd close after a direct even macro and a dependent
pair has a rank-valid mobile proof. It cannot be justified by
incorrectly treating the pair mark as independently rooted. -/
namespace LogicUnity.Lanes.AstraA7.Resumption.Frames.Saved.Tower.Nest.Activation.Uniform.Two.Param.Orbit.Anchored.LinkFrame
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA2 LogicUnity.Lanes.AstraA8
open LogicUnity.CrossRepo RawBLPWellFormed RawOrderedCopy RawAffineTransient RawStableCopy
open RawStableFrontier RawCallOrder RawMacroLeaves RawTransientClosure
open LogicUnity.Lanes.AstraA
open RoadRank.LinkFrame (RowsFit)
open DotRankWidthFiveReplay (close2 move2)
variable {x:DotRootLoc} {S:Pat} {r mid:Row×ℕ}

theorem dot_direct_close2_ready (base:x.loc.base=x.loc.d.c)
    (rs:rooted 0 (.up x.loc.d) [] S) (atI:x.loc.d.c+S.length=x.root)
    (mode:DotLooseDirectMode (.up x.loc.d) [] x.root r)
    (upper:DotFlexRep dotLooseDirectClass x.loc x.root (x.root+1) [mid])
    (head:RootHead x.root [mid]) :
    Ready (.up x.loc.d) (S++[r,mid,close2 x.loc.base x.root (x.root+1)]) := by
  have bi:x.loc.d.c < x.root:=by have :=x.above;omega
  have i3:3≤x.root:=by have :=x.loc.ord;omega
  have mode':dotLooseDirectClass.mode (.up x.loc.d) [] x.root r:=mode
  have root:DotFlexRoot dotLooseDirectClass (.up x.loc.d) [] x.root [r]:=.aliasRow mode'
  let g:=move2 x.loc.d.c x.root (x.root+1)
  apply ready_step
  intro V ctx pin valid stable
  change V.length+1=x.loc.d.c at pin
  let H:=V++S
  have hpin:H.length+1=x.root:=by simp only [H,List.length_append];omega
  rw [base] at valid stable ⊢
  have v:Valid (H++([r]++[])++[mid,close2 (([]:List ℕ).headD x.loc.d.c) x.root (x.root+1)]):=
    by simpa only [H,List.headD_nil,List.append_nil,List.append_assoc,List.singleton_append] using valid
  have ss:Stable (H++([r]++[])++[mid]):=
    stable_prefix v (by simpa only [H,List.headD_nil,List.append_nil,List.append_assoc,List.singleton_append] using stable)
      ⟨[close2 x.loc.d.c x.root (x.root+1)],by simp only [List.headD_nil,List.append_nil,List.append_assoc,List.cons_append,List.nil_append]⟩
  obtain ⟨md,_,_,_,_,ca,ma⟩:=alias_close2_grow mode' rs bi hpin i3
    (W:=[]) (a:=x.root+1) (mid:=mid) rfl (by intro z mz; simp at mz) v ss
  change DotLooseDirectMode (.up x.loc.d) [x.root+1,x.root] (x.root+1+1) (mapRow g r) at md
  have cert:=dot_direct_two_aim_rich (x:=x) (h:=x.root+1) (k:=x.root+1) (b:=x.root+1+1)
    base (by omega) (by omega) rs atI root rfl (by rfl : x.root+1+([]:Pat).length=x.root+1)
    rfl (dot_flex_good_nil dotLooseDirectClass x.loc x.root (x.root+1)) upper head md
  have br:Branch (H++[r,mid,close2 x.loc.d.c x.root (x.root+1)]) (fun _=>H++[r,mid,mapRow g r]) := by
    have c:Raw.case (H++[r,mid,close2 x.loc.d.c x.root (x.root+1)])=.M:=by
      simpa only [List.headD_nil,List.append_nil,List.append_assoc,List.singleton_append] using ca
    have m:M (H++[r,mid,close2 x.loc.d.c x.root (x.root+1)])=some (H++[r,mid,mapRow g r]):=by
      simpa only [List.headD_nil,List.append_nil,List.append_assoc,List.singleton_append,List.cons_append,List.nil_append,g,tr,List.map_nil] using ma
    refine ⟨fun _=>.single ⟨0,by rw [rawStep,c];exact m⟩,?_⟩
    rw [forall_const];exact Two.transRank c m
  exact ⟨_,by simpa only [H,List.append_assoc] using br,
    fun _=>⟨_,by simp only [H,List.append_assoc,List.append_nil,List.singleton_append,List.cons_append,List.nil_append],cert⟩⟩

theorem dot_direct_close2_sound (base:x.loc.base=x.loc.d.c)
    (rs:rooted 0 (.up x.loc.d) [] S) (atI:x.loc.d.c+S.length=x.root)
    (mode:DotLooseDirectMode (.up x.loc.d) [] x.root r)
    (upper:DotFlexRep dotLooseDirectClass x.loc x.root (x.root+1) [mid])
    (head:RootHead x.root [mid]) :
    AnchorSound (.up x.loc.d) (S++[r,mid,close2 x.loc.base x.root (x.root+1)]) := by
  have root:DotFlexRoot dotLooseDirectClass (.up x.loc.d) [] x.root [r]:=.aliasRow mode
  have q:=upper.here (k:=x.root+1) (w:=[]) x.above (by omega) rfl
    (dot_flex_good_nil dotLooseDirectClass x.loc x.root (x.root+1))
  have cert:=((rooted_usable _).rich ((rooted_usable _).close (q.here (L:=[]) base x.above root rfl).2 atI rs)).get
  change AnchorSound (.up x.loc.d) (S++([r]++([]++[mid]))) at cert
  change AnchorSound (.up x.loc.d) (S++[r,mid]) at cert
  have eq:S++[r,mid,close2 x.loc.base x.root (x.root+1)]=(S++[r,mid])++[close2 x.loc.base x.root (x.root+1)]:=
    by simp only [List.append_assoc,List.cons_append,List.nil_append]
  have ready:=dot_direct_close2_ready base rs atI mode upper head
  rw [eq] at ready ⊢
  refine ⟨cert.anchor.append _,?_,?_,ready⟩
  · intro t mt
    rcases List.mem_append.mp mt with old|new
    · exact cert.safe t old
    obtain rfl:=List.mem_singleton.mp new
    have :=x.loc.ord
    have :=x.above
    constructor
    · simp [close2,Site.h,Site.b];omega
    · simp [close2,suitable,gapHi,Site.h,Site.b];omega
  · intro t mt su
    rcases List.mem_append.mp mt with old|new
    · exact cert.high t old su
    obtain rfl:=List.mem_singleton.mp new
    have :=x.above
    simp [close2,gapHi,Site.c];omega

theorem dot_direct_close2_rich (base:x.loc.base=x.loc.d.c)
    (rs:rooted 0 (.up x.loc.d) [] S) (atI:x.loc.d.c+S.length=x.root)
    (mode:DotLooseDirectMode (.up x.loc.d) [] x.root r)
    (upper:DotFlexRep dotLooseDirectClass x.loc x.root (x.root+1) [mid])
    (head:RootHead x.root [mid]) :
    AnchorRich (.up x.loc.d) (S++[r,mid,close2 x.loc.base x.root (x.root+1)]) := by
  intro o f ac t
  cases o with
  | start=>exact False.elim ac.prev
  | up d=>
    have ir:x.loc.d.c < x.root:=by have :=x.above;omega
    have fc:f x.loc.d.c=d.c:=ac.c
    change Tail x.loc.d.c f at t
    have bot:d.c < f x.root:=by rw [←fc];have :=t.up _ ir.le;have :=t.le;omega
    let y:DotRootLoc:=⟨⟨d,d.c,le_rfl⟩,f x.root,bot⟩
    have m:Loc.Mor x.loc y.loc f:=by
      refine ⟨ac.prev,ac.h,ac.b,?_,fun u=>False.elim (by omega)⟩
      change f x.loc.base=d.c
      rw [base];exact ac.c
    have ti:Tail x.root f:=t.after ir.le
    have th:Tail (x.root+1) f:=ti.after (by omega)
    have sr:rooted 0 (.up d) [] (tr f S):=by simpa using rooted_map rs ac t
    have adI:d.c+(tr f S).length=f x.root:=by rw [tr_len,←fc,←t.add,atI]
    have md:DotLooseDirectMode (.up d) [] y.root (mapRow f r):=by
      apply dot_loose_direct_rebase mode ac.prev ti (by simp) ?_ (by exact fc)
      rw [stageNames_map ac];rfl
    have p:=upper.map m th
    rw [ti.add] at p
    have hd:RootHead y.root [mapRow f mid]:=head.map
    rw [tr_add]
    have eq:tr f [r,mid,close2 x.loc.base x.root (x.root+1)]=
      [mapRow f r,mapRow f mid,close2 y.loc.base y.root (y.root+1)]:=by
      simp [tr,mapRow,close2,m.base,ti.add,y,show x.root+1+1=x.root+2 by omega,show x.root+1+2=x.root+3 by omega]
    rw [eq]
    exact dot_direct_close2_sound (x:=y) rfl sr adI md p hd

#print axioms dot_direct_close2_ready
#print axioms dot_direct_close2_rich
end LogicUnity.Lanes.AstraA7.Resumption.Frames.Saved.Tower.Nest.Activation.Uniform.Two.Param.Orbit.Anchored.LinkFrame
