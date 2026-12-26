import LogicUnity.CrossRepo.DotRankD2VirtualCloseTower

/-! The receiving root can itself be an arbitrarily deep moved
macro, rather than the original direct donor. -/
namespace LogicUnity.Lanes.AstraA7.Resumption.Frames.Saved.Tower.Nest.Activation.Uniform.Two.Param.Orbit.Anchored.LinkFrame.DotD2Virtual
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA2 LogicUnity.Lanes.AstraA8
open LogicUnity.CrossRepo RawBLPWellFormed RawOrderedCopy RawAffineTransient RawStableCopy
open RawStableFrontier RawCallOrder RawMacroLeaves RawTransientClosure
open LogicUnity.Lanes.AstraA
open DotRankWidthFiveReplay (close2)
variable {x:DotRootLoc} {S:Pat} {r mid z:Row×ℕ}

theorem tower_close_alias_sound (base:x.loc.base=x.loc.d.c)
    (rs:rooted 0 (.up x.loc.d) [] S) (atI:x.loc.d.c+S.length=x.root)
    (mode:DotLooseAnyMacroMode (.up x.loc.d) [] x.root r)
    (upper:DotFlexRep dotLooseAnyMacroClass x.loc x.root (x.root+1) [mid])
    (head:RootHead x.root [mid])
    (aliasMode:DotCloseMode (.up x.loc.d) x.loc.base x.root (x.root+1) z) :
    AnchorSound (.up x.loc.d) (S++[r,mid,z]) := by
  have root:DotFlexRoot dotLooseAnyMacroClass (.up x.loc.d) [] x.root [r]:=.aliasRow mode
  have q:=upper.here (k:=x.root+1) (w:=[]) x.above (by omega) rfl
    (dot_flex_good_nil dotLooseAnyMacroClass x.loc x.root (x.root+1))
  have cert:=((rooted_usable _).rich ((rooted_usable _).close (q.here (L:=[]) base x.above root rfl).2 atI rs)).get
  change AnchorSound (.up x.loc.d) (S++[r,mid]) at cert
  have next:=tower_close2_rich base rs atI mode upper head
  let l:=Site.up x.loc.d
  obtain ⟨X,pr,rfl⟩:=aliasMode
  have even:=dot_close_alias_even X l x.loc.base x.root (x.root+1)
  have front:=pr.front
  change X.pairAt+2 < x.loc.d.h at front
  have hi:=X.ia
  have bi:=X.bi
  have cb:=X.cb
  have old:=X.site.ord
  have xc:=x.above
  have oo:=l.ord
  have lh:l.h=x.loc.d.h:=rfl
  have lb:l.b=x.loc.d.b:=rfl
  have lc:l.c=x.loc.d.c:=rfl
  have safe:Clear l.h l.b [dotCloseAlias X l x.loc.base x.root (x.root+1)]:=by
    intro t mt
    obtain rfl:=List.mem_singleton.mp mt
    refine ⟨fun u mu=>?_,by rw [even];simp⟩
    simp only [dotCloseAlias,columns,List.mem_append,List.mem_cons,List.mem_nil_iff,or_false,DotCloseDonor.source,DotCloseDonor.stop] at mu
    rcases mu with (((((rfl|rfl|rfl|rfl|rfl)|rfl)|rfl)|(rfl|rfl|rfl|rfl|rfl))|rfl|rfl) <;>
      change _ ≤ l.h ∨ l.b ≤ _ <;> have :=x.loc.ord <;> omega
  rw [show S++[r,mid,dotCloseAlias X (.up x.loc.d) x.loc.base x.root (x.root+1)]=(S++[r,mid])++[dotCloseAlias X l x.loc.base x.root (x.root+1)] by simp only [l,List.append_assoc,List.cons_append,List.nil_append]]
  refine ⟨cert.anchor.append _,fun t mt=>(List.mem_append.mp mt).elim (cert.safe t) (safe t),?_,?_⟩
  · intro t mt su
    rcases List.mem_append.mp mt with old|new
    · exact cert.high t old su
    obtain rfl:=List.mem_singleton.mp new
    rw [even] at su;contradiction
  apply ready_step
  intro V ctx pin valid stable
  change V.length+1=x.loc.d.c at pin
  let P:=V++S++[r,mid]
  let t:=dotCloseAlias X l x.loc.base x.root (x.root+1)
  have eq:V++(S++[r,mid]++[t])=P++[t]:=by simp only [P,List.append_assoc]
  rw [eq] at valid stable ⊢
  have vp:P.length+1=x.root+1+1:=by simp only [P,List.length_append];simp;omega
  have pred:predecessor P (x.root+1)=x.root:=by
    have pre:(V++S++[r])++[mid]<+:P:=by simp only [P,List.append_assoc,List.cons_append,List.nil_append];exact List.prefix_refl _
    exact head.edge (by simp only [List.length_append,List.length_singleton];omega) pre
  have br:=dot_close_alias_read pr (by change l.c≤x.loc.base;exact base.ge) x.above (by omega)
    ctx (by simp only [P,List.append_assoc];exact List.prefix_append ..) vp pred valid
    (stable_prefix valid stable (List.prefix_append ..))
  have b:Branch (P++[t]) (fun _=>P++[close2 x.loc.base x.root (x.root+1)]) :=
    ⟨fun _=>.single ⟨0,by rw [rawStep,br.1];exact br.2⟩,by rw [forall_const];exact Two.transRank br.1 br.2⟩
  exact ⟨_,b,fun _=>⟨_,by simp only [P,List.append_assoc,List.cons_append,List.nil_append],next⟩⟩

theorem tower_close_alias_rich (base:x.loc.base=x.loc.d.c)
    (rs:rooted 0 (.up x.loc.d) [] S) (atI:x.loc.d.c+S.length=x.root)
    (mode:DotLooseAnyMacroMode (.up x.loc.d) [] x.root r)
    (upper:DotFlexRep dotLooseAnyMacroClass x.loc x.root (x.root+1) [mid])
    (head:RootHead x.root [mid])
    (aliasMode:DotCloseMode (.up x.loc.d) x.loc.base x.root (x.root+1) z) :
    AnchorRich (.up x.loc.d) (S++[r,mid,z]) := by
  intro o f ac t
  cases o with
  | start=>exact False.elim ac.prev
  | up d=>
    change Tail x.loc.d.c f at t
    have ir:x.loc.d.c < x.root:=by have :=x.above;omega
    have fc:f x.loc.d.c=d.c:=ac.c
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
    have md:DotLooseAnyMacroMode (.up d) [] y.root (mapRow f r):=by
      apply dotLooseAnyMacroClass.rebase mode ac.prev ti (by simp) ?_ (by exact fc)
      rw [stageNames_map ac];rfl
    have p:=upper.map m th
    rw [ti.add] at p
    have hd:RootHead y.root [mapRow f mid]:=head.map
    have aliasMd:=dot_close_alias_rebase aliasMode ac.prev ac.h ac.b th
    rw [m.base,ti.add] at aliasMd
    rw [tr_add]
    change AnchorSound (.up d) (tr f S++[mapRow f r,mapRow f mid,mapRow f z])
    exact tower_close_alias_sound (x:=y) rfl sr adI md p hd aliasMd

#print axioms tower_close_alias_rich
end LogicUnity.Lanes.AstraA7.Resumption.Frames.Saved.Tower.Nest.Activation.Uniform.Two.Param.Orbit.Anchored.LinkFrame.DotD2Virtual
