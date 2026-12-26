import LogicUnity.CrossRepo.DotRankD2VirtualOneColumn
import LogicUnity.CrossRepo.DotRankD2VirtualCloseAlias

/-! A four-mark dependent excess can rank its receiving block.
The two prepared columns are a root alias and a pair alias;
the last returned odd close reads that dependent pair. -/
namespace LogicUnity.Lanes.AstraA7.Resumption.Frames.Saved.Tower.Nest.Activation.Uniform.Two.Param.Orbit.Anchored.LinkFrame.DotD2Virtual
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA2 LogicUnity.Lanes.AstraA8
open LogicUnity.CrossRepo RawBLPWellFormed RawOrderedCopy RawAffineTransient RawStableCopy
open RawStableFrontier RawCallOrder RawMacroLeaves RawTransientClosure
open LogicUnity.Lanes.AstraA
open Packets Band

theorem pair_alias_head {K:DotPairClass} (X:DotPairDonor K) (l:Site) (b i a:ℕ) :
    RootHead i [dotPairAlias X l b i a] := by
  refine ⟨_,[],rfl,?_,?_⟩
  · simp [dotPairAlias,columns]
  · simp [dotPairAlias,columns,fromEnd]

theorem two_column_block {w:World} {z:w.Ctx} (per:Persistent w)
    {x:DotRootLoc} (rootView:View dotRootWorld x w z)
    {n m:ℕ} {X:DotAliasDonor (dotLooseMacroTower n)} {A:DotPairDonor (dotPairTower m)}
    (aliasView:View (dotLooseAliasWorld (dotLooseMacroTower n)) X w z)
    (pairView:View (dotPairWorld (dotPairTower m)) A w z)
    (older:X.older=[]) (xb:x.loc.base=x.loc.d.c)
    {h b:ℕ} (hh:w.top z < h) (hb:h < b)
    {cl:Row×ℕ} (cm:DotCloseMode (.up x.loc.d) x.loc.base x.root (x.root+1) cl)
    {g:ℕ→ℕ} (fixed:∀ u,u<x.loc.d.h→g u=u)
    (fh:g x.loc.d.h=h) (fb:g x.loc.d.b=b) (fc:g x.loc.d.c=b+1)
    (fi:g x.root=b+2) (fp:g (x.root+1)=b+3) (t:Tail (x.root+1) g) :
    let o:=Site.up ⟨sample per z,[],h,b,b+1,hh,hb,by omega⟩
    Block w z h b
      ([node x.loc h b]++([dotRelativeFace x.loc x.root h b (b+1)]++
        ([dotLooseAliasMacro X o [] (b+2)]++
          ([dotPairAlias A o (b+1) (b+2) (b+3)]++tr g [cl])))) := by
  let o:=Site.up ⟨sample per z,[],h,b,b+1,hh,hb,by omega⟩
  let start:Pat:=[dotRelativeFace x.loc x.root h b (b+1)]
  let first:Pat:=[dotLooseAliasMacro X o [] (b+2)]
  let second:Pat:=[dotPairAlias A o (b+1) (b+2) (b+3)]
  have body : Stem w z h b (b+1) (start++(first++(second++tr g [cl]))) := by
    refine ⟨by simp [start],fun z' f mv Read cut base=>?_⟩
    obtain ⟨y,rel,view'⟩:=rootView.back mv.rel
    change DotRootLoc.Mor x y f at rel
    obtain ⟨Y,am,alias'⟩:=aliasView.back mv.rel
    change DotAliasDonor.Mor X Y f at am
    obtain ⟨B,bm,pair'⟩:=pairView.back mv.rel
    change DotPairDonor.Mor A B f at bm
    let cc:=f (b+1)
    let d':Deck:=⟨sample per z',[],f h,f b,cc,mv.pos,mv.lt,mv.bc⟩
    let e:=Site.up d'
    have seed:AnchorRich e [dotRelativeFace y.loc y.root (f h) (f b) cc]:=
      root_face_anchor_in per view' mv.pos mv.lt mv.bc
    have ty:Tail (g (x.root+1)) f:=mv.toTail.after (by omega)
    have pr:Prior (.up x.loc.d) e (f∘g):=by
      obtain ⟨u,s,r⟩:=prior_comp (prior_fix x.loc.d (f:=g) fixed) rel.loc.prior
      exact ⟨u,s,r.trans (((dot_root_prior y).trans view').trans (visit_view per z' []))⟩
    have gh:(f∘g) x.loc.d.h=e.h:=by change f (g x.loc.d.h)=f h;rw [fh]
    have gb:(f∘g) x.loc.d.b=e.b:=by change f (g x.loc.d.b)=f b;rw [fb]
    have gc:(f∘g) x.loc.d.c=e.c:=by change f (g x.loc.d.c)=cc;rw [fc]
    have froot:(f∘g) x.root=e.c+1:=by
      change f (g x.root)=f (b+1)+1
      rw [fi,show b+2=(b+1)+1 by omega,mv.toTail.add]
    have fpair:(f∘g) (x.root+1)=e.c+2:=by
      change f (g (x.root+1))=f (b+1)+2
      rw [fp,show b+3=(b+1)+2 by omega,mv.toTail.add]
    have yo:Y.older=[]:=by rw [←am.older,older];rfl
    have priorY:DotLooseAliasPrior Y e:=alias'.trans (visit_view per z' [])
    let rr:=dotLooseAliasMacro Y e [] (e.c+1)
    have rq:DotLooseAnyMacroMode e [] (e.c+1) rr:=
      ⟨n+1,Y,priorY,by simp [yo],rfl⟩
    have trFirst:tr f first=[rr]:=by
      have tt:Tail (b+2) f:=mv.toTail.after (by omega)
      have eq:f (b+2)=e.c+1:=by
        change f (b+2)=f (b+1)+1
        rw [show b+2=(b+1)+1 by omega,mv.toTail.add]
      change tr f [dotLooseAliasMacro X o [] (b+2)]=[dotLooseAliasMacro Y e [] (e.c+1)]
      unfold dotLooseAliasMacro
      rw [columns_translate _ _ _ _ _ _ tt,columnNames_move am.stack.site,am.older,
        List.map_append,List.map_take,List.map_singleton,am.src]
      simp only [older,yo,List.length_nil,Nat.zero_add,stageNames,List.reverse_nil,
        List.cons_append,List.nil_append,List.dropLast_singleton,List.append_nil,List.take_succ_cons,
        List.take_zero,List.headD_nil,List.map_cons,List.map_nil,am.dst]
      change [columns (columnNames Y.mark.site []) [f h,f b,f (b+1)] Y.source [Y.stop] (f (b+2))]=_
      rw [eq]
      rfl
    have priorB:DotPairPrior B e:=pair'.trans (visit_view per z' [])
    let ss:=dotPairAlias B e e.c (e.c+1) (e.c+2)
    have sm:DotAnyPairMode e e.c (e.c+1) (e.c+2) ss:=⟨m+1,B,priorB,rfl⟩
    have trSecond:tr f second=[ss]:=by
      have tt:Tail (b+3) f:=mv.toTail.after (by omega)
      have e2:f (b+2)=e.c+1:=by
        change f (b+2)=f (b+1)+1
        rw [show b+2=(b+1)+1 by omega,mv.toTail.add]
      have e3:f (b+3)=e.c+2:=by
        change f (b+3)=f (b+1)+2
        rw [show b+3=(b+1)+2 by omega,mv.toTail.add]
      change tr f [dotPairAlias A o (b+1) (b+2) (b+3)]=[dotPairAlias B e e.c (e.c+1) (e.c+2)]
      unfold dotPairAlias
      rw [columns_translate _ _ _ _ _ _ tt]
      simp only [List.map_cons,List.map_nil,bm.site.h,bm.site.b,bm.base,bm.root,bm.source,bm.next,e2,e3]
      rfl
    let loc:Loc:=⟨d',e.c,le_rfl⟩
    let xx:DotRootLoc:=⟨loc,e.c+1,by change e.c<e.c+1;omega⟩
    have rep:DotFlexRep dotLooseAnyMacroClass loc (e.c+1) (e.c+2) [ss]:=
      dot_flex_rep_pair_alias (J:=dotAnyPairClass) sm
    have cMode:=dot_close_alias_rebase cm pr gh gb (t.comp ty)
    rw [xb,gc,froot,fpair] at cMode
    have hseed:rooted 0 e [] [dotRelativeFace y.loc y.root (f h) (f b) cc]:=⟨rfl,seed⟩
    have snd:AnchorSound e ([dotRelativeFace y.loc y.root (f h) (f b) cc]++
        [rr,ss,mapRow (f∘g) cl]):=
      (tower_close_alias_rich (x:=xx) rfl hseed rfl rq rep (pair_alias_head B e e.c (e.c+1) (e.c+2)) cMode).get
    rw [tr_add,tr_add,tr_add,tr_comp,trFirst,trSecond]
    rw [show tr f start=[dotRelativeFace y.loc y.root (f h) (f b) cc] by
      rw [show start=[dotRelativeFace x.loc x.root h b (b+1)] from rfl,
        dot_relative_face_map rel.loc mv.toTail,rel.root]]
    change Clear (f h) (f b) (Read++([dotRelativeFace y.loc y.root (f h) (f b) cc]++
      ([rr]++([ss]++[mapRow (f∘g) cl])))) ∧ _
    refine ⟨fun row hr=>(List.mem_append.mp hr).elim ((base.get mv.pos mv.lt).1 row) ?_,?_⟩
    · intro hr
      exact snd.safe row (by simpa only [List.singleton_append] using hr)
    · exact reflect_red per z' (snd.ready Read cut ((visit_view per z' []).block base))
  exact body.get (rootView.block (dot_root_node x h b)) rfl

#print axioms pair_alias_head
#print axioms two_column_block
end LogicUnity.Lanes.AstraA7.Resumption.Frames.Saved.Tower.Nest.Activation.Uniform.Two.Param.Orbit.Anchored.LinkFrame.DotD2Virtual
