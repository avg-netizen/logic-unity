import LogicUnity.CrossRepo.DotRankD2VirtualProductSeed
import LogicUnity.CrossRepo.DotRankD2VirtualUnroll

/-! Receiver of a dependent three-aim excess return. One prepared
column is a real saved macro alias, and the last returned column is
a dependent pair; neither is assumed independently rooted. -/
namespace LogicUnity.Lanes.AstraA7.Resumption.Frames.Saved.Tower.Nest.Activation.Uniform.Two.Param.Orbit.Anchored.LinkFrame.DotD2Virtual
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA2 LogicUnity.Lanes.AstraA8
open LogicUnity.CrossRepo RawBLPWellFormed RawOrderedCopy RawAffineTransient RawStableCopy
open RawStableFrontier RawCallOrder RawMacroLeaves RawTransientClosure
open LogicUnity.Lanes.AstraA

theorem one_column_block {w:World} {z:w.Ctx} (per:Persistent w)
    {x:DotRootLoc} (rootView:View dotRootWorld x w z)
    {n:ℕ} {X:DotAliasDonor (dotLooseMacroTower n)}
    (aliasView:View (dotLooseAliasWorld (dotLooseMacroTower n)) X w z)
    (older:X.older=[]) (xb:x.loc.base=x.loc.d.c)
    {h b:ℕ} (hh:w.top z < h) (hb:h < b)
    {mid:Row×ℕ} (pm:DotAnyPairMode (.up x.loc.d) x.loc.base x.root (x.root+1) mid)
    {g:ℕ→ℕ} (fixed:∀ u,u<x.loc.d.h→g u=u)
    (fh:g x.loc.d.h=h) (fb:g x.loc.d.b=b) (fc:g x.loc.d.c=b+1)
    (fi:g x.root=b+2) (fp:g (x.root+1)=b+3) (t:Tail (x.root+1) g) :
    let o:=Site.up ⟨sample per z,[],h,b,b+1,hh,hb,by omega⟩
    Block w z h b
      ([node x.loc h b]++([dotRelativeFace x.loc x.root h b (b+1)]++
        ([dotLooseAliasMacro X o [] (b+2)]++tr g [mid]))) := by
  let o:=Site.up ⟨sample per z,[],h,b,b+1,hh,hb,by omega⟩
  let start:Pat:=[dotRelativeFace x.loc x.root h b (b+1)]
  let first:Pat:=[dotLooseAliasMacro X o [] (b+2)]
  have body : Stem w z h b (b+1) (start++(first++tr g [mid])) := by
    refine ⟨by simp [start],fun z' f mv Read cut base=>?_⟩
    obtain ⟨y,rel,view'⟩:=rootView.back mv.rel
    change DotRootLoc.Mor x y f at rel
    obtain ⟨Y,am,alias'⟩:=aliasView.back mv.rel
    change DotAliasDonor.Mor X Y f at am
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
    have root:DotFlexRoot dotLooseAnyMacroClass e [] (e.c+1) [rr]:=.aliasRow rq
    have trFirst:tr f first=[rr]:=by
      let i' := b+2
      have tt:Tail i' f:=mv.toTail.after (by omega)
      have eq:f i'=e.c+1:=by
        change f (b+2)=f (b+1)+1
        rw [show b+2=(b+1)+1 by omega,mv.toTail.add]
      change tr f [dotLooseAliasMacro X o [] i']=[dotLooseAliasMacro Y e [] (e.c+1)]
      unfold dotLooseAliasMacro
      rw [columns_translate _ _ _ _ _ _ tt,columnNames_move am.stack.site,am.older,
        List.map_append,List.map_take,List.map_singleton,am.src]
      simp only [older,yo,List.length_nil,Nat.zero_add,stageNames,List.reverse_nil,
        List.cons_append,List.nil_append,List.dropLast_singleton,List.append_nil,List.take_succ_cons,
        List.take_zero,List.headD_nil,List.map_cons,List.map_nil,am.dst]
      change [columns (columnNames Y.mark.site []) [f h,f b,f (b+1)] Y.source [Y.stop] (f i')]=_
      rw [eq]
      rfl
    let loc:Loc:=⟨d',e.c,le_rfl⟩
    have i2:e.c+1<e.c+2:=by omega
    have pmd:=dotAnyPairClass.rebase pm pr gh gb (t.comp ty)
    rw [xb,gc,froot,fpair] at pmd
    have mode:dotAnyPairClass.mode (.up loc.d) loc.base (e.c+1) (e.c+2) (mapRow (f∘g) mid):=pmd
    have rep:DotFlexRep dotLooseAnyMacroClass loc (e.c+1) (e.c+2) [mapRow (f∘g) mid]:=
      dot_flex_rep_pair_alias (J:=dotAnyPairClass) mode
    have good:=rep.here (k:=e.c+2) (w:=[]) (by change e.c<e.c+1;omega)
      i2 rfl (dot_flex_good_nil dotLooseAnyMacroClass loc (e.c+1) (e.c+2))
    have allow:Allows (rooted 0) e [] (e.c+1) ([rr]++[mapRow (f∘g) mid]):=by
      simpa only [loc,List.length_nil,List.nil_append] using (good.here (L:=[]) rfl (by change e.c<e.c+1;omega)
        root rfl).2
    have hseed:rooted 0 e [] [dotRelativeFace y.loc y.root (f h) (f b) cc]:=⟨rfl,seed⟩
    have snd:=((rooted_usable 0).rich ((rooted_usable 0).close allow rfl hseed)).get
    rw [tr_add,tr_add,tr_comp,trFirst]
    rw [show tr f start=[dotRelativeFace y.loc y.root (f h) (f b) cc] by
      rw [show start=[dotRelativeFace x.loc x.root h b (b+1)] from rfl,
        dot_relative_face_map rel.loc mv.toTail,rel.root]]
    change Clear (f h) (f b) (Read++([dotRelativeFace y.loc y.root (f h) (f b) cc]++
      ([rr]++[mapRow (f∘g) mid]))) ∧ _
    refine ⟨fun row hr=>(List.mem_append.mp hr).elim ((base.get mv.pos mv.lt).1 row) (snd.safe row),?_⟩
    exact reflect_red per z' (snd.ready Read cut ((visit_view per z' []).block base))
  exact body.get (rootView.block (dot_root_node x h b)) rfl

#print axioms one_column_block
end LogicUnity.Lanes.AstraA7.Resumption.Frames.Saved.Tower.Nest.Activation.Uniform.Two.Param.Orbit.Anchored.LinkFrame.DotD2Virtual
