import LogicUnity.CrossRepo.DotRankRelativeMacroRootFace

/-! Promote the relative-face replay from its saved root world
to any stronger projected world, including a re-sampled
receiving world. This is needed for the dependent excess seed. -/
namespace LogicUnity.Lanes.AstraA7.Resumption.Frames.Saved.Tower.Nest.Activation.Uniform.Two.Param.Orbit.Anchored.LinkFrame
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA2 LogicUnity.Lanes.AstraA8
open LogicUnity.CrossRepo RawBLPWellFormed RawOrderedCopy RawAffineTransient RawStableCopy
open RawStableFrontier RawCallOrder RawMacroLeaves RawTransientClosure
open LogicUnity.Lanes.AstraA
variable {w:World} {z:w.Ctx} {x:DotRootLoc} {j k n:ℕ} {S D:Pat}

theorem dot_root_face_replay_in (per:Persistent w) (view:View dotRootWorld x w z)
    (q:AnchorRich (.up x.loc.d) S) (hi:x.root < j) (jk:j < k)
    (blk:Block w z j k D) (cut:k+D.length=n) :
    Block w z j k (D++tr (substAt (.up x.loc.d) j k n) S) := by
  have kn:k < n:=by have :=blk.1;omega
  refine ⟨by simp;have :=blk.1;omega,fun z' f a=>?_⟩
  obtain ⟨y,moved,view'⟩:=view.back a.rel
  change DotRootLoc at y
  have rel:DotRootLoc.Mor x y f:=moved
  have lt:=a.lt
  let e:Deck:=⟨sample per z',[],f j,f k,f k+D.length,a.pos,lt,by have :=blk.1;omega⟩
  let r:=substAt (.up x.loc.d) j k n
  have hb:=x.loc.d.hb
  have bc:=x.loc.d.bc
  have rh:r x.loc.d.h=j:=by simp [r,substAt,hb.ne,hb.trans bc,Site.h,Site.b,Site.c]
  have rb:r x.loc.d.b=k:=by simp [r,substAt,not_lt.mpr hb.le,Site.h,Site.b,Site.c]
  have rc:r x.loc.d.c=n:=by simp [r,substAt,show ¬x.loc.d.c < x.loc.d.h by omega,bc.ne',Site.h,Site.b,Site.c]
  have rr:∀ u,x.loc.d.c ≤ u → r u=n+u-x.loc.d.c:=by
    intro u hu
    unfold r substAt
    change (if u < x.loc.d.h then u else if u=x.loc.d.b then k else if u < x.loc.d.c then j else n+u-x.loc.d.c)=_
    split_ifs <;> omega
  have pr:Prior (.up x.loc.d) (.up e) (f∘r):=by
    obtain ⟨u,s,t⟩:=prior_comp (prior_fix x.loc.d (f:=r) fun u h=>if_pos h) rel.loc.prior
    exact ⟨u,s,t.trans ((dot_root_prior y).trans (view'.trans (visit_view per z' [])))⟩
  have fn:=a.toTail
  have ac:Across (.up x.loc.d) (.up e) (f∘r):=by
    refine ⟨pr,?_,?_,?_⟩
    · change f (r x.loc.d.h)=f j;rw [rh]
    · change f (r x.loc.d.b)=f k;rw [rb]
    · change f (r x.loc.d.c)=f k+D.length;rw [rc,←cut,fn.add]
  have tail:Tail x.loc.d.c (f∘r):=by
    refine ⟨?_,fun u hu=>?_⟩
    · change x.loc.d.c≤f (r x.loc.d.c)
      rw [rc,←cut,fn.add];have :=fn.le;have :=x.loc.le;have :=x.above;omega
    · change f (r u)=u+(f (r x.loc.d.c)-x.loc.d.c)
      rw [rr _ hu,rc,←cut,show k+D.length+u-x.loc.d.c=k+(D.length+u-x.loc.d.c) by omega,
        fn.add,fn.add];have :=fn.le;have :=x.loc.le;have :=x.above;omega
  have p:=q (.up e) (f∘r) ac tail
  rw [tr_add,tr_comp]
  constructor
  · intro t ht
    exact (List.mem_append.mp ht).elim ((blk.2 z' f a).1 t) (p.safe t)
  apply reflect_red per z'
  exact p.ready _ (show f k+(tr f D).length=f k+D.length by simp)
    ((visit_view per z' []).block (blk.map a))

#print axioms dot_root_face_replay_in
end LogicUnity.Lanes.AstraA7.Resumption.Frames.Saved.Tower.Nest.Activation.Uniform.Two.Param.Orbit.Anchored.LinkFrame
