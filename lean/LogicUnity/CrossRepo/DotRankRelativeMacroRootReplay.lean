import LogicUnity.CrossRepo.DotRankRelativeMacroRootWorld

/-! Replay through a relative node, in dotRootWorld rather than arena.
The source is an AnchorRich history at its original site; the new
receiver's prior view comes from dot_root_prior, not independent
rootedness of the unit's pair. -/
namespace LogicUnity.Lanes.AstraA7.Resumption.Frames.Saved.Tower.Nest.Activation.Uniform.Two.Param.Orbit.Anchored.LinkFrame
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA2 LogicUnity.Lanes.AstraA8
open LogicUnity.CrossRepo RawBLPWellFormed RawOrderedCopy RawAffineTransient RawStableCopy
open RawStableFrontier RawCallOrder RawMacroLeaves RawTransientClosure
open LogicUnity.Lanes.AstraA

theorem dot_root_face_replay {x:DotRootLoc} {S D:Pat} {j k n:ℕ}
    (q:AnchorRich (.up x.loc.d) S) (hi:x.root < j) (jk:j < k)
    (z:Block dotRootWorld x j k D) (cut:k+D.length=n) :
    Block dotRootWorld x j k (D++tr (substAt (.up x.loc.d) j k n) S) := by
  have kn:k < n:=by have :=z.1;omega
  refine ⟨by simp;have :=z.1;omega,fun y f a=>?_⟩
  change DotRootLoc at y
  have rel:DotRootLoc.Mor x y f:=a.rel
  have lt:=a.lt
  let e:Deck:=⟨sample dot_root_per y,[],f j,f k,f k+D.length,a.pos,lt,by have :=z.1;omega⟩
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
    exact ⟨u,s,t.trans ((dot_root_prior y).trans (visit_view dot_root_per y []))⟩
  have fn:=a.toTail
  have ac:Across (.up x.loc.d) (.up e) (f∘r):=by
    refine ⟨pr,?_,?_,?_⟩
    · change f (r x.loc.d.h)=f j;rw [rh]
    · change f (r x.loc.d.b)=f k;rw [rb]
    · change f (r x.loc.d.c)=f k+D.length;rw [rc,←cut,fn.add]
  have tail:Tail x.loc.d.c (f∘r):=by
    refine ⟨?_,fun u hu=>?_⟩
    · change x.loc.d.c≤f (r x.loc.d.c)
      rw [rc,←cut,fn.add];have :=fn.le; have :=x.loc.le;have :=x.above;omega
    · change f (r u)=u+(f (r x.loc.d.c)-x.loc.d.c)
      rw [rr _ hu,rc,←cut,show k+D.length+u-x.loc.d.c=k+(D.length+u-x.loc.d.c) by omega,fn.add,fn.add];have :=fn.le;have :=x.loc.le;have :=x.above;omega
  have p:=q (.up e) (f∘r) ac tail
  rw [tr_add,tr_comp]
  constructor
  · intro t ht
    exact (List.mem_append.mp ht).elim ((z.2 y f a).1 t) (p.safe t)
  apply reflect_red dot_root_per y
  exact p.ready _ (show f k+(tr f D).length=f k+D.length by simp) ((visit_view dot_root_per y []).block (z.map a))

#print axioms dot_root_face_replay
end LogicUnity.Lanes.AstraA7.Resumption.Frames.Saved.Tower.Nest.Activation.Uniform.Two.Param.Orbit.Anchored.LinkFrame
