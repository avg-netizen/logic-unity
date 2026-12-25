import LogicUnity.CrossRepo.DotRankRelativeMacroUnits

/-! Replay through a relative node, in locWorld rather than arena.
The source is an AnchorRich history at its original site; the new
receiver's prior view comes from loc_prior, not independent
rootedness of the unit's pair. -/
namespace LogicUnity.Lanes.AstraA7.Resumption.Frames.Saved.Tower.Nest.Activation.Uniform.Two.Param.Orbit.Anchored.LinkFrame
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA2 LogicUnity.Lanes.AstraA8
open LogicUnity.CrossRepo RawBLPWellFormed RawOrderedCopy RawAffineTransient RawStableCopy
open RawStableFrontier RawCallOrder RawMacroLeaves RawTransientClosure
open LogicUnity.Lanes.AstraA

theorem dot_loc_face_replay {x:Loc} {S D:Pat} {j k n:ℕ}
    (q:AnchorRich (.up x.d) S) (hi:x.base < j) (jk:j < k)
    (z:Block locWorld x j k D) (cut:k+D.length=n) :
    Block locWorld x j k (D++tr (substAt (.up x.d) j k n) S) := by
  have kn:k < n:=by have :=z.1;omega
  refine ⟨by simp;have :=z.1;omega,fun y f a=>?_⟩
  change Loc at y
  have rel:Loc.Mor x y f:=a.rel
  have lt:=a.lt
  let e:Deck:=⟨sample loc_per y,[],f j,f k,f k+D.length,a.pos,lt,by have :=z.1;omega⟩
  let r:=substAt (.up x.d) j k n
  have hb:=x.d.hb
  have bc:=x.d.bc
  have rh:r x.d.h=j:=by simp [r,substAt,hb.ne,hb.trans bc,Site.h,Site.b,Site.c]
  have rb:r x.d.b=k:=by simp [r,substAt,not_lt.mpr hb.le,Site.h,Site.b,Site.c]
  have rc:r x.d.c=n:=by simp [r,substAt,show ¬x.d.c < x.d.h by omega,bc.ne',Site.h,Site.b,Site.c]
  have rr:∀ u,x.d.c ≤ u → r u=n+u-x.d.c:=by
    intro u hu
    unfold r substAt
    change (if u < x.d.h then u else if u=x.d.b then k else if u < x.d.c then j else n+u-x.d.c)=_
    split_ifs <;> omega
  have pr:Prior (.up x.d) (.up e) (f∘r):=by
    obtain ⟨u,s,t⟩:=prior_comp (prior_fix x.d (f:=r) fun u h=>if_pos h) rel.prior
    exact ⟨u,s,t.trans ((loc_prior y).trans (visit_view loc_per y []))⟩
  have fn:=a.toTail
  have ac:Across (.up x.d) (.up e) (f∘r):=by
    refine ⟨pr,?_,?_,?_⟩
    · change f (r x.d.h)=f j;rw [rh]
    · change f (r x.d.b)=f k;rw [rb]
    · change f (r x.d.c)=f k+D.length;rw [rc,←cut,fn.add]
  have tail:Tail x.d.c (f∘r):=by
    refine ⟨?_,fun u hu=>?_⟩
    · change x.d.c≤f (r x.d.c)
      rw [rc,←cut,fn.add];have :=fn.le; have :=x.le;omega
    · change f (r u)=u+(f (r x.d.c)-x.d.c)
      rw [rr _ hu,rc,←cut,show k+D.length+u-x.d.c=k+(D.length+u-x.d.c) by omega,fn.add,fn.add];have :=fn.le;have :=x.le;omega
  have p:=q (.up e) (f∘r) ac tail
  rw [tr_add,tr_comp]
  constructor
  · intro t ht
    exact (List.mem_append.mp ht).elim ((z.2 y f a).1 t) (p.safe t)
  apply reflect_red loc_per y
  exact p.ready _ (show f k+(tr f D).length=f k+D.length by simp) ((visit_view loc_per y []).block (z.map a))

#print axioms dot_loc_face_replay
end LogicUnity.Lanes.AstraA7.Resumption.Frames.Saved.Tower.Nest.Activation.Uniform.Two.Param.Orbit.Anchored.LinkFrame
