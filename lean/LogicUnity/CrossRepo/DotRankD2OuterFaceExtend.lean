import LogicUnity.CrossRepo.DotRankD2OuterFaceProject

/-! With the source root as a saved role, a face extends a relative
node block. This version can be iterated without changing the node
address or assuming that the previous faces are independently
rooted. -/
namespace LogicUnity.Lanes.AstraA7.Resumption.Frames.Saved.Tower.Nest.Activation.Uniform.Two.Param.Orbit.Anchored.LinkFrame
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA2 LogicUnity.Lanes.AstraA8
open LogicUnity.CrossRepo RawBLPWellFormed RawOrderedCopy RawAffineTransient RawStableCopy
open RawStableFrontier RawCallOrder RawMacroLeaves RawTransientClosure
open LogicUnity.Lanes.AstraA

theorem dot_root_face_extend_in {w:World} {z:w.Ctx} {x:DotRootLoc} {a j n:ℕ} {D:Pat}
    (per:Persistent w) (view:View dotRootWorld x w z) (q:Block w z a j D) (cut:j+D.length=n):
    Block w z a j (D++[dotRelativeFace x.loc x.root a j n]) := by
  refine ⟨by simp,fun z' f m=>?_⟩
  obtain ⟨y,moved,view'⟩:=view.back m.rel
  change DotRootLoc at y
  have rel:DotRootLoc.Mor x y f:=moved
  have lt:y.root < f a:=lt_of_le_of_lt view'.size m.pos
  have aj:f a < f j:=m.lt
  have fn:f n=f j+(tr f D).length:=by rw [←cut,m.toTail.add,tr_len]
  have tn:Tail n f:=m.toTail.after (by omega)
  rw [tr_add,dot_relative_face_map rel.loc tn,rel.root]
  let D':Pat:=tr f D
  let t:Row×ℕ:=dotRelativeFace y.loc y.root (f a) (f j) (f n)
  change f n=f j+D'.length at fn
  have dd:0<D'.length:=by simpa [D'] using q.1
  have dp:Block w z' (f a) (f j) D':=q.map m
  change Clear (f a) (f j) (D'++[t]) ∧ Red w z' (f a) (f j) (D'++[t])
  refine ⟨?_,?_⟩
  · intro r hr
    rcases List.mem_append.mp hr with old|new
    · exact (q.2 z' f m).1 _ old
    obtain rfl:=List.mem_singleton.mp new
    refine ⟨?_,fun su=>?_⟩
    · change ∀ u∈t.1,u≤f a∨f j≤u
      have :=y.loc.ord
      have :=y.loc.le
      have :=y.above
      simp [t,dotRelativeFace];omega
    · simp [t,dotRelativeFace,suitable] at su
  apply Red.step
  intro U ctx pin v s
  change U.length+1=f j at pin
  rw [←List.append_assoc] at v s
  let P:=U++D'
  have nP:P.length+1=f n:=by simp only [P,List.length_append];omega
  have p2:2≤P.length:=by have :=y.loc.ord;have :=y.loc.le;have :=y.above;omega
  change Valid (P++[t]) at v
  change Stable (P++[t]) at s
  have low:2≤cutLo t:=by change 2≤y.loc.base;have :=y.loc.ord;have :=y.loc.le;omega
  by_cases cp:copied (P++[t])=none
  · have ca:Raw.case (P++[t])=.del:=by
      rw [Raw.case,if_neg (by rw [List.length_append,List.length_singleton];omega),if_pos cp]
    have e:StepR rawStep P (P++[t]):=⟨0,by rw [rawStep,ca];simp⟩
    have br:Branch (P++[t]) (fun _=>P):=by
      refine ⟨fun _=>.single e,?_⟩
      rw [forall_const]
      refine ⟨RawLiteralReach.Reaches.ranked (.single e),?_⟩
      rintro ⟨α,r⟩
      exact ⟨α,.del ca (by simpa using r)⟩
    apply single (fun _=>P) (by simpa only [P,List.append_assoc] using br)
    exact fun _=>⟨D',rfl,dp⟩
  have vp:Valid P:=v.prefix (List.prefix_of_prefix_length_le v.starts (List.prefix_append ..) p2) (List.prefix_append ..)
  have ca:=can_move (rowAt_last v) low vp cp
  obtain ⟨L,V,S,b,rs,vc,vi,si,pre⟩:=view'.real ctx
  have i_lt:y.loc.base < y.root:=y.above
  by_cases empty:L=[]
  · have base:y.loc.base=y.loc.d.c:=by rw [b,empty];rfl
    have shape:t=faceRow (.up y.loc.d) y.root (f a) (f j) (f n):=by
      simp [t,dotRelativeFace,faceRow,base,Site.h,Site.b,Site.c]
    have source:=((rooted_usable _).rich rs)
    have ci:y.loc.d.c < y.root:=by omega
    have srcPre:V++S<+:P:=pre.trans (List.prefix_append ..)
    have ma: M (P++[t])=some (P++tr (substAt (.up y.loc.d) (f a) (f j) (f n)) S):=
      Double.call_of_high (Or.inr ⟨lt,shape⟩) ci aj (by omega) source.get.high vi si srcPre v s ca
    have replay:=dot_root_face_replay_in per view' source lt aj dp fn.symm
    apply single (fun _=>P++tr (substAt (.up y.loc.d) (f a) (f j) (f n)) S)
    · refine ⟨fun _=>.single ⟨0,?_⟩,?_⟩
      · rw [←List.append_assoc,rawStep,ca];exact ma
      · rw [forall_const,←List.append_assoc];exact transRank ca ma
    exact fun _=>⟨_,by simp only [P,List.append_assoc],replay⟩
  · obtain ⟨A,rfl⟩:=pre
    have er:=dot_relative_face_delete b empty rs vi si i_lt lt aj (by omega : f j < f n)
      (D:=A++D')
    exact False.elim (cp (by simpa only [P,List.append_assoc] using er))


#print axioms dot_root_face_extend_in
end LogicUnity.Lanes.AstraA7.Resumption.Frames.Saved.Tower.Nest.Activation.Uniform.Two.Param.Orbit.Anchored.LinkFrame
