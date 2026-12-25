import LogicUnity.CrossRepo.DotRankD2OuterExcessRead
import LogicUnity.Lanes.AstraA7.OrbitColumnStageShape

/-! The native third stage following a dependent replay interval is
paid by that interval itself. Unlike excess_ready, this proof does
not require an independently rooted certificate for the upper mark. -/
namespace LogicUnity.Lanes.AstraA7.Resumption.Frames.Saved.Tower.Nest.Activation.Uniform.Two.Param.Orbit.Anchored.LinkFrame
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA2 LogicUnity.Lanes.AstraA8
open LogicUnity.CrossRepo RawBLPWellFormed RawOrderedCopy RawAffineTransient RawStableCopy
open RawStableFrontier RawCallOrder RawMacroLeaves RawTransientClosure
open LogicUnity.Lanes.AstraA
variable {K:DotMacroClass} {x:DotRootLoc} {h k b:ℕ} {S R W T:Pat}

theorem dot_excess0_ready (base:x.loc.base=x.loc.d.c)
    (hh:x.root < h) (hb:h < b) (rs:rooted 0 (.up x.loc.d) [] S)
    (atI:x.loc.d.c+S.length=x.root) (root:DotFlexRoot K (.up x.loc.d) [] x.root R)
    (atK:k=x.root+R.length) (atH:k+W.length=h) (atB:h+T.length=b)
    (gw:DotFlexGood K x.loc x.root k W) (upper:DotFlexRep K x.loc x.root h T) :
    Ready (.up x.loc.d) (S++(R++W++T)++proposedStage (.up x.loc.d) [h,x.root] b 0) := by
  let l:=Site.up x.loc.d
  let D:=R++W
  let N:Pat:=[node x.loc h b]
  let F:Pat:=[dotRelativeFace x.loc x.root h b (b+1)]
  let r:=columns [l.h,l.b,l.c] [h,b,b+1] x.root [] (b+2)
  let g:=CapMap r
  have sh:proposedStage l [h,x.root] b 0=N++F++[r]:=by
    have e:=excess_stage_shape (l:=l) (o:=.up ⟨sample dot_root_per x,[],h,b,b+1,hh,hb,by omega⟩)
      (B:=[]) (H:=[]) (h:=h) (b:=b) (i:=x.root) (a:=x.root) rfl rfl rfl rfl
    rw [e]
    simp [N,F,r,node,dotRelativeFace,rowNode,faceRow,base,l,prepareColumns,excessRibbon,columnNames,slotColumns,columns,Site.h,Site.b,Site.c,pointRow]
  have low:=x.above
  have ik:x.root < k:=by have :=root.pos;omega
  have b0:x.loc.base=([ ]:List ℕ).headD x.loc.d.c:=base
  have act:Allows (rooted 0) l [] x.root D:=(gw.here b0 low root atK).2
  change Ready l (S++(D++T)++proposedStage l [h,x.root] b 0)
  rw [sh]
  apply ready_step
  intro V ctx pin valid stable
  let Z:=V++S++D++T++N++F
  have eq:V++(S++(D++T)++(N++F++[r]))=Z++[r]:=by simp only [Z,List.append_assoc]
  rw [eq] at valid stable ⊢
  have zz:Z.length+1=b+2:=by
    change V.length+1=x.loc.d.c at pin
    simp only [Z,D,N,F,List.length_append,List.length_singleton]
    omega
  have pre:V++S++D<+:Z:=by
    exact ((List.prefix_append ..).trans (List.prefix_append ..)).trans (List.prefix_append ..)
  have edge:predecessor Z (b+1)=b:=by
    unfold Z F
    have ln:(V++S++D++T++N).length=b:=by
      change V.length+1=x.loc.d.c at pin
      simp only [D,N,List.length_append,List.length_singleton]
      omega
    unfold predecessor
    rw [show b+1-1=(V++S++D++T++N).length by omega,List.getD_append_right _ _ _ _ le_rfl,Nat.sub_self]
    rfl
  have atD:x.root+D.length=h:=by simp [D];omega
  obtain ⟨br,fx,fh,fb,fc,fi,tail⟩:=dot_excess0_read rs act pin atI atD pre hb zz edge valid
    (stable_prefix valid stable (List.prefix_append ..))
  have live:=dot_excess0_block hh hb act fx fh fb fc fi tail
  have rep:=dot_root_rep_block (x:=x) upper live atB (by omega)
  have ready:DotFlexGood K x.loc x.root k (W++(T++(N++(F++tr g D)))):=
    rep.here low ik atH gw
  have q:Allows (rooted 0) l [] x.root (R++(W++(T++(N++(F++tr g D))))) :=
    (ready.here b0 low root atK).2
  have cert:=((rooted_usable _).rich ((rooted_usable _).close q atI rs))
  refine ⟨_,br,fun _=>⟨_,?_,cert⟩⟩
  simp only [Z,D,g,r,l,List.append_assoc]

#print axioms dot_excess0_ready
end LogicUnity.Lanes.AstraA7.Resumption.Frames.Saved.Tower.Nest.Activation.Uniform.Two.Param.Orbit.Anchored.LinkFrame
