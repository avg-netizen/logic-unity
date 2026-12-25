import LogicUnity.CrossRepo.DotRankWidthFiveReplayPlain

namespace LogicUnity.Lanes.AstraA7.Resumption.Frames.Saved.Tower.Nest.Activation.Uniform.Two.Param.Orbit.Anchored
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA2 LogicUnity.Lanes.AstraA8
open LogicUnity.CrossRepo RawBLPWellFormed RawOrderedCopy RawAffineTransient RawStableCopy
open RawStableFrontier RawCallOrder RawMacroLeaves RawTransientClosure
open LogicUnity.Lanes.AstraA
open LogicUnity.CrossRepo.DotRankWidthFiveReplay

variable {l:Site} {L:List ℕ} {S:Pat} {b c a n:ℕ}

/-- Portable singleton relay when the previous frame is
an arbitrary movable block. This is the plain-block case
of the missing new-aim frame: no cap or size restriction. -/
theorem dotPlainPairSound (y:RootBound n l (c::b::L) S)
    (ad:l.c+S.length=a) : AnchorSound l (S++[Stages.pair b c a]) := by
  have rich:=y.rich
  obtain ⟨ci,low,A,D,rfl,atC,old,block⟩:=y
  have cs:l.c<c:=ci
  have bc:b<c:=low _ (by simp)
  have bl:b∈b::L:=by simp
  have lb:l.c<b:=(rooted_source old bl).1
  have ca:c<a:=by rw [List.length_append] at ad;have :=block.1;omega
  have da:c+D.length=a:=by rw [List.length_append] at ad;omega
  have o:=l.ord
  have q:=rich.get
  refine ⟨q.anchor.append _,?_,?_,?_⟩
  · intro r hr
    rcases List.mem_append.mp hr with h|h
    · exact q.safe _ h
    obtain rfl:=List.mem_singleton.mp h
    simp [Stages.pair,suitable];omega
  · intro r hr su
    rcases List.mem_append.mp hr with h|h
    · exact q.high _ h su
    obtain rfl:=List.mem_singleton.mp h
    simp [Stages.pair,suitable] at su
  apply ready_step
  intro V ctx pin v s
  let U:=V++A
  have v':Valid (U++D++[Stages.pair b c a]):=by simpa only [U,List.append_assoc] using v
  have s':Stable (U++D):=stable_prefix v' (by simpa only [U,List.append_assoc] using s) (List.prefix_append ..)
  have hc:U.length+1=c:=by simp [U,List.length_append];omega
  have ⟨ca',ma⟩:=pair_plain hc bc ca (by omega) da (block.get lb bc).1 v' s'
  let f:=RawPairWords.att b c (a-c)
  have fx:∀ u,u≤l.c→f u=u:=fun u hu=>if_pos (hu.trans_lt lb)
  have fb:f b=c:=by simp [f,RawPairWords.att,bc]
  have fc:f c=a:=by simp [f,RawPairWords.att,show ¬c<b by omega];omega
  have tail:Tail c f:=by
    refine ⟨by rw [fc];omega,?_⟩
    intro u hu
    simp [f,RawPairWords.att,show ¬u<b by omega,show ¬u<c by omega,fc]
  have mv:Map arena l l b c f:=⟨tail,Across.fixed l fx,by rw [fb];exact cs,by rw [fb,fc];exact ca⟩
  have next:=block.map mv
  rw [fb,fc] at next
  have joined:=child arena_per block next da
  have endRich:=rooted_receive old bl atC joined
  refine ⟨fun _=>U++D++tr f D,⟨?_,?_⟩,fun _=>⟨A++(D++tr f D),?_,endRich⟩⟩
  · intro m
    apply Relation.TransGen.single
    refine ⟨0,?_⟩
    have eq:V++(A++D++[Stages.pair b c a])=U++D++[Stages.pair b c a]:=by simp [U,List.append_assoc]
    rw [eq,rawStep,ca',ma]
    rfl
  · rw [forall_const]
    have eq:V++(A++D++[Stages.pair b c a])=U++D++[Stages.pair b c a]:=by simp [U,List.append_assoc]
    rw [eq]
    exact transRank ca' ma
  · simp [U,List.append_assoc]

theorem dotPlainPairAllows (l:Site) (n b c a:ℕ) (L:List ℕ) :
    Allows (RootBound n) l (c::b::L) a [Stages.pair b c a] := by
  refine ⟨by simp,fun o f mv t hi low S e y=>?_⟩
  rw [show tr f [Stages.pair b c a]=[Stages.pair (f b) (f c) (f a)] by simp [tr,Stages.pair,mapRow,t.add]]
  exact dotPlainPairSound y e

#print axioms dotPlainPairSound
#print axioms dotPlainPairAllows
end LogicUnity.Lanes.AstraA7.Resumption.Frames.Saved.Tower.Nest.Activation.Uniform.Two.Param.Orbit.Anchored
