import LogicUnity.CrossRepo.DotRankWidthFiveReplayPlain

/-! The second-floor relay is a genuine portable operation on arbitrary
movable blocks, not just on previously enumerated words.  The two calls
use the same world and its actual block certificates. -/
namespace LogicUnity.Lanes.AstraA7.Resumption.Frames.Saved.Tower.Nest.Activation.Uniform.Two.Param.Orbit
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA2 LogicUnity.Lanes.AstraA7
open LogicUnity.CrossRepo RawBLPWellFormed RawOrderedCopy RawAffineTransient RawStableCopy
open RawStableFrontier RawCallOrder RawMacroLeaves RawTransientClosure
open LogicUnity.Lanes.AstraA
open LogicUnity.CrossRepo.DotRankWidthFiveReplay

variable {w : World} {x : w.Ctx} {D : Pat} {b c a : ℕ}

private theorem pair_action_eq (bc:b<c) (ca:c≤a) :
    RawPairWords.att b c (a-c)=action b c a c := by
  funext u
  simp only [RawPairWords.att,action]
  split_ifs <;> omega

private theorem double_action_eq (bc:b<c) (ca:c≤a) :
    move2 b c a=action b c (a+1) a := by
  funext u
  simp only [move2,action]
  split_ifs <;> omega

private theorem relay_branch {P Q:Pat} (ca:Raw.case P=.M) (ma:M P=some Q) :
    Branch P (fun _=>Q) := by
  refine ⟨fun _=>Relation.TransGen.single ⟨0,?_⟩,?_⟩
  · rw [rawStep,ca]
    exact ma
  · rw [forall_const]
    exact transRank ca ma

private theorem clear_pair (bc:b<c) (ca:c≤a) :
    Clear b c [Stages.pair b c a] := by
  intro r hr
  obtain rfl:=List.mem_singleton.mp hr
  simp [Stages.pair,suitable]
  omega

private theorem clear_double (bc:b<c) (ca:c≤a) :
    Clear b c [close2 b c a] := by
  intro r hr
  obtain rfl:=List.mem_singleton.mp hr
  simp [close2,suitable,gapHi]
  omega

private theorem clear_append_relay {E F:Pat}
    (h:Clear b c E) (k:Clear b c F) : Clear b c (E++F) :=
  fun r hr=>(List.mem_append.mp hr).elim (h r) (k r)

/-- A single width-four relay can be appended to every world-portable
block.  Its result is itself a portable block, not only a ranked tape. -/
theorem dot_block_pair (per:Persistent w) (q:Block w x b c D)
    (ha:c+D.length=a) : Block w x b c (D++[Stages.pair b c a]) := by
  refine ⟨by simp,fun y f mv=>?_⟩
  have ac:c≤a:=by omega
  have fa:f a=f c+D.length:=by rw [←ha,mv.add]
  have fa':f a=f c+(tr f D).length:=by rw [tr_len,fa]
  have p:0<(tr f D).length:=by rw [tr_len];exact q.1
  have ca:f c<f a:=by omega
  have row:tr f [Stages.pair b c a]=[Stages.pair (f b) (f c) (f a)]:=by
    simp [tr,mapRow,Stages.pair,(mv.toTail.after ac).add]
  rw [tr_add,row]
  have d:=q.map mv
  have fit:Clear (f b) (f c) (tr f D):=(d.get mv.pos mv.lt).1
  refine ⟨clear_append_relay fit (clear_pair mv.lt ca.le),?_⟩
  apply Red.step
  intro U ctx pin v s
  have v':Valid (U++tr f D++[Stages.pair (f b) (f c) (f a)]):=by
    simpa only [List.append_assoc] using v
  have st:Stable (U++tr f D):=stable_prefix v' (by simpa only [List.append_assoc] using s) (List.prefix_append ..)
  have ⟨k,ma⟩:=pair_plain pin mv.lt ca (by have :=w.high y;have :=mv.pos;have :=mv.lt;omega) fa'.symm fit v' st
  let E:=tr (action (f b) (f c) (f a) (f c)) (tr f D)
  have e:Block w y (f c) (f a) E:=acted d mv.pos mv.lt le_rfl ca
  have j:=child per d e fa'.symm
  rw [pair_action_eq mv.lt ca.le] at ma
  change M (U++tr f D++[Stages.pair (f b) (f c) (f a)])=some (U++tr f D++E) at ma
  have br:=relay_branch k ma
  exact single _ (by simpa only [List.append_assoc] using br)
    (fun _=>⟨tr f D++E,by simp only [List.append_assoc],j⟩)

#print axioms dot_block_pair
end LogicUnity.Lanes.AstraA7.Resumption.Frames.Saved.Tower.Nest.Activation.Uniform.Two.Param.Orbit
