import LogicUnity.CrossRepo.DotRankMovingHeaderRelative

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

/-- The width-five close closes at exactly the original source, after
retaining the intermediate width-four row.  Thus the whole two-row
unit can be appended to every movable block in every persistent
world, preserving the same outer movable block interface. -/
theorem dot_block_double (per:Persistent w) (q:Block w x b c D)
    (ha:c+D.length=a) :
    Block w x b c (D++[Stages.pair b c a,close2 b c a]) := by
  refine ⟨by simp,fun y f mv=>?_⟩
  have ac:c≤a:=by omega
  have fa:f a=f c+D.length:=by rw [←ha,mv.add]
  have fa':f a=f c+(tr f D).length:=by rw [tr_len,fa]
  have p:0<(tr f D).length:=by rw [tr_len];exact q.1
  have ca:f c<f a:=by omega
  have row:tr f [Stages.pair b c a,close2 b c a]=
      [Stages.pair (f b) (f c) (f a),close2 (f b) (f c) (f a)]:=by
    simp [tr,mapRow,Stages.pair,close2,(mv.toTail.after ac).add]
  rw [tr_add,row]
  have d:=q.map mv
  have fit:Clear (f b) (f c) (tr f D):=(d.get mv.pos mv.lt).1
  have qp:=dot_block_pair per d fa'.symm
  refine ⟨?_,?_⟩
  · rw [show [Stages.pair (f b) (f c) (f a),close2 (f b) (f c) (f a)]=
        [Stages.pair (f b) (f c) (f a)]++[close2 (f b) (f c) (f a)] by rfl]
    exact clear_append_relay fit (clear_append_relay (clear_pair mv.lt ca.le) (clear_double mv.lt ca.le))
  apply Red.step
  intro U ctx pin v s
  have v':Valid (U++tr f D++[Stages.pair (f b) (f c) (f a),close2 (f b) (f c) (f a)]):=by
    simpa only [List.append_assoc] using v
  have st:Stable (U++tr f D++[Stages.pair (f b) (f c) (f a)]):=
    stable_prefix v' (by simpa only [List.append_assoc] using s)
      (by exact ⟨[close2 (f b) (f c) (f a)],by simp only [List.append_assoc,List.singleton_append]⟩)
  obtain ⟨k,ma⟩:=close2_plain pin mv.lt ca (by have :=w.high y;have :=mv.pos;have :=mv.lt;omega) fa'.symm fit v' st
  let E:=tr (action (f b) (f c) (f a+1) (f a)) (tr f D)
  have e:Block w y (f a) (f a+1) E:=acted d mv.pos mv.lt ca.le (by omega)
  have rel:DotRelative w y (f b) (f c) (f a) [Stages.pair (f b) (f c) (f a)]:=dot_relative_pair per
  have r:=dot_relative_child per rel e rfl
  have j:=r.here mv.pos mv.lt ca d fa'.symm
  rw [double_action_eq mv.lt ca.le] at ma
  change M (U++tr f D++[Stages.pair (f b) (f c) (f a)]++[close2 (f b) (f c) (f a)])=
      some (U++tr f D++[Stages.pair (f b) (f c) (f a)]++E) at ma
  change Raw.case (U++tr f D++[Stages.pair (f b) (f c) (f a)]++[close2 (f b) (f c) (f a)])=.M at k
  have br:=relay_branch k ma
  exact single _ (by simpa only [List.append_assoc,List.singleton_append] using br)
    (fun _=>⟨tr f D++[Stages.pair (f b) (f c) (f a)]++E,by simp only [List.append_assoc,List.singleton_append],by simpa only [List.append_assoc] using j⟩)

/-- Arbitrary outer-frame histories of single and double relay
units. The address of each unit is computed from the actual prior
history; no bounded width, list length, or fixed seam is assumed. -/
def dot_relayHistory (b c:ℕ) (D:Pat) : List Bool → Pat
  | [] => D
  | true::bs =>
      let a:=c+D.length
      dot_relayHistory b c (D++[Stages.pair b c a,close2 b c a]) bs
  | false::bs =>
      let a:=c+D.length
      dot_relayHistory b c (D++[Stages.pair b c a]) bs

theorem dot_block_relayHistory (per:Persistent w) (q:Block w x b c D)
    (bs:List Bool) : Block w x b c (dot_relayHistory b c D bs) := by
  induction bs generalizing D with
  | nil => exact q
  | cons k bs ih =>
    cases k with
    | false => exact ih (dot_block_pair per q rfl)
    | true => exact ih (dot_block_double per q rfl)

#print axioms dot_block_double
#print axioms dot_block_relayHistory
end LogicUnity.Lanes.AstraA7.Resumption.Frames.Saved.Tower.Nest.Activation.Uniform.Two.Param.Orbit
