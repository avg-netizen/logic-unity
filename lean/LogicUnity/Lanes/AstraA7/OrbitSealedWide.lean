import LogicUnity.Lanes.AstraA7.OrbitSealedFace
import LogicUnity.Lanes.AstraA7.OrbitAnchoredTwoRich
import LogicUnity.CrossRepo.RawThreePairMovedCapsule

/-! Discharge the width-ten face in every receiving
world that projects to the original sealed one.
The transported capsule, not a literal address
lookup, determines the copied rows. -/
namespace LogicUnity.Lanes.AstraA7.Resumption.Frames.Saved.Tower.Nest.Activation.Uniform.Two.Param.Orbit
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA2
open LogicUnity.Lanes.AstraA8
open LogicUnity.CrossRepo RawBLPWellFormed RawOrderedCopy RawAffineTransient
open RawStableFrontier RawCallOrder RawThreePairFirst RawStableCopy
open LogicUnity.Lanes.AstraA
variable {o : Site} {f : ℕ→ℕ} {V S : Pat}

private theorem sealed_prior (move : Across (.up sealedDeck13) o f) :
    ∃ x : Capsule anchorMarked, CapsuleRel earlySpineCapsule x f ∧ x.stop<o.h ∧
      ∀ P,Site.real o P → Capsule.real x P := by
  cases o with
  | start => exact False.elim move.prev
  | up d =>
    obtain ⟨u,rel,view⟩ := move.prev
    let x := visit (sealed anchorMarked) earlySpineCapsule u
    have crossed : CapsuleRel earlySpineCapsule x f := rel
    have projected : View (sealed anchorMarked) x d.M.world d.x :=
      (visit_view (sealed_per anchorMarked_per) earlySpineCapsule u).trans view
    refine ⟨x,crossed,((le_max_right (anchorMarked.top x.ctx) x.stop).trans projected.size).trans_lt d.hh,?_⟩
    rintro P ⟨U,D,real,_,_,_,pre⟩
    exact sealed_per anchorMarked_per x U P (projected.real real) ((List.prefix_append ..).trans pre)

theorem sealed_wide_sound (a : Across (.up sealedDeck13) o f) (t : Tail 14 f)
    (q : AnchorRich o S) (ad : o.c+S.length=f 14) :
    AnchorSound o (S++tr f [capAfterAnchor]) := by
  obtain ⟨x,move,bound,prior⟩ := sealed_prior a
  have e0 : f 0=x.ctx.site.h := move.context.1.h
  have e1 : f 1=x.ctx.site.b := move.context.1.b
  have e2 : f 2=x.ctx.site.c := move.context.1.c
  have e3 : f 3=x.start := move.enter
  have e6 : f 6=x.stop := move.leave
  have m3 : f 3=x.ctx.aim := move.context.2
  have ab : f 0<f 1 := by rw [e0,e1];exact x.ctx.site.ord.1
  have bc : f 1<f 2 := by rw [e1,e2];exact x.ctx.site.ord.2.1
  have cx : f 2<f 3 := by rw [e2,m3];exact x.ctx.lt
  have xh : f 3≤f 6 := by rw [e3,e6];exact Nat.le_add_right ..
  have lo : f 6<o.h := by rwa [e6]
  obtain ⟨hj,jk,_⟩ := o.ord
  have pos := q.pos
  let r : Row×ℕ := ([f 0,f 1,f 2,f 3,f 6,o.h,o.b,o.c,f 14,f 14+1],5)
  have face : tr f [capAfterAnchor]=[r] := by
    have h9 : f 9=o.h := a.h
    have h12 : f 12=o.b := a.b
    have h13 : f 13=o.c := a.c
    have h15 : f 15=f 14+1 := t.add 1
    simp [tr,mapRow,capAfterAnchor,r,h9,h12,h13,h15]
  rw [face]
  have h := q.get
  refine ⟨h.anchor.append _,?_,?_,?_⟩
  · intro s mem
    rcases List.mem_append.mp mem with old|current
    · exact h.safe _ old
    obtain rfl := List.mem_singleton.mp current
    simp [r,suitable,gapHi];omega
  · intro s mem suited
    rcases List.mem_append.mp mem with old|current
    · exact h.high _ old suited
    obtain rfl := List.mem_singleton.mp current
    simp [r,suitable] at suited
  apply Anchored.ready_step
  intro V ctx pin valid stable
  rw [←List.append_assoc] at valid stable
  have old : Capsule.real x (V++S) :=
    sealed_per anchorMarked_per x V (V++S) (prior V ctx) (List.prefix_append ..)
  obtain ⟨_,U,W,enter,read⟩ := old
  have contents : exactCapsule.map (mapRow f)=x.packet := move.contents
  rw [←contents] at read
  have p : (V++S).length+1=f 14 := by simp only [List.length_append];omega
  have ex : (exactCapsule.map (mapRow f)).length+f 3=f 6 := by
    rw [contents,e3,e6,Capsule.stop,Nat.add_comm]
  obtain ⟨cs,ma⟩ := moved_wide_face p (enter.trans e3.symm) ex read (h.anchor.predecessor pin)
    (stable_prefix valid stable (List.prefix_append ..)) valid
  let Q := (V++S)++readPacket o.h o.b o.c (f 14)
  change Raw.case ((V++S)++[r])=.M at cs
  change M ((V++S)++[r])=some Q at ma
  have step : rawStep ((V++S)++[r]) 0=some Q := by rw [rawStep,cs,ma]; rfl
  refine ⟨fun _=>Q,⟨fun _=>?_,?_⟩,?_⟩
  · rw [←List.append_assoc]
    exact .single ⟨0,step⟩
  · rw [←List.append_assoc]
    exact (transRank cs ma).trans ⟨fun rr _=>rr,fun rr=>rr 0⟩
  · intro _
    exact ⟨_,by change (V++S)++readPacket o.h o.b o.c (f 14)=_; rw [List.append_assoc]; rfl,Anchored.two_pairs_rich q ad⟩

theorem sealed_wide_allows :
    Anchored.Allows (Anchored.levels 0) (.up sealedDeck13) [] 14 [capAfterAnchor] := by
  refine ⟨by decide,fun o f a t _ _ S ad level=>?_⟩
  exact sealed_wide_sound a t level.2 ad

#print axioms sealed_wide_allows
end LogicUnity.Lanes.AstraA7.Resumption.Frames.Saved.Tower.Nest.Activation.Uniform.Two.Param.Orbit
