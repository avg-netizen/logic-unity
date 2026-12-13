import LogicUnity.Lanes.AstraA8.HistoryProfileInternalM

/-! Iterate internal completion-aware M transport by raw accessibility,
not by bounding the history length or the number of completion rows.
A sequence staying in this region cannot run forever. -/
namespace LogicUnity.Lanes.AstraA8.Transform.History.Sparse
open Relation LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA2
open LogicUnity.CrossRepo RawBLPWellFormed RawOrderedCopy RawMacroLeaves RawAffineTransient
open RawCallOrder
variable {H K B Y : Pat} {L : ℕ→Prop} {f : ℕ→ℕ}

/-- Pops in the appended part are allowed. A non-pop must be a
high-head M whose read starts within that part. -/
def InternalStep (K Y X : Pat) : Prop :=
  ∃ C t, X=K++C++[t] ∧ StepR rawStep Y X ∧
    (Y=K++C ∨
      3≤hd t ∧ K.length<cutLo t ∧ Raw.case X=.M)

theorem internal_counterpart (F : Ren H.length K.length L f) (old : ArchiveMap H K f L)
    (v : Valid (H++B)) (w : Valid (K++B.map (mapRow f)))
    (source : Stable (H++B)) (left : Stable H) (right : Stable K)
    (on : OnRows L B) (rank : Ranked (H++B)) (st : InternalStep K Y (K++B.map (mapRow f))) :
    ∃ D, Y=K++D.map (mapRow f) ∧
      TransGen (StepR rawStep) (H++D) (H++B) ∧
      Valid (H++D) ∧ Stable (H++D) ∧ Valid Y ∧ OnRows L D := by
  obtain ⟨C,t,eq,step,alt⟩ := st
  rcases RawTransientClosure.nil_or_last B with rfl|⟨V,r,rfl⟩
  · have size := congrArg List.length eq
    simp at size
  have eq' : V.map (mapRow f)++[mapRow f r]=C++[t] := by
    apply List.append_cancel_left (as:=K)
    simpa only [List.map_append,List.map_singleton,List.append_assoc] using eq
  obtain ⟨cEq,tEq⟩ := List.append_inj eq' (by
    have := congrArg List.length eq'
    simp only [List.length_append,List.length_singleton] at this
    omega)
  have et : mapRow f r=t := by simpa using tEq
  subst t C
  have v' : Valid (H++V++[r]) := by simpa only [List.append_assoc] using v
  have w' : Valid (K++V.map (mapRow f)++[mapRow f r]) := by
    simpa only [List.map_append,List.map_singleton,List.append_assoc] using w
  have wY := raw_call_valid w step.choose_spec
  rcases alt with pop|⟨high,inside,cs⟩
  · have b : base<+:H++V := List.prefix_of_prefix_length_le v'.starts (List.prefix_append ..)
      (by change 2≤(H++V).length;rw [List.length_append];have := F.baseLen;omega)
    have below := RawStablePrefixAccess.complete_proper_prefix_strict v source rank b.length_le
      (by rw [←List.append_assoc,List.length_append];simp)
    rw [←List.append_assoc,List.take_left] at below
    exact ⟨V,pop,by simpa only [List.append_assoc] using below,v'.prefix b (List.prefix_append ..),
      RawStableFrontier.stable_prefix v source (by rw [←List.append_assoc];exact List.prefix_append ..),
      wY,fun q m=>on q (List.mem_append_left _ m)⟩
  have cs' : Raw.case (K++V.map (mapRow f)++[mapRow f r])=.M := by
    simpa only [List.map_append,List.map_singleton,List.append_assoc] using cs
  have fit := fits_of_copy w' high (by
    intro miss
    unfold Raw.case at cs'
    split at cs'
    · contradiction
    simp at cs')
  have rrow := rowAt_last v'
  have atHigh : 3≤hd r := by
    by_contra! low
    rw [F.head,F.fix _ (by omega)] at high
    omega
  have native : H.length<cutLo r := by
    by_contra! low
    have support := on _ (by simp) _ (end_mem (by omega) rrow.step_fits)
    change K.length<fromEnd (r.1.map f) (r.2+2) at inside
    rw [F.last] at inside
    exact inside.not_ge (F.low support low)
  obtain ⟨D,run,run',_,cover⟩ := archived_internal_M F old v' w' left right on atHigh native fit
  have nfit := (F.mirror v' on native fit).1
  have stepN : StepR rawStep (H++D) (H++V++[r]) :=
    ⟨0,by rw [rawStep,high_case v' atHigh nfit];simpa using run⟩
  obtain ⟨j,hj⟩ := step
  have raw : rawStep (K++V.map (mapRow f)++[mapRow f r]) j=some Y := by
    simpa only [List.map_append,List.map_singleton,List.append_assoc] using hj
  refine ⟨D,step_M cs' run' raw,?_,M_valid v' run,RawStableSweep.M_stabilizes v' run,wY,cover⟩
  rw [←List.append_assoc]
  exact .single stepN

/-- Well-foundedness of the whole internal region relative to an
accessible native donor. This permits any number of transported
completion sweeps, interspersed with pops of the written suffix. -/
theorem internal_accessible (F : Ren H.length K.length L f) (old : ArchiveMap H K f L)
    (v : Valid (H++B)) (w : Valid (K++B.map (mapRow f)))
    (source : Stable (H++B)) (left : Stable H) (right : Stable K)
    (on : OnRows L B) (rank : Ranked (H++B)) :
    Acc (InternalStep K) (K++B.map (mapRow f)) := by
  have go : ∀ X, Acc (TransGen (StepR rawStep)) X →
    ∀ D, X=H++D → Valid X → Stable X → Valid (K++D.map (mapRow f)) →
    OnRows L D → Acc (InternalStep K) (K++D.map (mapRow f)) := by
    intro X h
    induction h with
    | intro X ax ih =>
      intro D eq valid source out cover
      subst X
      have ranked := (ranked_iff_acc valid).mpr (acc_transGen_iff.mp (.intro _ ax))
      refine Acc.intro _ ?_
      intro Y st
      obtain ⟨T,rfl,lt,v,s,w,sup⟩ := internal_counterpart F old valid out source left right cover ranked st
      exact ih _ lt T rfl v s w sup
  exact go _ (acc_transGen_iff.mpr ((ranked_iff_acc v).mp rank)) B rfl v source w on

#print axioms internal_counterpart
#print axioms internal_accessible
end LogicUnity.Lanes.AstraA8.Transform.History.Sparse
