import LogicUnity.Lanes.AstraA8.HistoryUnsharedFaceAnchor
import LogicUnity.Lanes.AstraA8.BeforeInsert

/-! Extend a fixed old archive by inserting a middle band.
An arbitrarily moving M that reads wholly on one side of
the insertion can still be simulated; its completion routes
follow the same prefix archive. -/
namespace LogicUnity.Lanes.AstraA8.Transform.History.Sparse
open Relation LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA2
open LogicUnity.CrossRepo RawBLPWellFormed RawOrderedCopy RawMacroLeaves RawAffineTransient
open RawCallOrder RawTransientClosure LogicUnity.Lanes.AstraA8.Wide
variable {H K V : Pat} {r : R}

def insertShift (H K : Pat) : ℕ→ℕ :=
  sh (H.length+1) (K.length-H.length)

theorem inserted_ren (pre : H<+:K) (len : 2≤H.length) :
    Ren H.length K.length (fun _=>True) (insertShift H K) := by
  have hl := pre.length_le
  unfold insertShift
  convert shift_ren (Nat.succ_le_succ len) (K.length-H.length) using 1 <;> omega

theorem inserted_archive (pre : H<+:K) (valid : Valid H) :
    ArchiveMap H K (insertShift H K) (fun _=>True) := by
  refine ⟨trivial,by unfold insertShift sh;exact if_pos (by omega),fun _ _ h=>RawStableCopy.shift_mono _ _ h,by simp,?_⟩
  intro x _ pos bx
  have right : predecessor H x=predecessor K x :=
    RawSpineCompletion.preceding_same (RawPersistentPrefix.prefix_take pre le_rfl) pos bx
  have low := predecessor_lt valid pos bx
  unfold insertShift
  rw [sh,if_pos (by omega),right,sh,if_pos (by omega)]

/-- A wholly old high read is a genuine counterpart even
when its references move and its output opens completion. -/
theorem inserted_old_M_counterpart
    (pre : H<+:K) (oldValid : Valid H)
    (v : Valid (H++V++[r])) (left : Stable H) (right : Stable K)
    (w : Valid (K++V.map (mapRow (insertShift H K))++[mapRow (insertShift H K) r]))
    (highK : 3≤hd (mapRow (insertShift H K) r)) (below : cutHi (mapRow (insertShift H K) r)≤H.length)
    (cs : Raw.case (K++V.map (mapRow (insertShift H K))++[mapRow (insertShift H K) r])=.M)
    {Y : Pat} (call : StepR rawStep Y (K++V.map (mapRow (insertShift H K))++[mapRow (insertShift H K) r])) :
    ∃ D,Y=K++D.map (mapRow (insertShift H K)) ∧
      TransGen (StepR rawStep) (H++D) (H++V++[r]) ∧
      Valid (H++D) ∧ Stable (H++D) := by
  let f := insertShift H K
  have F := inserted_ren pre oldValid.base_len
  have arch := inserted_archive pre oldValid
  have high : 3≤hd r := by
    by_contra! low
    rw [F.head,F.fix _ (by omega)] at highK
    omega
  have bound : cutHi r≤H.length := by
    have e : cutHi (mapRow f r)=f (cutHi r) := F.last _ _
    rw [e] at below
    by_contra! bigger
    change (if cutHi r < H.length+1 then cutHi r else cutHi r+(K.length-H.length))≤H.length at below
    rw [if_neg (by omega)] at below
    omega
  have no : copied (K++V.map (mapRow f)++[mapRow f r])≠none := by
    intro e
    unfold Raw.case at cs
    split at cs
    · contradiction
    simp at cs
  have fitK := fits_of_copy w highK no
  obtain ⟨fit,align⟩ := Transform.shift_before_mirror v pre
    (Nat.succ_le_succ oldValid.base_len) rfl (Nat.lt_succ_of_le bound) fitK
  change (spanRows (K++V.map (mapRow (insertShift H K))) (mapRow (insertShift H K) r)).map
        (mapRow (act (mapRow (insertShift H K) r)))=
      ((spanRows (H++V) r).map (mapRow (act r))).map (mapRow (insertShift H K)) at align
  let U := V++(spanRows (H++V) r).map (mapRow (act r))
  have cpH : copied (H++V++[r])=some (H++U) := by
    unfold U
    rw [copied_of_fits v high fit,List.append_assoc]
  have cpK : copied (K++V.map (mapRow f)++[mapRow f r])=some (K++U.map (mapRow f)) := by
    unfold U
    rw [copied_of_fits w highK fitK,align,List.append_assoc,List.map_append]
  have outH := copied_valid v cpH
  have outK := copied_valid w cpK
  let D := (finish (H++U)).drop H.length
  have body : finish (H++U)=H++D := by
    unfold D
    rw [finish_block outH left,List.drop_left]
  have target : finish (K++U.map (mapRow f))=K++D.map (mapRow f) :=
    (archive_completed_append arch F outH outK left right (by simp [OnRows])).1
  have runH := (finish_copy v cpH).1.trans (congrArg some body)
  have runK := (finish_copy w cpK).1.trans (congrArg some target)
  have step : StepR rawStep (H++D) (H++V++[r]) :=
    ⟨0,by rw [rawStep,high_case v high fit];simpa using runH⟩
  exact ⟨D,step_M cs runK call.choose_spec,.single step,M_valid v runH,RawStableSweep.M_stabilizes v runH⟩

/-- Every allowed edge is an actual raw call. In particular,
an external read wholly within the common old prefix is allowed
to be moving and to open a nonempty completion packet. -/
def InsertedStep (H K Y X : Pat) : Prop :=
  FullInternalStep K Y X ∨
    ∃ C t,X=K++C++[t] ∧ StepR rawStep Y X ∧ Raw.case X=.M ∧
      3≤hd t ∧ cutHi t≤H.length

theorem inserted_step_raw {Y X : Pat} (step : InsertedStep H K Y X) : StepR rawStep Y X := by
  rcases step with ⟨_,_,_,raw,_⟩|⟨_,_,_,raw,_⟩ <;> exact raw

theorem inserted_step_counterpart {B Y : Pat}
    (pre : H<+:K) (oldValid : Valid H)
    (v : Valid (H++B)) (w : Valid (K++B.map (mapRow (insertShift H K))))
    (stable : Stable (H++B)) (left : Stable H) (right : Stable K)
    (rank : Ranked (H++B)) (step : InsertedStep H K Y (K++B.map (mapRow (insertShift H K)))) :
    ∃ D,Y=K++D.map (mapRow (insertShift H K)) ∧
      TransGen (StepR rawStep) (H++D) (H++B) ∧ Valid (H++D) ∧ Stable (H++D) := by
  rcases step with inside|⟨C,t,eq,raw,cs,high,bound⟩
  · obtain ⟨D,e,strict,valid,st,_,_⟩ := full_internal_counterpart
      (inserted_ren pre oldValid.base_len) (inserted_archive pre oldValid) v w stable left right
      (by simp [OnRows]) rank inside
    exact ⟨D,e,strict,valid,st⟩
  rcases nil_or_last B with rfl|⟨V,r,rfl⟩
  · have size := congrArg List.length eq
    simp at size
  have pair : V.map (mapRow (insertShift H K))++[mapRow (insertShift H K) r]=C++[t] := by
    apply List.append_cancel_left (as:=K)
    simpa only [List.map_append,List.map_singleton,List.append_assoc] using eq
  obtain ⟨eC,eT⟩ := List.append_inj pair (by
    have size := congrArg List.length pair
    simp only [List.length_append,List.length_singleton] at size
    omega)
  obtain rfl : mapRow (insertShift H K) r=t := List.singleton_inj.mp eT
  obtain rfl : V.map (mapRow (insertShift H K))=C := eC
  obtain ⟨D,e,jump,vd,sd⟩ := inserted_old_M_counterpart pre oldValid
    (by simpa only [List.append_assoc] using v) left right
    (by simpa only [List.map_append,List.map_singleton,List.append_assoc] using w) high bound
    (by simpa only [List.map_append,List.map_singleton,List.append_assoc] using cs)
    (by simpa only [List.map_append,List.map_singleton,List.append_assoc] using raw)
  exact ⟨D,e,by simpa only [List.append_assoc] using jump,vd,sd⟩

/-- Arbitrary interleaving of internal calls with wholly old
high reads is accessible, with no bound on copy or packet counts. -/
theorem inserted_accessible {B : Pat}
    (pre : H<+:K) (oldValid : Valid H)
    (v : Valid (H++B)) (w : Valid (K++B.map (mapRow (insertShift H K))))
    (stable : Stable (H++B)) (left : Stable H) (right : Stable K)
    (rank : Ranked (H++B)) :
    Acc (InsertedStep H K) (K++B.map (mapRow (insertShift H K))) := by
  have go : ∀ X,Acc (TransGen (StepR rawStep)) X →
    ∀ B,X=H++B → Valid X → Stable X → Valid (K++B.map (mapRow (insertShift H K))) →
      Acc (InsertedStep H K) (K++B.map (mapRow (insertShift H K))) := by
    intro X a
    induction a with
    | intro X ac ih =>
      intro B e h s next
      subst X
      have ranked := (ranked_iff_acc h).mpr (acc_transGen_iff.mp (.intro _ ac))
      refine Acc.intro _ ?_
      intro Y step
      obtain ⟨C,rfl,lower,vC,sC⟩ :=
        inserted_step_counterpart pre oldValid h next s left right ranked step
      exact ih _ lower C rfl vC sC (raw_call_valid next (inserted_step_raw step).choose_spec)
  exact go _ (acc_transGen_iff.mpr ((ranked_iff_acc v).mp rank)) B rfl v stable w

#print axioms inserted_old_M_counterpart
#print axioms inserted_accessible
end LogicUnity.Lanes.AstraA8.Transform.History.Sparse

namespace LogicUnity.Lanes.AstraA8.Transform.History.Sparse
open Relation LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA2
open LogicUnity.CrossRepo RawBLPWellFormed RawOrderedCopy RawMacroLeaves RawAffineTransient
open RawCallOrder RawTransientClosure LogicUnity.Lanes.AstraA8.Wide
variable {H K B V : Pat} {r : R}

theorem insertShift_avoids_band (pre : H<+:K) (x : ℕ) :
    insertShift H K x≤H.length ∨ K.length < insertShift H K x := by
  unfold insertShift sh
  have := pre.length_le
  split <;> omega

def InsertedExit (H K V : Pat) (r : R) : Prop :=
  (Raw.case (K++V++[r])=.M ∧ cutLo r≤H.length ∧ (hd r<3 ∨ K.length<cutHi r)) ∨
  (Raw.case (K++V++[r])=.limit ∧ src r≤H.length)

/-- Between the two boundaries the new band is skipped by
every aligned source label. A failed high old read must go
all the way across the inserted interval. -/
theorem unpaired_inserted_exit (pre : H<+:K) (hlen : 2≤H.length)
    {Y : Pat} (call : StepR rawStep Y (K++V.map (mapRow (insertShift H K))++[mapRow (insertShift H K) r]))
    (rejected : ¬InsertedStep H K Y (K++V.map (mapRow (insertShift H K))++[mapRow (insertShift H K) r])) :
    InsertedExit H K (V.map (mapRow (insertShift H K))) (mapRow (insertShift H K) r) := by
  let f := insertShift H K
  let C := V.map (mapRow f)
  let t := mapRow f r
  have F := inserted_ren pre hlen
  have hK := hlen.trans pre.length_le
  have lower : cutLo t≤H.length ∨ K.length<cutLo t := by
    change fromEnd (r.1.map f) (r.2+2)≤H.length ∨ K.length<fromEnd (r.1.map f) (r.2+2)
    rw [F.last]
    exact insertShift_avoids_band pre _
  have upper : cutHi t≤H.length ∨ K.length<cutHi t := by
    change fromEnd (r.1.map f) (r.2+1)≤H.length ∨ K.length<fromEnd (r.1.map f) (r.2+1)
    rw [F.last]
    exact insertShift_avoids_band pre _
  change InsertedExit H K C t
  change ¬InsertedStep H K Y (K++C++[t]) at rejected
  change StepR rawStep Y (K++C++[t]) at call
  cases cs : Raw.case (K++C++[t]) with
  | zero => exact (step_zero cs call.choose_spec).elim
  | del =>
    apply (rejected (.inl ⟨C,t,rfl,call,.inl ?_⟩)).elim
    rw [step_del cs call.choose_spec,List.dropLast_concat]
  | successor =>
    apply (rejected (.inl ⟨C,t,rfl,call,.inl ?_⟩)).elim
    rw [step_succ cs call.choose_spec,List.dropLast_concat]
  | limit =>
    apply Or.inr
    refine ⟨cs,?_⟩
    change src (mapRow f r)≤H.length
    rw [F.src r True.intro]
    rcases insertShift_avoids_band pre (src r) with before|after
    · exact before
    have inside : K.length<src t := by change K.length<src (mapRow f r);rwa [F.src r True.intro]
    exact (rejected (.inl (limit_in_full_region hK cs inside call))).elim
  | M =>
    apply Or.inl
    refine ⟨cs,lower.resolve_right (fun after=>rejected (.inl ⟨C,t,rfl,call,.inr (.inl ⟨after,cs⟩)⟩)),?_⟩
    by_cases low : hd t<3
    · exact .inl low
    apply Or.inr
    exact upper.resolve_left (fun before=>rejected (.inr ⟨C,t,rfl,call,cs,by omega,before⟩))

/-- A bad rebind over an inserted middle band reaches a
first genuinely unsupported boundary by actual raw calls.
No number of wholly old moving returns creates such a
boundary by itself. -/
theorem inserted_failure_reaches_exit
    (pre : H<+:K) (oldValid : Valid H) (oldRank : A K)
    (v : Valid (H++B)) (w : Valid (K++B.map (mapRow (insertShift H K))))
    (stable : Stable (H++B)) (left : Stable H) (right : Stable K)
    (rank : Ranked (H++B)) (bad : ¬A (K++B.map (mapRow (insertShift H K)))) :
    ∃ V r Y,
      ReflTransGen (InsertedStep H K)
        (K++V.map (mapRow (insertShift H K))++[mapRow (insertShift H K) r])
        (K++B.map (mapRow (insertShift H K))) ∧
      ReflTransGen (StepR rawStep) (H++V++[r]) (H++B) ∧
      StepR rawStep Y (K++V.map (mapRow (insertShift H K))++[mapRow (insertShift H K) r]) ∧
      ¬A Y ∧ InsertedExit H K (V.map (mapRow (insertShift H K))) (mapRow (insertShift H K) r) := by
  let f := insertShift H K
  have aux : ∀ X, Acc (TransGen (StepR rawStep)) X → ∀ B,
      X=H++B → Valid X → Stable X → Valid (K++B.map (mapRow f)) → ¬A (K++B.map (mapRow f)) →
      ∃ V r Y,
        ReflTransGen (InsertedStep H K) (K++V.map (mapRow f)++[mapRow f r]) (K++B.map (mapRow f)) ∧
        ReflTransGen (StepR rawStep) (H++V++[r]) X ∧
        StepR rawStep Y (K++V.map (mapRow f)++[mapRow f r]) ∧
        ¬A Y ∧ InsertedExit H K (V.map (mapRow f)) (mapRow f r) := by
    intro X a
    induction a with
    | intro X ac ih =>
      intro B e valid st out no
      subst X
      have rk := (ranked_iff_acc valid).mpr (acc_transGen_iff.mp (.intro _ ac))
      have badChild : ∃ Y,StepR rawStep Y (K++B.map (mapRow f)) ∧ ¬A Y := by
        by_contra! yes
        exact no (.intro _ yes)
      obtain ⟨Y,raw,fail⟩ := badChild
      by_cases safe : InsertedStep H K Y (K++B.map (mapRow f))
      · obtain ⟨D,rfl,lt,vd,sd⟩ := inserted_step_counterpart pre oldValid valid out st left right rk safe
        obtain ⟨V,r,Z,rel,native,z,noZ,exit⟩ :=
          ih _ lt D rfl vd sd (raw_call_valid out raw.choose_spec) fail
        exact ⟨V,r,Z,rel.trans (.single safe),native.trans lt.to_reflTransGen,z,noZ,exit⟩
      rcases nil_or_last B with rfl|⟨V,r,rfl⟩
      · exact (no (by simpa using oldRank)).elim
      have newRaw : StepR rawStep Y (K++V.map (mapRow f)++[mapRow f r]) := by
        simpa only [List.map_append,List.map_singleton,List.append_assoc] using raw
      have newSafe : ¬InsertedStep H K Y (K++V.map (mapRow f)++[mapRow f r]) := by
        simpa only [List.map_append,List.map_singleton,List.append_assoc] using safe
      refine ⟨V,r,Y,?_,?_,newRaw,fail,unpaired_inserted_exit pre oldValid.base_len newRaw newSafe⟩
      · simpa only [List.map_append,List.map_singleton,List.append_assoc] using
          (ReflTransGen.refl (a:=K++(V++[r]).map (mapRow f)) (r:=InsertedStep H K))
      simpa only [List.append_assoc] using
        (ReflTransGen.refl (a:=H++(V++[r])) (r:=StepR rawStep))
  exact aux _ (acc_transGen_iff.mpr ((ranked_iff_acc v).mp rank)) B rfl v stable w bad

#print axioms inserted_failure_reaches_exit
end LogicUnity.Lanes.AstraA8.Transform.History.Sparse

namespace LogicUnity.Lanes.AstraA8.Transform.History.Sparse
open Relation LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA2
open LogicUnity.CrossRepo RawBLPWellFormed RawOrderedCopy RawMacroLeaves RawAffineTransient
open RawCallOrder RawTransientClosure LogicUnity.Lanes.AstraA8.Wide
variable {H K B V : Pat} {r : R}

private theorem span_length_for_valid (v : Valid (H++V++[r])) (pos : 0<cutLo r) :
    (spanRows (H++V) r).length=cutHi r-cutLo r := by
  have bound := (cuts (rowAt_last v)).2
  simp only [spanRows,List.length_take,List.length_drop]
  rw [Nat.min_eq_left (by omega)]

/-- A genuine straddle reads every inserted row. The donor
length grows by exactly the insertion size, so a single
rowwise matched read cannot dispose of this exit. -/
theorem straddling_inserted_span_length (pre : H<+:K) (h : 2≤H.length)
    (v : Valid (H++V++[r]))
    (w : Valid (K++V.map (mapRow (insertShift H K))++[mapRow (insertShift H K) r]))
    (pos : 0<cutLo r) (lower : cutLo r≤H.length) (higher : H.length<cutHi r) :
    (spanRows (K++V.map (mapRow (insertShift H K))) (mapRow (insertShift H K) r)).length=
      (spanRows (H++V) r).length+(K.length-H.length) := by
  let f := insertShift H K
  let q := mapRow f r
  have F := inserted_ren pre h
  have low : cutLo q=cutLo r := by
    change fromEnd (r.1.map f) (r.2+2)=_
    rw [F.last]
    exact if_pos (Nat.lt_succ_of_le lower)
  have up : cutHi q=cutHi r+(K.length-H.length) := by
    change fromEnd (r.1.map f) (r.2+1)=_
    rw [F.last]
    exact if_neg (by omega : ¬cutHi r < H.length+1)
  have b := (cuts (rowAt_last v)).1
  change (spanRows (K++V.map (mapRow f)) q).length=_
  rw [span_length_for_valid w (low.symm ▸ pos),span_length_for_valid v pos,low,up]
  omega

#print axioms straddling_inserted_span_length
end LogicUnity.Lanes.AstraA8.Transform.History.Sparse
