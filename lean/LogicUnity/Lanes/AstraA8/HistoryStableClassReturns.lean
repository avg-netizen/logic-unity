import LogicUnity.Lanes.AstraA8.HistoryCompleteSavedReturns

/-! The paid canonical and affine returns are valid for any
prefix- and call-closed class, including Clean tapes. Completeness
is needed for the literal M calculation, not as the class
quantified over by each universal block. -/
namespace LogicUnity.Lanes.AstraA8.Transform.History.Sparse.Worlds
open Relation LogicUnity.TrackA LogicUnity.TrackA.Raw
open LogicUnity.Lanes.AstraA2 LogicUnity.Lanes.AstraA6.BlockAmplification
open LogicUnity.CrossRepo RawBLPWellFormed RawOrderedCopy RawReplicaSweep RawStableCopy RawCallOrder RawMacroLeaves
open RawStableFrontier RawStablePrefixAccess RawTransientClosure RawAffineTransient
variable {Accept : Pat→Prop} {Γ : List ℕ} {W : Pat} {r : R} {a b p : ℕ}

theorem Real.paid_limit_in_class (policy : PrefixClass Accept) (closed : Closed Accept) (u : Real Accept Γ W) (m : p∈Γ)
    (inClass : Accept (W++[([0,1,2,p,a,b],3)])) :
    Ranked (W++[([0,1,2,p,a,b],3)]) := by
  have v := policy.valid inClass
  obtain ⟨Δ,t,lo,le,old,c⟩ := u.split_saved m
  let H := W.take (p-1)
  let D := W.drop (p-1)
  have len : H.length+1=p := by rw [List.length_take];omega
  have native : Real Accept Δ (H++D) := by unfold H D;rwa [List.take_append_drop]
  apply (ranked_iff_acc v).mpr
  refine Acc.intro _ ?_
  rintro Q ⟨j,call⟩
  have valid := closed.step inClass (show StepR rawStep Q _ from ⟨j,call⟩)
  rw [(node_run lo v j).2] at call
  obtain rfl := Option.some.inj call
  have ready := native.repeat_saved policy (n:=2^(j+1)) (len.symm ▸ lo)
    (by rw [len];exact old) (by rw [len];exact c) (Nat.one_le_pow _ _ (by decide))
  unfold Blocks at ready
  rw [len] at ready
  exact (ready valid).base.2

theorem Real.paid_affine_in_class (policy : PrefixClass Accept) (closed : Closed Accept) (u : Real Accept Γ W) (m : cutLo r∈Γ)
    (inClass : Accept (W++[r])) (stable : Stable (W++[r])) (caseM : Raw.case (W++[r])=.M)
    (aff : Affine (W++[r])) : Ranked (W++[r]) := by
  have v := policy.valid inClass
  obtain ⟨Δ,t,lo,le,old,c⟩ := u.split_saved m
  obtain ⟨l,flight⟩ := (affine_snoc v).mp aff
  have run := affine_M v stable l flight
  apply (ranked_iff_acc v).mpr
  refine Acc.intro _ ?_
  rintro Q ⟨j,call⟩
  have valid := closed.step inClass (show StepR rawStep Q _ from ⟨j,call⟩)
  have eq := step_M caseM run call
  subst Q
  exact (t.slide_saved policy lo old (c.pre (List.take_prefix ..)) (by omega) valid).base.2

theorem Real.external_failure_in_class_moves (policy : PrefixClass Accept) (closed : Closed Accept) (u : Real Accept Γ W)
    (inClass : Accept (W++[r])) (stable : Stable (W++[r])) (fail : ¬Ranked (W++[r]))
    (ext : (Raw.case (W++[r])=.M ∧ cutLo r∈Γ) ∨ (Raw.case (W++[r])=.limit ∧ src r∈Γ)) :
    Raw.case (W++[r])=.M ∧ ¬Affine (W++[r]) := by
  rcases ext with ⟨caseM,m⟩|⟨caseE,m⟩
  · exact ⟨caseM,fun a=>fail (u.paid_affine_in_class policy closed m inClass stable caseM a)⟩
  have size := u.base.1
  obtain ⟨p,i,j,rfl⟩ := limit_shape size caseE
  exact (fail (u.paid_limit_in_class policy closed m inClass)).elim

#print axioms Real.external_failure_in_class_moves
end LogicUnity.Lanes.AstraA8.Transform.History.Sparse.Worlds
