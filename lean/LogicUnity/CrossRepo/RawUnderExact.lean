import LogicUnity.CrossRepo.RawRelativeMoving

/-! The relative frontier is exact. For a valid complete pattern P, a
rank of P gives a rank, validity and completeness for every member of
`Under P`. So `Ranked P` is equivalent to the one-row closure inside
`Under P`, and the reduction of `RawRelativeClosure` loses nothing.

Also: an induction principle for invariants of `Under P`, transitivity
of `Under`, and the single-child equivalence for a transient pattern. -/
namespace LogicUnity.CrossRepo.RawUnderExact

open Relation LogicUnity.TrackA LogicUnity.TrackA.Raw
open LogicUnity.Lanes.AstraA2 LogicUnity.Lanes.AstraA6.BlockAmplification
open LogicUnity.CrossRepo.RawBLPWellFormed RawOrderedCopy RawReplicaSweep RawStableCopy
open LogicUnity.CrossRepo.RawCallOrder RawMacroLeaves RawStableFrontier RawStablePrefixAccess
open LogicUnity.CrossRepo.RawCompleteReduction RawPointerAccessible RawTransientClosure
open LogicUnity.CrossRepo.RawLimitCofinal RawRelativeClosure RawAffineTransient RawRelativeMoving

/-- Invariants of `Under P`: true of P, kept by base-containing prefixes and by raw calls. -/
theorem under_inv {P : Pat} {I : Pat→Prop} (h0 : I P)
    (pre : ∀ {Y Z},Under P Y→I Y→Z<+:Y→base<+:Z→I Z)
    (step : ∀ {Y Z},Under P Y→I Y→StepR rawStep Z Y→I Z) : ∀ X,Under P X→I X := by
  intro X u
  induction u with
  | self => exact h0
  | pre u p b ih => exact pre u ih p b
  | step u s ih => exact step u ih s

theorem under_trans {P Y Z : Pat} (a : Under P Y) (b : Under Y Z) : Under P Z := by
  induction b with
  | self => exact a
  | pre _ p b ih => exact .pre ih p b
  | step _ s ih => exact .step ih s

/-- Everything below a valid complete ranked pattern is valid, complete and ranked. -/
theorem under_ranked {P : Pat} (v : Valid P) (s : Stable P) (r : Ranked P) :
    ∀ X,Under P X→Valid X ∧ Stable X ∧ Ranked X := by
  refine under_inv (I:=fun X=>Valid X ∧ Stable X ∧ Ranked X) ⟨v,s,r⟩ ?_ ?_
  · rintro Y Z _ ⟨vY,sY,rY⟩ p b
    have vZ : Valid Z := vY.prefix b p
    refine ⟨vZ,stable_prefix vY sY p,?_⟩
    by_cases full : Y.length≤ Z.length
    · rwa [p.eq_of_length_le full]
    · have two : 2≤ Z.length := by have := b.length_le; simpa [base] using this
      have strict := complete_proper_prefix_strict vY sY rY (k:=Z.length) two (by omega)
      rw [List.prefix_iff_eq_take.mp p]
      exact (ranked_iff_acc (by rw [←List.prefix_iff_eq_take.mp p]; exact vZ)).mpr
        (acc_transGen_iff.mp ((acc_transGen_iff.mpr ((ranked_iff_acc vY).mp rY)).inv strict))
  · rintro Y Z _ ⟨vY,sY,rY⟩ ⟨m,hz⟩
    have vZ := raw_call_valid vY hz
    exact ⟨vZ,raw_stable vY sY ⟨m,hz⟩,(ranked_iff_acc vZ).mpr (((ranked_iff_acc vY).mp rY).inv ⟨m,hz⟩)⟩

/-- The relative frontier condition is equivalent to a rank of P. -/
theorem ranked_iff_under {P : Pat} (v : Valid P) (s : Stable P) :
    Ranked P ↔ ∀ X,Under P X→Valid X→Stable X→Raw.case X=.M→Ranked X.dropLast→Ranked X :=
  ⟨fun r X u _ _ _ _=>(under_ranked v s r X u).2.2,ranked_of_under v s⟩

/-- The same with the closure asked only for rows that move a reference. -/
theorem ranked_iff_moving_under {P : Pat} (v : Valid P) (s : Stable P) :
    Ranked P ↔ ∀ X,Under P X→Valid X→Stable X→Raw.case X=.M→¬ Affine X→
      Ranked X.dropLast→Ranked X :=
  ⟨fun r X u _ _ _ _ _=>(under_ranked v s r X u).2.2,moving_under v s⟩

/-- Ranks pass down: a ranked valid complete P ranks every valid complete Q below it,
and the frontier condition for P contains the one for Q. -/
theorem under_mono {P Q : Pat} (u : Under P Q)
    (hyp : ∀ X,Under P X→Valid X→Stable X→Raw.case X=.M→Ranked X.dropLast→Ranked X) :
    ∀ X,Under Q X→Valid X→Stable X→Raw.case X=.M→Ranked X.dropLast→Ranked X :=
  fun X uX=>hyp X (under_trans u uX)

/-- A transient pattern has one raw child, so it is ranked exactly when the child is. -/
theorem ranked_iff_child {X Q : Pat} (v : Valid X) (c : Raw.case X=.M) (h : M X=some Q) :
    Ranked X ↔ Ranked Q := by
  have run : rawStep X 0=some Q := by simp [rawStep,c,h]
  have vQ := raw_call_valid v run
  rw [ranked_iff_acc v,ranked_iff_acc vQ]
  refine ⟨fun a=>a.inv ⟨0,run⟩,fun a=>Acc.intro _ ?_⟩
  rintro z ⟨m,hz⟩
  obtain rfl := step_M c h hz
  exact a

end LogicUnity.CrossRepo.RawUnderExact

#print axioms LogicUnity.CrossRepo.RawUnderExact.under_ranked
#print axioms LogicUnity.CrossRepo.RawUnderExact.ranked_iff_under
#print axioms LogicUnity.CrossRepo.RawUnderExact.ranked_iff_moving_under
#print axioms LogicUnity.CrossRepo.RawUnderExact.ranked_iff_child
