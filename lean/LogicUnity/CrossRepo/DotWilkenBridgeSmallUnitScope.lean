import LogicUnity.CrossRepo.DotWilkenBridgeLaterRows
import LogicUnity.CrossRepo.DotWilkenBridgeOneRowTracking

namespace LogicUnity.CrossRepo.DotWilkenBridgeSmallUnitScope
open Ordinal Wilken2021
open scoped Ordinal Classical
open Wilken2021W48IndexSegmentation Wilken2021W49UnitsBases Wilken2021W50CriticalKappa
open Wilken2021W53EvaluationReferences Wilken2021W54TrackingEvaluation
open DotWilkenBridgeLaterRows
noncomputable section

theorem small_unit_row_scope {r : Grid} {i : ℕ} {x b : O} {rest : List O}
    (N : NuRegularRows r) (seg : (initialSegment r).1=0)
    (hi : 1 ≤ i) (I : i ≤ r.length)
    (U : (unit r i).value=1) (R : rowAt r i=x::b::rest) :
    ers r i 2=[tEnd x] ∧ indexValue coreOps r i 2=coreOps.nu [tEnd x] b := by
  have ne : ¬(candidates r i).Nonempty := by
    rintro ⟨p,P⟩
    apply unit_one_excludes_any_eligible N U (ofLex p)
    exact candidate_exact.1 P
  have un : unit r i=⟨(1,0),1⟩ := by
    rw [unit_virtual ne,core_fallback_unit seg]
  have T : ers r i 2=[tEnd x] := by
    rw [ers_row_entry r hi (by decide : 1 ≤ (1:ℕ))]
    rw [rs_virtual r hi 1 (by simp [un])]
    simp [virtualRefs,core_no_segment_marks seg,rowRefs,R]
  have Q : r[i-1]?=some (x::b::rest) := by
    have E : i-1 < r.length := by omega
    simpa [rowAt,List.getElem?_eq_getElem E] using R
  have Z : nth r i 2=b := by simp [nth,entryAt,Q]
  exact ⟨T,by simp [indexValue,evalArgument,T,Z]⟩

/-- A unit-one row does not imply that its *entry* κ uses an empty
reference stack. It only resets the ν-stack at column two. -/
theorem small_unit_row_pair_recurrence {r : Grid} {i : ℕ} {x b : O} {rest : List O}
    (N : NuRegularRows r) (seg : (initialSegment r).1=0)
    (hi : 1 ≤ i) (I : i ≤ r.length)
    (U : (unit r i).value=1) (R : rowAt r i=x::b::rest) :
    ∃ p : O, valueAt coreOps r i 2 =
      p + (coreOps.kappa (ers r i 1) x +
        (coreOps.nu [tEnd x] b - coreOps.kappa (ers r i 1) (tEnd x))) := by
  have T := (small_unit_row_scope N seg hi I U R).2
  cases i with
  | zero => omega
  | succ i =>
    have Q : r[i]?=some (x::b::rest) := by
      have E : i < r.length := by omega
      rw [List.getElem?_eq_getElem E]
      simpa [rowAt,List.getElem?_eq_getElem E] using congrArg some R
    have Z : nth r (i+1) 1=x := by simp [nth,entryAt,Q]
    refine ⟨valueAt coreOps r i (rowAt r i).length,?_⟩
    rw [valueAt,valueAt,T,tailValue,indexValue]
    simp [evalArgument,endpoint,Z,add_assoc]

theorem unit_one_does_not_reset_kappa_scope :
    (unit correctedSample 2).value=1 ∧ ers correctedSample 2 1≠[] := by
  let E : O := ε_ ω
  have e : IsEps E := omega0_opow_epsilon _
  have tE : tEnd E=E :=
    tEnd_of_principal (principal_of_eps e) (one_lt_of_eps e).pos.ne'
  have tS : tEnd (E+1)=1 := by rw [tEnd_add _ one_ne_zero,tEnd_one]
  have eb : E < infOp 1 :=
    Wilken2021W28FirstEpsilonBand.eps_lt_inf ω le_rfl
  have seg : (initialSegment correctedSample).1=0 := by
    change (upsilonSeg E).1=0
    rw [upsilonSeg_eq_zero_iff.2 (eb.trans_eq upsilon_one.symm)]
  have ne : ¬(candidates correctedSample 2).Nonempty := by
    rintro ⟨p,P⟩
    obtain ⟨row,Row,L,M,B⟩ :=
      candidate_exact.1 (show toLex (ofLex p)∈candidates correctedSample 2 from P)
    have A : (ofLex p).1=0 := by omega
    simp [A,correctedSample] at Row
    subst row
    have C : (ofLex p).2=0 := by simp at M; omega
    have b : E≤1 := by
      simpa [A,C,endpoint,nth,entryAt,correctedSample,tE,tS,E] using B
    exact (one_lt_of_eps e).not_ge b
  constructor
  · rw [unit_virtual ne,core_fallback_unit seg]
  · rw [corrected_ref_triplet.2.2]
    simp

#print axioms unit_one_does_not_reset_kappa_scope
#print axioms small_unit_row_scope
#print axioms small_unit_row_pair_recurrence
end
end LogicUnity.CrossRepo.DotWilkenBridgeSmallUnitScope
