import LogicUnity.CrossRepo.DotWilkenHeightCycleNativeRho

namespace LogicUnity.CrossRepo.DotWilkenHeight
open Ordinal OriginalProblems.Patterns
open scoped Ordinal
open DotAnswerCoreWall (O A admissible_epsilon answer_add_closed tower tower_ge_one)
open RnCarlsonRow2Recurrence RnKappaRecursion RnCarlsonRecurrence
open Alexander313.Carlson (coreBound)

theorem crossing_requires_beyond_first_cycle_limit {R : Rows}
    (hR : presents (·≤2) false R) {s : O} (hs : s<A) (bad : A≤lhVal s) :
    ∃ α≤s, (ω:O)^α=α ∧ (ω:O)^(α*ω)<muVal R α := by
  by_contra h
  push Not at h
  let M := s*(s*ω+2)
  have wA := omega_lt_canonicalAnswer_two
  have twoA : (2:O)<A := by simpa using nat_lt_canonicalAnswer_two 2
  have M_A : M<A := RnCoreBoundEpsilonClosure.canonicalAnswer_two_mul_lt hs
    (answer_add_closed (RnCoreBoundEpsilonClosure.canonicalAnswer_two_mul_lt hs wA) twoA)
  have cap (α : O) (as : α≤s) (ep : (ω:O)^α=α) (η : O) (T : (ω:O)^η=muVal R α) :
      terminalCap R α η<M := by
    have ax := as.trans_lt hs
    have Q : η≤α*ω := (Ordinal.isNormal_opow Ordinal.one_lt_omega0).strictMono.le_iff_le.mp
      (T.trans_le (h α as ep))
    have C : terminalCap R α η<α*(α*ω+2) := by
      rcases Q.lt_or_eq with l|eq
      · exact (terminalCap_first_cycles hR ax ep l T).trans_le
          (mul_le_mul_right (add_le_add_left l.le 2) α)
      · exact eq.symm ▸ (terminalCap_cycle_limit_exact_bounds hR ax ep (eq ▸ T)).2
    have le : α*(α*ω+2)≤M := mul_le_mul' as (add_le_add_left (mul_le_mul_left as ω) 2)
    exact C.trans_le le
  have E := initial_terminal_caps_envelope hR hs cap s le_rfl
  have oneA : (1:O)<A := by simpa using nat_lt_canonicalAnswer_two 1
  have B := opow_lt_canonicalAnswer_two (answer_add_closed M_A oneA)
  have L := opow_lt_canonicalAnswer_two (opow_lt_canonicalAnswer_two
    (answer_add_closed (answer_add_closed B hs) oneA))
  exact bad.not_gt (E.trans L)

theorem cycle_limit_no_initial_crossing {R : Rows}
    (hR : presents (·≤2) false R) {s : O} (hs : s<A)
    (bounds : ∀ α≤s, (ω:O)^α=α → muVal R α≤(ω:O)^(α*ω)) : lhVal s<A := by
  by_contra! bad
  obtain ⟨α,as,ep,v⟩ := crossing_requires_beyond_first_cycle_limit hR hs bad
  exact v.not_ge (bounds α as ep)

#print axioms crossing_requires_beyond_first_cycle_limit
#print axioms cycle_limit_no_initial_crossing
end LogicUnity.CrossRepo.DotWilkenHeight
