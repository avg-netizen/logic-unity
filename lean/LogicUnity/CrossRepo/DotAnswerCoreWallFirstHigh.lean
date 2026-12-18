import LogicUnity.CrossRepo.DotAnswerCoreWallTaggedEnvelope
import LogicUnity.CrossRepo.DotAnswerCoreWallPublishedBridge

namespace LogicUnity.CrossRepo.DotAnswerCoreWall
open Ordinal OriginalProblems.Patterns
open scoped Ordinal
open RnKappaRecursion RnCarlsonRow2Recurrence
open RnCarlsonRecurrence (nat_lt_canonicalAnswer_two isSuccLimit_omega0_opow)

theorem first_high_epsilon_fixed {rows : Rows} (hR : presents (·≤2) false rows)
    {α : O} (aA : α<A) (he : (ω:O)^α=α)
    (small : ∀ β<α, (ω:O)^β=β → muVal rows β < (ω:O)^ω) :
    kappaVal rows α=α := by
  have p := zero_lt_one.trans (admissible_epsilon he).1
  have l := he ▸ isSuccLimit_omega0_opow p
  apply (RnAnswerCoreReduction.kappaVal_eq_self_iff hR l aA).mpr
  intro ξ xα
  have s1 : ξ+1 < α := l.succ_lt xα
  have bound : tower (ξ+1)<α := by
    have exp_closed {x : O} (xa : x<α) : (ω:O)^x<α :=
      ((Ordinal.opow_lt_opow_iff_right Ordinal.one_lt_omega0).mpr xa).trans_eq he
    exact exp_closed (exp_closed s1)
  have env := initial_small_mu_envelope hR (xα.trans aA)
    (fun β bξ e => small β (bξ.trans_lt xα) e) ξ le_rfl
  exact env.trans bound

theorem obstruction_start_eq_answer_has_earlier_high {rows : Rows}
    (hR : presents (·≤2) false rows) {α : O} (aA : α<A) (he : (ω:O)^α=α)
    (h : kappaVal rows α=A) :
    ∃ β<α, (ω:O)^β=β ∧ (ω:O)^ω≤muVal rows β := by
  by_contra hn
  push Not at hn
  exact aA.ne ((first_high_epsilon_fixed hR aA he hn).symm.trans h)

#print axioms first_high_epsilon_fixed
#print axioms obstruction_start_eq_answer_has_earlier_high
end LogicUnity.CrossRepo.DotAnswerCoreWall
