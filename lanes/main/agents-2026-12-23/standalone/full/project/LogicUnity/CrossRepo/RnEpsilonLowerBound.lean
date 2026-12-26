-- Origin: logic-unity, module LogicUnity.CrossRepo.RnEpsilonLowerBound; 67 of 216 lines, cut by cut.py.
-- Author: no record of the author, added 2026-12-14.
import LogicUnity.CrossRepo.RnExtentContinuity
import LogicUnity.CrossRepo.RnLowChains
import LogicUnity.TrackA.TowerE
import R1Calculator.Correctness

/-! # RnEpsilonLowerBound

5 of the 15 declarations of the library file are kept. Used by other files, or end theorems, in the namespace LogicUnity.CrossRepo.RnEpsilonLowerBound:
`exists_note_of_lt_epsilon`, `no_pureR1_predecessor_epsilon`, `no_cofinal_pureR1_predecessors_of_le_epsilon`.
-/

namespace LogicUnity.CrossRepo.RnEpsilonLowerBound

open Ordinal OriginalProblems.Patterns R1Calculator R1Calculator.OrderedForest

open LogicUnity.TrackA

open LogicUnity.CrossRepo.RnLowChains LogicUnity.CrossRepo.RnExtentContinuity

/-- Actual ordinals below ε₀ have normal notes. The bound is supplied by
the already verified cofinal PhiW forest subsequence. -/
theorem exists_note_of_lt_epsilon {α : Ord} (hα : α < ε₀) :
    ∃ a : NONote, a.repr = α := by
  rw [← iSup_PhiW_fund] at hα
  obtain ⟨m, hm⟩ := Ordinal.lt_iSup_iff.mp hα
  have hm' : α < (toUp (PhiW (2 ^ (m + 1) - 1))).weight.repr := by
    rw [toUp_weight]
    exact hm
  exact exists_nonote_repr_of_lt
    ⟨(toUp (PhiW (2 ^ (m + 1) - 1))).weight, Forest.weight_nf _⟩ hm'

/-- Every proper pure-R₁ edge between normal notes strictly decreases its
final CNF exponent. This is an ordinal rank for increasing proper edges. -/
theorem lastExponent_lt_of_strict_pureR1 {a b : NONote}
    (hab : a.repr < b.repr) (hR : PureR1.R1 a.repr b.repr) :
    (lastExponent b.val).repr < (lastExponent a.val).repr := by
  by_contra hn
  have hround : a.repr + ω ^ (lastExponent a.val).repr ≤ b.repr :=
    principal_rounding b.property hab (le_of_not_gt hn)
  have hend := ((PureR1.endpoint_semantic a b.repr).1 hR).2
  have hsmall : (endpointNF a).repr < a.repr + ω ^ (lastExponent a.val).repr := by
    haveI : ONote.NF a.val := a.property
    haveI : ONote.NF (principalSum (lastExponent a.val)) :=
      principalSum_nf (lastExponent_nf a.property)
    change (a.val + principalSum (lastExponent a.val)).repr < _
    rw [ONote.repr_add]
    exact (add_lt_add_iff_left a.repr).2
      (principalSum_repr_lt_omega_opow (lastExponent_nf a.property))
  exact hsmall.not_ge (hround.trans hend)

/-- Cofinal incoming pure-R₁ predecessors below a represented bound would
produce an infinite descent in the final CNF exponent. -/
theorem no_cofinal_pureR1_predecessors_of_lt_epsilon {c : Ord}
    (h0 : 0 < c) (hc : c < ε₀) :
    ¬ ∀ p < c, ∃ x < c, p < x ∧ PureR1.R1 x c := by
  intro hC
  have hAll : ∀ a : NONote, a.repr < c → PureR1.R1 a.repr c → False := by
    intro a
    refine (InvImage.wf (fun x : NONote => (lastExponent x.val).repr) Ordinal.lt_wf).induction
      (C := fun x => x.repr < c → PureR1.R1 x.repr c → False) a ?_
    intro a ih ha hR
    obtain ⟨y, hy, hay, hyr⟩ := hC a.repr ha
    obtain ⟨b, hb⟩ := exists_note_of_lt_epsilon (hy.trans hc)
    have hab : a.repr < b.repr := by simpa only [hb] using hay
    have habR : PureR1.R1 a.repr b.repr := by
      simpa only [hb] using PureR1.R1_between hR hay.le hy.le
    exact ih b (lastExponent_lt_of_strict_pureR1 hab habR)
      (by simpa only [hb] using hy) (by simpa only [hb] using hyr)
  obtain ⟨x, hx, _, hxr⟩ := hC 0 h0
  obtain ⟨a, ha⟩ := exists_note_of_lt_epsilon (hx.trans hc)
  exact hAll a (by simpa only [ha] using hx) (by simpa only [ha] using hxr)

/-- Every source below ε₀ has its entire pure-R₁ interval below ε₀. -/
theorem no_pureR1_predecessor_epsilon {x : Ord} (hx : x < ε₀) :
    ¬ PureR1.R1 x ε₀ := by
  obtain ⟨a, rfl⟩ := exists_note_of_lt_epsilon hx
  intro hR
  have hend := ((PureR1.endpoint_semantic a ε₀).1 hR).2
  exact (note_repr_lt_epsilon (endpointNF a).val).not_ge hend

/-- Uniform endpoint-inclusive obstruction used by the row-2 source
induction. -/
theorem no_cofinal_pureR1_predecessors_of_le_epsilon {c : Ord}
    (h0 : 0 < c) (hc : c ≤ ε₀) :
    ¬ ∀ p < c, ∃ x < c, p < x ∧ PureR1.R1 x c := by
  rcases hc.lt_or_eq with hlt | rfl
  · exact no_cofinal_pureR1_predecessors_of_lt_epsilon h0 hlt
  · intro hC
    obtain ⟨x, hx, _, hR⟩ := hC 0 h0
    exact no_pureR1_predecessor_epsilon hx hR

end LogicUnity.CrossRepo.RnEpsilonLowerBound
