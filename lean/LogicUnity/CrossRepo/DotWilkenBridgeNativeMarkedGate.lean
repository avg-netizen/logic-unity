import LogicUnity.CrossRepo.DotWilkenBridgeAllNonterminalWidths
import LogicUnity.CrossRepo.DotWilkenBridgeFirstPhaseBar

namespace LogicUnity.CrossRepo.DotWilkenBridgeNativeMarkedGate
open Ordinal Order OriginalProblems.Patterns
open scoped Classical Ordinal
open DotAnswerCoreWall (O A rel1 admissible_epsilon)
open RnCarlsonRecurrence RnKappaRecursion RnCarlsonRow2Recurrence DotWilkenHeight
open DotWilkenBridgeEpsilonHullArithmetic DotWilkenBridgeEpsilonHullCharts
open DotWilkenBridgeFirstPhaseBar (closed_bar_gate)
noncomputable section

theorem gate_respects_linked_floor {R : Rows} (hR : presents (·≤2) false R)
    {a b k ξ ζ i j r : O} (aA : a<A) (bA : b<A) (S : Setup a b k)
    (Ka : kappaVal R a=a) (Kb : kappaVal R b=b)
    (Ha : ξ<muVal R a) (Hb : ζ<muVal R b)
    (Rr : r<k) (J : Linked a b k (a*i) (b*j))
    (X : a*i+r<nuWidth R a ξ) (Y : b*j+r<nuWidth R b ζ)
    (LR : rel1 a (a*i) (nuWidth R a ξ) ↔ rel1 b (b*j) (nuWidth R b ζ)) :
    R 1 (nuVal R a ξ+(a*i+r)) (nuVal R a (ξ+1)) ↔
    R 1 (nuVal R b ζ+(b*j+r)) (nuVal R b (ζ+1)) := by
  obtain ⟨u,U⟩ := nuWidth_grid hR aA S.A Ha
  obtain ⟨v,V⟩ := nuWidth_grid hR bA S.B Hb
  rw [Ka] at U
  rw [Kb] at V
  have ap := (admissible_epsilon S.A).1.pos
  have bp := (admissible_epsilon S.B).1.pos
  have I : i < u+1 := (mul_lt_mul_iff_right₀ ap).1 (le_self_add.trans_lt (X.trans_eq U))
  have J' : j < v+1 := (mul_lt_mul_iff_right₀ bp).1 (le_self_add.trans_lt (Y.trans_eq V))
  have W := nuWidth_endpoint hR aA S.A Ha
  have W' := nuWidth_endpoint hR bA S.B Hb
  rw [U] at W
  rw [V] at W'
  have EA := closed_bar_gate hR aA S.A Ha (Ka.symm ▸ W) I ((Rr.trans_le S.KA).trans_eq Ka.symm)
  have EB := closed_bar_gate hR bA S.B Hb (Kb.symm ▸ W') J' ((Rr.trans_le S.KB).trans_eq Kb.symm)
  rw [Ka,add_assoc] at EA
  rw [Kb,add_assoc] at EB
  have iq : i=0 ↔ j=0 := by
    have L := linked_eq S J (linked_const S.k0)
    simpa only [mul_eq_zero,ap.ne',bp.ne',false_or] using L
  rw [U,V] at LR
  rw [EA,EB,iq,LR]

#print axioms gate_respects_linked_floor
end
end LogicUnity.CrossRepo.DotWilkenBridgeNativeMarkedGate
