import LogicUnity.CrossRepo.TripleOmegaDoubleBoundary
import LogicUnity.CrossRepo.IV6CalibratedCapIntervals

/-! Exact outgoing cap intervals from the uniform finite tower and
from the later whole-band copy. All the witnesses lie inside the
actual adjacent first-level band, not in an unconstrained class. -/
namespace LogicUnity.CrossRepo
open Ordinal Order OriginalProblems.Patterns Proofs.Dec8 Proofs.N61
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA6
open LogicUnity.Lanes.OpusA4
open scoped Ordinal Classical
private abbrev O := Ordinal.{0}
variable {R : Rows}

theorem cofinal_adjacent_finite_tower_brackets (hR : presents (·≤1) true R) (a : O) (i : ℕ) :
    let b := nextEpsLevel hR a 1
    ∀ p<b,∃ d,p<d ∧ a<d ∧ d<b ∧ (ω:O)^d=d ∧
      multipleSuccessorPower d 2 (i+2) ≤ insideCap hR a 1 d ∧
      insideCap hR a 1 d<multipleSuccessorPower d 2 (i+3) := by
  have F := finiteSuccessorRanges_base hR i
  apply cofinal_calibrated_cap_brackets hR a F.1.normal F.2
    (finite_successor_ranges_next_fixes hR i)
  · exact fun e=>(epsilon_lt_multipleSuccessorPower e (by decide : 0<(2:ℕ)) _).le
  · exact fun e=>(epsilon_lt_multipleSuccessorPower e (by decide : 0<(2:ℕ)) _).le
  · exact fun e=>(multipleSuccessorPower_inside hR e 2 _).le
  · exact every_finite_successor_exponent_iff hR i
  · simpa only [show i+1+2=i+3 by omega] using
      (fun {a} e=>every_finite_successor_exponent_iff hR (i+1) (a:=a) e)

theorem tripleOmegaDoubleRange_fixes_lower (hR : presents (·≤1) true R) (i : O) :
    tripleOmegaLowerRange (tripleOmegaDoubleRange i)=tripleOmegaDoubleRange i := by
  let a := tripleOmegaDoubleRange i
  obtain ⟨j,E⟩ := (omega_multiple_tail_limit_range (tripleOmegaRange_base hR)).mp
    (show a∈Set.range (omegaMultipleTailLimitRange tripleOmegaRange) from ⟨i,rfl⟩) 0
  obtain ⟨B,F⟩ := lowerOmegaLimitRange_base (tripleOmegaRange_base hR)
  let g := anchorCountCarry tripleOmegaLowerRange
  have H : g (heldScalarDiagonal g j)=heldScalarDiagonal g j :=
    heldScalarDiagonal_diagonal.2 (anchorCountCarry_base_of_base B F).normal
      (anchorCountCarry_base_of_base B F).positive j
  change heldScalarDiagonal g j=a at E
  rw [E] at H
  have L := anchorCountCarry_diagonal.2 B.normal B.positive a
  change tripleOmegaLowerRange (g a)=g a at L
  rwa [H] at L

theorem cofinal_lower_to_double_triple_brackets (hR : presents (·≤1) true R) (a : O) :
    let b := nextEpsLevel hR a 1
    ∀ p<b,∃ d,p<d ∧ a<d ∧ d<b ∧ (ω:O)^d=d ∧
      omegaMultiplePower d 3+omegaMultiplePower d 2 ≤ insideCap hR a 1 d ∧
      insideCap hR a 1 d<omegaMultiplePower d 3+omegaMultiplePower d 3 := by
  have B := lowerOmegaLimitRange_base (tripleOmegaRange_base hR)
  apply cofinal_calibrated_cap_brackets hR a B.1.normal B.2 (tripleOmegaDoubleRange_fixes_lower hR)
  · exact fun e=>(omegaMultiplePower_gt_source e (by decide : 0<(3:ℕ))).le.trans le_self_add
  · exact fun e=>(omegaMultiplePower_gt_source e (by decide : 0<(3:ℕ))).le.trans le_self_add
  · intro x e
    have N := nextEpsLevel_isLeast hR x 0
    have P : IsPrincipal (·+·) (nextEpsLevel hR x 0) := N.1.1 ▸ isPrincipal_add_omega0_opow _
    have A := omegaMultiplePower_lt_epsilon e N.1.1 N.1.2 3
    exact (P A A).le
  · exact triple_omega_plus_lower_iff hR
  · exact triple_omega_double_iff hR

end LogicUnity.CrossRepo

#print axioms LogicUnity.CrossRepo.cofinal_adjacent_finite_tower_brackets
#print axioms LogicUnity.CrossRepo.cofinal_lower_to_double_triple_brackets
