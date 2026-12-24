import BysTest
import LogicUnity.CrossRepo.RnFirstPairWitness
import LogicUnity.CrossRepo.RnGeneralCoreHierarchy

/-!
# The reflection relations of stage 0 do not break up into sizes of steps

* `one_not_steps`: **Carlson's ≤₁ on the ordinals** (order alone, the relation `PureR1.R1` of the calculator): below ε₀ no x reaches an indecomposable y > x, but ε₀ reaches all y ≥ ε₀.
* `two_not_steps`: **≤₂**, for every presentation of the first two relations: a pair x <₂ y has x ≥ ε₀·ω. `row_one_not_steps`: ≤₁ of the order of two relations.
-/

namespace LogicUnity.CrossRepo.MainBenchBys
open Cardinal Ordinal Set
open LogicUnity.CrossRepo.MainBenchElf
open OriginalProblems.Patterns
open R1Calculator

set_option autoImplicit false

/-- **≤₁ does not break up.** -/
theorem one_not_steps : ¬ Steps fun ρ : Fin 2 → Ordinal.{0} => PureR1.R1 (ρ 0) (ρ 1) := fun H => by
  have K := (H.and (Steps.lt 0 1)).and (steps_indec.{0}.sub fun _ => (1 : Fin 2))
  refine not_steps (ρ := ![ε₀, ω ^ Order.succ (ε₀ : Ordinal.{0})]) ?_ ?_ K
  · have l : (ε₀ : Ordinal.{0}) < ω ^ Order.succ (ε₀ : Ordinal.{0}) := (Order.lt_succ _).trans_le (right_le_opow _ one_lt_omega0)
    exact ⟨⟨RnFirstPairWitness.epsilon_reaches l.le, l⟩, _, rfl⟩
  · rintro ρ ⟨⟨r, l⟩, e, he⟩
    change ρ 1 = ω ^ e at he
    refine ⟨0, not_lt.mp fun q => ?_⟩
    obtain ⟨a, ha⟩ := RnEpsilonLowerBound.exists_note_of_lt_epsilon q
    rw [← ha] at r l
    have h1 := ((PureR1.endpoint_semantic a _).1 r).2
    rw [he] at h1 l
    exact absurd (endpoint_lt_principal_bound a.2 l) (not_lt.mpr h1)

variable {rows : Rows} (hR : presents (· ≤ 2) false rows)
include hR

/-- **≤₂ does not break up.** -/
theorem two_not_steps : ¬ Steps fun ρ : Fin 2 → Ordinal.{0} => rows 2 (ρ 0) (ρ 1) := fun H => by
  refine not_steps (ρ := ![ε₀ * ω, ε₀ * ω + ε₀]) ?_ ?_ (H.and (Steps.lt 0 1))
  · exact ⟨RnFirstPairWitness.firstPair_witness_of_presents hR, RnTopPoint.w_lt_we⟩
  · rintro ρ ⟨r, l⟩
    have := RnFirstPairMinima.firstSource_le l r
    rw [RnFirstPairWitness.firstSource_eq_epsilon_mul_omega hR] at this
    exact ⟨0, (le_mul_left _ omega0_pos).trans this⟩

/-- **Nor does ≤₁ of the order of two relations.** -/
theorem row_one_not_steps : ¬ Steps fun ρ : Fin 2 → Ordinal.{0} => rows 1 (ρ 0) (ρ 1) := fun H => by
  have K := (H.and (Steps.lt 0 1)).and (steps_indec.{0}.sub fun _ => (1 : Fin 2))
  have e0 : ω ^ (ε₀ : Ordinal.{0}) = ε₀ := omega0_opow_epsilon 0
  have eP : (ε₀ : Ordinal.{0}) ≤ RnSerialCalibration.P := RnIndexCalibration.eps_lt_P.le
  refine not_steps (ρ := ![ε₀, ω ^ Order.succ (ε₀ : Ordinal.{0})]) ?_ ?_ K
  · have l : (ε₀ : Ordinal.{0}) < ω ^ Order.succ (ε₀ : Ordinal.{0}) := (Order.lt_succ _).trans_le (right_le_opow _ one_lt_omega0)
    have p : ω ^ Order.succ (ε₀ : Ordinal.{0}) ≤ RnSerialCalibration.P := by
      rw [opow_succ, e0]; exact RnSerialCalibration.w_lt_P.le
    exact ⟨⟨(RnSerialCalibration.agree_P hR p).mpr (RnFirstPairWitness.epsilon_reaches l.le), l⟩, _, rfl⟩
  · rintro ρ ⟨⟨r, l⟩, e, he⟩
    change ρ 1 = ω ^ e at he
    change ρ 0 < ρ 1 at l
    refine ⟨0, not_lt.mp fun q => ?_⟩
    obtain ⟨d, r, l, hd⟩ : ∃ d : Ordinal.{0}, rows 1 (ρ 0) (ω ^ d) ∧ ρ 0 < ω ^ d ∧ ω ^ d ≤ RnSerialCalibration.P := by
      rcases le_total (ρ 1) ε₀ with k | k
      · exact ⟨e, he ▸ r, he ▸ l, he ▸ k.trans eP⟩
      · exact ⟨ε₀, e0.symm ▸ Proofs.N61.rowOne_between hR (by decide) q.le k r, e0.symm ▸ q, e0.symm ▸ eP⟩
    obtain ⟨a, ha⟩ := RnEpsilonLowerBound.exists_note_of_lt_epsilon q
    rw [← ha] at r l
    exact absurd (endpoint_lt_principal_bound a.2 l) (not_lt.mpr ((PureR1.endpoint_semantic a _).1 ((RnSerialCalibration.agree_P hR hd).mp r)).2)

end LogicUnity.CrossRepo.MainBenchBys

#print axioms LogicUnity.CrossRepo.MainBenchBys.one_not_steps
#print axioms LogicUnity.CrossRepo.MainBenchBys.two_not_steps
