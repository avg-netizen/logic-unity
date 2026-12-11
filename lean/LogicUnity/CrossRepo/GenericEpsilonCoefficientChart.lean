import LogicUnity.CrossRepo.OriginalOmegaPowerPhase
import LogicUnity.Lanes.AstraA6.FiniteArityComparison

/-! The ordinal part of the carry argument for any positive normal
epsilon base. It does not depend on a pre-existing raw action. -/
namespace LogicUnity.CrossRepo

open Ordinal Order OriginalProblems.Patterns Proofs.Dec8 Proofs.N61
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA6
open LogicUnity.Lanes.OpusA4 LogicUnity.Lanes.AstraA2.Operators
open scoped Ordinal Classical

private abbrev O := Ordinal.{0}
variable {R : Rows} {f : O→O}

theorem epsilonBase_omegaPowerRange (hR : presents (· ≤ 1) true R) :
    EpsilonBase omegaPowerRange := by
  refine ⟨omegaPowerRange_normal,?_,?_⟩
  · have ha := (smallVeblen_least_original_omega_power hR).1.1
    rw [omegaPowerRange_zero hR]
    exact epsilon_pos ha
  · intro a fixed
    exact (cal_level 0 1).epsilon _ ((mem_omegaPowerRange_iff.mp ⟨a,fixed⟩) 0)

theorem generic_range_Lv_limit (d : ℕ) (hf : EpsilonBase f) {l a : O} (lim : IsSuccLimit l) :
    a∈Set.range (Lv (Sd d) f l) ↔ ∀ j<l, Lv (Sd d) f j a=a := by
  rw [Lv_limit _ _ lim,mem_range_derivFamily (fun j : Set.Iio l=>(epsilonBase_Lv d hf j.1).normal)]
  exact Subtype.forall

theorem generic_coefficient_range (d : ℕ) (hf : EpsilonBase f) (c a : O) :
    coefficientTest (Sd d) f c a ↔ a∈Set.range (veblenWith (Lv (Sd d) f c) (squarePhaseShift c)) := by
  have N := (epsilonBase_Lv d hf c).normal
  by_cases h : IsSuccLimit c
  · simp [coefficientTest,squarePhaseShift,h,veblenWith_zero]
  · simp [coefficientTest,squarePhaseShift,h,veblenWith_one N,mem_range_deriv N]

theorem generic_coefficient_stage_eps (d : ℕ) (hf : EpsilonBase f) (c u i : O) :
    (ω : O)^(veblenWith (Lv (Sd d) f c) (squarePhaseShift c+u) i)=
      veblenWith (Lv (Sd d) f c) (squarePhaseShift c+u) i := by
  let j := squarePhaseShift c+u
  let x := veblenWith (Lv (Sd d) f c) j i
  have N := epsilonBase_Lv d hf c
  by_cases jz : j=0
  · have lim : IsSuccLimit c := by
      by_contra hn
      have E : j=1+u := by simp [j,squarePhaseShift,hn]
      have one : (1:O)≤j := E.symm ▸ le_self_add
      rw [jz] at one
      exact zero_lt_one.not_ge one
    change (ω : O)^x=x
    have E : x=Lv (Sd d) f c i := by simp [x,jz,veblenWith_zero]
    rw [E]
    have H := (generic_range_Lv_limit d hf lim).mp ⟨i,rfl⟩ 0 lim.bot_lt
    rw [Lv_zero] at H
    exact hf.epsilon _ H
  · have H := veblenWith_veblenWith_of_lt N.normal (pos_of_ne_zero jz) i
    rw [veblenWith_zero] at H
    exact N.epsilon _ H

private theorem omega_mul_epsilon {a : O} (ea : (ω : O)^a=a) : ω*a=a := by
  calc ω*a=(ω : O)^1*ω^a := by rw [opow_one,ea]
    _ = (ω : O)^(1+a) := (opow_add ω 1 a).symm
    _ = a := by rw [one_add_of_omega0_le (omega_lt_of_epsilon ea).le,ea]

/-- At the source coefficient, a normal enumeration range is exactly
the next higher diagonal fixed-point condition. -/
theorem generic_coefficient_self (d : ℕ) (hf : EpsilonBase f) {a : O} (ea : (ω : O)^a=a) :
    coefficientTest (Sd d) f a a ↔ Sd (d+1) f a=a := by
  have lim := epsilon_is_limit ea
  rw [coefficientTest,if_pos lim]
  change a∈Set.range (Lv (Sd d) f a) ↔ Lv (Sd d) f (ω*a) 0=a
  rw [omega_mul_epsilon ea]
  have lo : a≤Lv (Sd d) f a 0 := by
    rw [Lv_eq_rangeHierarchy_limit d hf lim]
    exact (rangeHierarchy_diag_normal (higherDerivative_step d) hf.normal hf.positive).strictMono.le_apply
  constructor
  · rintro ⟨i,eq⟩
    exact le_antisymm (((epsilonBase_Lv d hf a).normal.monotone zero_le).trans_eq eq) lo
  · exact fun h=>⟨0,h⟩

end LogicUnity.CrossRepo

#print axioms LogicUnity.CrossRepo.generic_coefficient_self
