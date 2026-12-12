import LogicUnity.CrossRepo.OmegaPolynomialFiniteCarry
import LogicUnity.CrossRepo.CompoundOmegaCoefficientRange

/-! The next omega-tail after any calibrated finite higher-band
polynomial, not just two adjacent nonzero bands. -/
namespace LogicUnity.CrossRepo

open Ordinal Order OriginalProblems.Patterns Proofs.Dec8 Proofs.N61
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA6
open LogicUnity.Lanes.OpusA4
open scoped Ordinal Classical

private abbrev O := Ordinal.{0}
variable {R : Rows}

theorem polynomial_finite_tail (hR : presents (·≤1) true R)
    {N : ℕ} (np : N≠0) (p : OmegaPolynomial N) (pp : p.floor≠0) {b : O} (bp : 0<b) {f : O→O}
    (hf : EpsilonBase f) (feps : ∀ i, (ω : O)^f i=f i)
    (base : ∀ {a : O}, (ω : O)^a=a → max b p.floor<a →
      (R 1 a (higherOmegaPower a N*b+p.eval a) ↔ a∈Set.range f))
    {a : O} (ea : (ω : O)^a=a) (ca : max b p.floor<a) (d : ℕ) :
    R 1 a (higherOmegaPower a N*b+p.eval a+nestedPower a d) ↔ Sd d f a=a := by
  let C := PowerContext.hole d
  have E (x : O) : C.polynomialOmegaTop p b x=higherOmegaPower x N*b+p.eval x := by
    simp [C,PowerContext.polynomialOmegaTop,PowerContext.prefix]
  have eps (v i : O) : (ω : O)^(veblenWith f (0+v) i)=veblenWith f (0+v) i := by
    rw [zero_add]
    obtain rfl|vp := eq_zero_or_pos v
    · rw [veblenWith_zero]; exact feps i
    · have H := veblenWith_veblenWith_of_lt hf.normal vp i
      rw [veblenWith_zero] at H
      exact hf.epsilon _ H
  have H := C.polynomialOmegaCarry hR p bp pp np d hf
    (Or.inl (show (0:O)=0 from rfl)) eps
    (fun {x} ex cx=>by
      rw [E,veblenWith_zero]
      exact base ex ((le_max_left _ _).trans_lt cx))
    ea (by simpa [C,PowerContext.floor] using ca)
  simpa only [E] using H

theorem original_polynomial_omega_tail (hR : presents (·≤1) true R)
    {N : ℕ} (np : N≠0) (p : OmegaPolynomial N) {b : O} (bp : 0<b) {f : O→O}
    (hf : EpsilonBase f) (feps : ∀ i, (ω : O)^f i=f i)
    (base : ∀ {a : O}, (ω : O)^a=a → max b p.floor<a →
      (R 1 a (higherOmegaPower a N*b+p.eval a) ↔ a∈Set.range f))
    {a : O} (ea : (ω : O)^a=a) (ca : max b p.floor<a) :
    R 1 a (higherOmegaPower a N*b+p.eval a+a^ω) ↔ a∈Set.range (omegaCarryRange f) := by
  by_cases pz : p.floor=0
  · have eq (x : O) : p.eval x=0 := p.eval_eq_zero_of_floor x pz
    have C := original_higher_omega_coefficient_tail_limit hR np bp hf feps
      (fun {x} ex cx=>by
        have cap : max b p.floor<x := by simpa only [pz,max_eq_left zero_le] using cx
        simpa only [eq,add_zero] using (base ex cap))
      ea ((le_max_left _ _).trans_lt ca)
    simpa only [eq,add_zero] using C
  · have lo : a≤higherOmegaPower a N*b+p.eval a := by
      have le : higherOmegaPower a N≤higherOmegaPower a N*b := by
        simpa only [mul_one] using mul_le_mul_right (Order.one_le_iff_pos.mpr bp) _
      exact (epsilon_lt_higherOmegaPower ea N).le.trans (le.trans le_self_add)
    exact (higher_omega_tail_boundary_from_finite hR ea lo
      (polynomial_finite_tail hR np p pz bp hf feps base ea ca)).trans (omegaCarryRange_iff hf a).symm

end LogicUnity.CrossRepo

#print axioms LogicUnity.CrossRepo.original_polynomial_omega_tail
