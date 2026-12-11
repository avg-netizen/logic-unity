import LogicUnity.CrossRepo.OmegaSuccessorOwnPolynomialCarry

/-! The next lower omega-tail under any polynomial behind a
protected finite successor of a finite multiple of the omega exponent. -/
namespace LogicUnity.CrossRepo

open Ordinal Order OriginalProblems.Patterns Proofs.Dec8 Proofs.N61
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA6
open LogicUnity.Lanes.OpusA4
open scoped Ordinal Classical

private abbrev O := Ordinal.{0}
variable {R : Rows}

theorem ownMultipleSuccessor_poly_finite_tail (hR : presents (·≤1) true R)
    {k j N : ℕ} (kp : 2≤k) (jp : 0<j) (p : OmegaPolynomial N) {c : O} (cp : 0<c) {f : O→O}
    (hf : EpsilonBase f) (feps : ∀ i, (ω : O)^f i=f i)
    (base : ∀ {a : O}, (ω : O)^a=a → max p.floor c<a →
      (R 1 a (multipleSuccessorPower a k j+omegaMultiplePower a k*c+p.eval a) ↔ a∈Set.range f))
    {a : O} (ea : (ω : O)^a=a) (ca : max p.floor c<a) (d : ℕ) :
    R 1 a (multipleSuccessorPower a k j+omegaMultiplePower a k*c+p.eval a+nestedPower a d) ↔ Sd d f a=a := by
  let C := PowerContext.hole d
  have E (x : O) : C.ownMultipleSuccessorPolyTop p c k j x=multipleSuccessorPower x k j+omegaMultiplePower x k*c+p.eval x := by
    simp [C,PowerContext.ownMultipleSuccessorPolyTop,PowerContext.prefix]
  have eps (v i : O) : (ω : O)^(veblenWith f (0+v) i)=veblenWith f (0+v) i := by
    rw [zero_add]
    obtain rfl|vp := eq_zero_or_pos v
    · rw [veblenWith_zero]; exact feps i
    · have H := veblenWith_veblenWith_of_lt hf.normal vp i
      rw [veblenWith_zero] at H
      exact hf.epsilon _ H
  have H := C.ownMultipleSuccessorPolyCarry hR p kp jp cp d hf
    (Or.inl (show (0:O)=0 from rfl)) eps
    (fun {x} ex cx=>by
      rw [E,veblenWith_zero]
      exact base ex ((le_max_left _ _).trans_lt cx))
    ea (by simpa [C,PowerContext.floor] using ca)
  simpa only [E] using H

theorem original_ownMultipleSuccessor_poly_tail (hR : presents (·≤1) true R)
    {k j N : ℕ} (kp : 2≤k) (jp : 0<j) (p : OmegaPolynomial N) {c : O} (cp : 0<c) {f : O→O}
    (hf : EpsilonBase f) (feps : ∀ i, (ω : O)^f i=f i)
    (base : ∀ {a : O}, (ω : O)^a=a → max p.floor c<a →
      (R 1 a (multipleSuccessorPower a k j+omegaMultiplePower a k*c+p.eval a) ↔ a∈Set.range f))
    {a : O} (ea : (ω : O)^a=a) (ca : max p.floor c<a) :
    R 1 a (multipleSuccessorPower a k j+omegaMultiplePower a k*c+p.eval a+a^ω) ↔ a∈Set.range (omegaCarryRange f) := by
  have lo : a≤multipleSuccessorPower a k j+omegaMultiplePower a k*c+p.eval a :=
    (epsilon_lt_multipleSuccessorPower ea (by omega : 0<k) j).le.trans (le_self_add.trans le_self_add)
  exact (higher_omega_tail_boundary_from_finite hR ea lo
    (ownMultipleSuccessor_poly_finite_tail hR kp jp p cp hf feps base ea ca)).trans (omegaCarryRange_iff hf a).symm

end LogicUnity.CrossRepo

#print axioms LogicUnity.CrossRepo.original_ownMultipleSuccessor_poly_tail
