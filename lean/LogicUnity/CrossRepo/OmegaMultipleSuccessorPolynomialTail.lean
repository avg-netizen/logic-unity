import LogicUnity.CrossRepo.OmegaMultipleSuccessorPolynomialCarry

/-! The next lower omega-tail under any polynomial behind a
protected finite successor of a finite multiple of the omega exponent. -/
namespace LogicUnity.CrossRepo

open Ordinal Order OriginalProblems.Patterns Proofs.Dec8 Proofs.N61
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA6
open LogicUnity.Lanes.OpusA4
open scoped Ordinal Classical

private abbrev O := Ordinal.{0}
variable {R : Rows}

theorem multipleSuccessor_poly_finite_tail (hR : presents (·≤1) true R)
    {k j N : ℕ} (kp : 2≤k) (jp : 0<j) (p : OmegaPolynomial N) (pp : p.floor≠0) {f : O→O}
    (hf : EpsilonBase f) (feps : ∀ i, (ω : O)^f i=f i)
    (base : ∀ {a : O}, (ω : O)^a=a → p.floor<a →
      (R 1 a (multipleSuccessorPower a k j+p.eval a) ↔ a∈Set.range f))
    {a : O} (ea : (ω : O)^a=a) (ca : p.floor<a) (d : ℕ) :
    R 1 a (multipleSuccessorPower a k j+p.eval a+nestedPower a d) ↔ Sd d f a=a := by
  let C := PowerContext.hole d
  have E (x : O) : C.multipleSuccessorPolyTop p k j x=multipleSuccessorPower x k j+p.eval x := by
    simp [C,PowerContext.multipleSuccessorPolyTop,PowerContext.prefix]
  have eps (v i : O) : (ω : O)^(veblenWith f (0+v) i)=veblenWith f (0+v) i := by
    rw [zero_add]
    obtain rfl|vp := eq_zero_or_pos v
    · rw [veblenWith_zero]; exact feps i
    · have H := veblenWith_veblenWith_of_lt hf.normal vp i
      rw [veblenWith_zero] at H
      exact hf.epsilon _ H
  have H := C.multipleSuccessorPolyCarry hR p kp jp pp d hf
    (Or.inl (show (0:O)=0 from rfl)) eps
    (fun {x} ex cx=>by
      rw [E,veblenWith_zero]
      exact base ex ((le_max_left _ _).trans_lt cx))
    ea (by simpa [C,PowerContext.floor] using ca)
  simpa only [E] using H

theorem original_multipleSuccessor_poly_tail (hR : presents (·≤1) true R)
    {k j N : ℕ} (kp : 2≤k) (jp : 0<j) (p : OmegaPolynomial N) {f : O→O}
    (hf : EpsilonBase f) (feps : ∀ i, (ω : O)^f i=f i)
    (base : ∀ {a : O}, (ω : O)^a=a → p.floor<a →
      (R 1 a (multipleSuccessorPower a k j+p.eval a) ↔ a∈Set.range f))
    {a : O} (ea : (ω : O)^a=a) (ca : p.floor<a) :
    R 1 a (multipleSuccessorPower a k j+p.eval a+a^ω) ↔ a∈Set.range (omegaCarryRange f) := by
  by_cases pz : p.floor=0
  · have eq (x : O) : p.eval x=0 := p.eval_eq_zero_of_floor x pz
    have H := original_multiple_successor_plus_omega_tail hR (k:=k) (j:=j) kp jp hf feps
      (fun {x} ex=>by
        have cx : p.floor<x := pz.symm ▸ epsilon_pos ex
        simpa only [eq,add_zero] using base ex cx) ea
    simpa only [eq,add_zero] using H
  · have lo : a≤multipleSuccessorPower a k j+p.eval a :=
      (epsilon_lt_multipleSuccessorPower ea (by omega : 0<k) j).le.trans le_self_add
    exact (higher_omega_tail_boundary_from_finite hR ea lo
      (multipleSuccessor_poly_finite_tail hR kp jp p pz hf feps base ea ca)).trans (omegaCarryRange_iff hf a).symm

end LogicUnity.CrossRepo

#print axioms LogicUnity.CrossRepo.original_multipleSuccessor_poly_tail
