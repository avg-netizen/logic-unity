import LogicUnity.CrossRepo.ProtectedHigherOmegaTail

/-! Finite polynomials in the powers a^(ω+n) under the original
row-one copy rule. The evaluation and copy bounds are uniform in the
number of protected bands, and zero coefficients are permitted. -/
namespace LogicUnity.CrossRepo

open Ordinal Order OriginalProblems.Patterns Proofs.Dec8 Proofs.N61
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA6
open scoped Ordinal

private abbrev O := Ordinal.{0}
variable {R : Rows}

inductive OmegaPolynomial : ℕ → Type 1
  | empty : OmegaPolynomial 0
  | cons {n : ℕ} (c : O) (tail : OmegaPolynomial n) : OmegaPolynomial (n+1)

namespace OmegaPolynomial

noncomputable def eval : {n : ℕ} → OmegaPolynomial n → O → O
  | _, .empty, _ => 0
  | n+1, .cons c p, a => higherOmegaPower a n*c+p.eval a

noncomputable def floor : {n : ℕ} → OmegaPolynomial n → O
  | _, .empty => 0
  | _, .cons c p => max c p.floor

theorem eval_eq_zero_of_floor {n : ℕ} (p : OmegaPolynomial n) (a : O) (h : p.floor=0) :
    p.eval a=0 := by
  induction p with
  | empty => rfl
  | cons c p ih =>
    have M : max c p.floor=0 := h
    have cz : c=0 := le_antisymm ((le_max_left _ _).trans_eq M) zero_le
    have pz : p.floor=0 := le_antisymm ((le_max_right _ _).trans_eq M) zero_le
    simp only [eval,cz,ih pz,mul_zero,zero_add]

theorem source_lt_eval_of_floor {n : ℕ} (p : OmegaPolynomial n) {a : O} (ea : (ω : O)^a=a)
    (h : p.floor≠0) : a<p.eval a := by
  induction p with
  | empty => exact (h rfl).elim
  | @cons n c p ih =>
    by_cases cz : c=0
    · subst c
      have pp : p.floor≠0 := by simpa only [floor,max_eq_right zero_le] using h
      simpa only [eval,mul_zero,zero_add] using ih pp
    · have b : higherOmegaPower a n≤higherOmegaPower a n*c := by
        simpa only [mul_one] using mul_le_mul_right (Order.one_le_iff_pos.mpr (pos_of_ne_zero cz)) _
      exact (epsilon_lt_higherOmegaPower ea n).trans_le (b.trans le_self_add)

theorem protect (hR : presents (·≤1) true R)
    {n D : ℕ} (p : OmegaPolynomial n) {u : O} {V : O→O}
    (B : ProtectedPowerTail R D u V) :
    ProtectedHigherOmegaTail R n D (max p.floor u) (fun a=>p.eval a+V a) := by
  induction p with
  | empty => simpa only [floor,eval,max_eq_right zero_le,zero_add] using B.toHigherOmegaTail 0
  | @cons n c p ih =>
    have G := ih.grow hR c
    simpa only [floor,eval,max_assoc,add_assoc] using G

end OmegaPolynomial
end LogicUnity.CrossRepo

#print axioms LogicUnity.CrossRepo.OmegaPolynomial.protect
