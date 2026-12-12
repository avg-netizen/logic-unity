import LogicUnity.CrossRepo.OmegaPolynomialTail

/-! A finite descending coefficient word with a movable lowest
exponent. Appending a coefficient lowers the floor index by one
without changing any earlier band. -/
namespace LogicUnity.CrossRepo.UpperBand

open Ordinal Order OriginalProblems.Patterns

private abbrev O := Ordinal.{0}

noncomputable def zeros : (j : ℕ) → OmegaPolynomial j
  | 0=>.empty
  | j+1=>.cons 0 (zeros j)

noncomputable def polynomial (j : ℕ) : (cs : List O) → OmegaPolynomial (j+cs.length)
  | []=>zeros j
  | c::cs=>.cons c (polynomial j cs)

noncomputable def eval (j : ℕ) (cs : List O) (a : O) : O := (polynomial j cs).eval a

noncomputable def floor : List O → O
  | []=>0
  | c::cs=>max c (floor cs)

private theorem zeros_floor (j : ℕ) : (zeros j).floor=0 := by
  induction j with
  | zero => rfl
  | succ j ih => simp only [zeros,OmegaPolynomial.floor,ih,max_self]

theorem polynomial_floor (j : ℕ) (cs : List O) : (polynomial j cs).floor=floor cs := by
  induction cs with
  | nil => exact zeros_floor j
  | cons c cs ih => simp only [polynomial,OmegaPolynomial.floor,ih,floor]

@[simp] theorem eval_nil (j : ℕ) (a : O) : eval j [] a=0 :=
  (zeros j).eval_eq_zero_of_floor a (zeros_floor j)

theorem eval_cons (j : ℕ) (c : O) (cs : List O) (a : O) :
    eval j (c::cs) a=higherOmegaPower a (j+cs.length)*c+eval j cs a := rfl

theorem eval_snoc (j : ℕ) (cs : List O) (c a : O) :
    eval j (cs++[c]) a=eval (j+1) cs a+higherOmegaPower a j*c := by
  induction cs with
  | nil => simp [eval_cons]
  | cons v cs ih =>
    rw [List.cons_append,eval_cons,eval_cons,ih,List.length_append,List.length_singleton,
      show j+(cs.length+1)=j+1+cs.length by omega,add_assoc]
    exact (add_assoc _ _ _).symm

theorem floor_snoc (cs : List O) (c : O) : floor (cs++[c])=max (floor cs) c := by
  induction cs with
  | nil => simp [floor]
  | cons v cs ih => rw [List.cons_append,floor,ih,floor,max_assoc]

theorem source_le_eval {j : ℕ} {a b : O} (ea : (ω : O)^a=a) (bp : 0<b) (cs : List O) :
    a≤eval j (b::cs) a := by
  rw [eval_cons]
  have L : higherOmegaPower a (j+cs.length)≤higherOmegaPower a (j+cs.length)*b := by
    simpa only [mul_one] using mul_le_mul_right (Order.one_le_iff_pos.mpr bp) _
  exact (epsilon_lt_higherOmegaPower ea _).le.trans (L.trans le_self_add)

end LogicUnity.CrossRepo.UpperBand
