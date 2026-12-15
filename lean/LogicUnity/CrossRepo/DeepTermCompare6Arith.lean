import LogicUnity.CrossRepo.TransfiniteVeblenCodeBridge

/-! # Cantor addition on the transfinite Veblen codes

The comparator past S needs `x + ω^y` on the codes of A-R1024. This is the Cantor addition
of `FiniteArityVeblenArith` ported to `TransfiniteVeblenCode.Code` (same constructors; atoms
are epsilon numbers, `eps_atom`): `plus`, with `plus_spec` (normal form and value), and the
constant `one`. -/
namespace LogicUnity.CrossRepo.TransfiniteVeblenCode

open Ordinal Order Proofs.Dec8 LogicUnity.CrossRepo.TransfiniteVeblenCodeSem
open scoped Ordinal

def Code.head : Code → Code
  | .zero => .zero
  | .atom l x => .atom l x
  | .node e _ _ => e

def Code.coeff : Code → ℕ
  | .zero => 1
  | .atom .. => 1
  | .node _ n _ => n

def Code.tail : Code → Code
  | .zero => .zero
  | .atom .. => .zero
  | .node _ _ r => r

def Code.weight : Code → ℕ
  | .zero => 0
  | .atom .. => 1
  | .node e _ r => e.weight + r.weight + 1

theorem tail_weight_lt {t : Code} (ne : t ≠ .zero) : t.tail.weight < t.weight := by
  cases t <;> simp_all [Code.tail, Code.weight]

structure View (t : Code) : Prop where
  head_ok : t.head.Good
  tail_ok : t.tail.Good
  coeff_pos : 0 < t.coeff
  tail_lt : eval t.tail < ω ^ eval t.head
  shape : eval t = ω ^ eval t.head * t.coeff + eval t.tail

theorem view {t : Code} (ok : t.Good) (ne : t ≠ .zero) : View t := by
  cases t with
  | zero => exact (ne rfl).elim
  | atom l x =>
    refine ⟨ok, good_zero, Nat.one_pos, ?_, ?_⟩
    · rw [Code.tail, eval_zero]; exact opow_pos _ omega0_pos
    · simp only [Code.head, Code.coeff, Code.tail, eval_zero, Nat.cast_one, mul_one, add_zero]
      exact (eps_atom (pre_of_good ok)).symm
  | node e n r =>
    obtain ⟨ge, gr, n0, lo, -⟩ := good_node.1 ok
    exact ⟨ge, gr, n0, lo, eval_node e n r⟩

theorem View.pow_le {t : Code} (v : View t) : ω ^ eval t.head ≤ eval t :=
  v.shape ▸ omega_term_ge_head _ v.coeff_pos _

theorem View.lt_pow {t : Code} (v : View t) {e : O} (h : eval t.head < e) : eval t < ω ^ e := by
  rw [v.shape]
  exact (omega_term_lt_next_head _ _ v.tail_lt).trans_le
    ((Ordinal.isNormal_opow one_lt_omega0).monotone (Order.succ_le_of_lt h))

def makeNode (e : Code) (n : ℕ) (r : Code) : Code :=
  if e.isAtom && decide (n = 1 ∧ r = .zero) then e else .node e n r

theorem makeNode_spec {e r : Code} {n : ℕ} (he : e.Good) (hr : r.Good) (n0 : 0 < n)
    (bound : eval r < ω ^ eval e) :
    (makeNode e n r).Good ∧ eval (makeNode e n r) = ω ^ eval e * n + eval r := by
  unfold makeNode
  split
  next yes =>
    simp only [Bool.and_eq_true, isAtom_iff, decide_eq_true_eq] at yes
    obtain ⟨ae, rfl, rfl⟩ := yes
    cases e with
    | atom l x =>
      refine ⟨he, ?_⟩
      rw [eval_zero, Nat.cast_one, mul_one, add_zero]
      exact (eps_atom (pre_of_good he)).symm
    | _ => exact False.elim ae
  next no =>
    refine ⟨good_node.2 ⟨he, hr, n0, bound, fun yes => no ?_⟩, eval_node e n r⟩
    simp only [Bool.and_eq_true, isAtom_iff, decide_eq_true_eq]
    exact yes

/-- Cantor addition. -/
def plus (x y : Code) : Code :=
  if _ : x = .zero then y else
    if y = .zero then x else if less x.head y.head then y else
      if x.head = y.head then makeNode y.head (x.coeff + y.coeff) y.tail
      else makeNode x.head x.coeff (plus x.tail y)
termination_by x.weight
decreasing_by exact tail_weight_lt (by assumption)

theorem plus_spec (x y : Code) (hx : x.Good) (hy : y.Good) :
    (plus x y).Good ∧ eval (plus x y) = eval x + eval y := by
  rw [plus]
  split
  next x0 =>
    subst x
    exact ⟨hy, by rw [eval_zero, zero_add]⟩
  next x0 =>
    split
    next y0 =>
      subst y
      exact ⟨hx, by rw [eval_zero, add_zero]⟩
    next y0 =>
      have X := view hx x0
      have Y := view hy y0
      split
      next lt =>
        have so := X.lt_pow ((less_spec X.head_ok Y.head_ok).1 lt)
        exact ⟨hy, ((isPrincipal_add_omega0_opow _ : IsPrincipal (· + ·) _).add_eq_right_of_le
          so Y.pow_le).symm⟩
      next no =>
        split
        next same =>
          have r := makeNode_spec (n := x.coeff + y.coeff) Y.head_ok Y.tail_ok
            (by have := X.coeff_pos; omega) Y.tail_lt
          refine ⟨r.1, ?_⟩
          have h : eval x.head = eval y.head := congrArg eval same
          have absorb : eval x.tail + eval y = eval y :=
            (isPrincipal_add_omega0_opow _ : IsPrincipal (· + ·) _).add_eq_right_of_le
              (h ▸ X.tail_lt) Y.pow_le
          rw [r.2, X.shape, add_assoc, absorb, Y.shape, h, ← add_assoc, Nat.cast_add, mul_add]
        next ne =>
          have yx : eval y.head < eval x.head := by
            by_contra! notLt
            rcases notLt.eq_or_lt with e | lt
            · exact ne ((eq_spec X.head_ok Y.head_ok).1 e)
            · exact no ((less_spec X.head_ok Y.head_ok).2 lt)
          have small := Y.lt_pow yx
          obtain ⟨vr, er⟩ := plus_spec x.tail y X.tail_ok hy
          have below : eval (plus x.tail y) < ω ^ eval x.head := by
            rw [er]
            exact (isPrincipal_add_omega0_opow _ : IsPrincipal (· + ·) _) X.tail_lt small
          obtain ⟨v, e⟩ := makeNode_spec X.head_ok vr X.coeff_pos below
          refine ⟨v, ?_⟩
          rw [e, er, X.shape, add_assoc]
termination_by x.weight
decreasing_by exact tail_weight_lt (by assumption)

/-- The code of `1`. -/
def one : Code := .node .zero 1 .zero

theorem one_spec : one.Good ∧ eval one = 1 := by
  refine ⟨good_node.2 ⟨good_zero, good_zero, Nat.one_pos, ?_, by simp [Code.IsAtom]⟩, ?_⟩
  · rw [eval_zero]; exact opow_pos _ omega0_pos
  · simp [one, eval_node, eval_zero]

theorem one_ne_zero' : one ≠ .zero := by simp [one]

end LogicUnity.CrossRepo.TransfiniteVeblenCode

#print axioms LogicUnity.CrossRepo.TransfiniteVeblenCode.plus_spec
