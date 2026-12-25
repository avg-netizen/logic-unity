import LogicUnity.CrossRepo.RoadWeakBaseExprCodStd
import LogicUnity.CrossRepo.RoadWeakBaseTapStdParse
import LogicUnity.CrossRepo.PointerCoverTypeExact

/-!
# WEAK BASE: the order type of the expressions

E is any order of expressions that satisfies the clauses `IsOrd`; `Nx` is the type of the expressions u with `Ok 0 u`, all sums sorted. Different u, v in `Nx` can have E u v = .eq (≡), so the type is that of the quotient by ≡.
* **`code`**: the canonical code (`QiCode`) of an expression. `code_lt`: E u v = .lt iff the code of u is before that of v; `code_eq`: E u v = .eq iff the codes are equal; `code_sur`: each canonical code is the code of an expression.
* `eqv h`: ≡ on `Nx`, an equivalence. `ltQ h`: the order of the classes. **`iso h`**: the classes with this order are isomorphic to the canonical codes with theirs; so `ltQ h` is a well-order (`wo_ltQ`).
* **`expr_type`**: its order type is the least ξ with φ(1,0,0,ξ) = ξ, as in `qi_type`. **`expr_rank`**: the same without classes: a map r to the ordinals below ξ, onto, with E u v = .lt iff r u < r v and E u v = .eq iff r u = r v.
-/

namespace LogicUnity.CrossRepo.WeakBase.Std
open LogicUnity.CrossRepo.WeakBase LogicUnity.CrossRepo.PointerCover.Stack LogicUnity.CrossRepo.PointerCover.Stack.Mixed.Normal RCA0

set_option autoImplicit false

/-- The expressions u with `Ok 0 u`. -/
abbrev Nx := {u : Expr // Ok 0 u}

theorem hp0 (u : Nx) : HP (0 : standard.N) (ce u.1) := (hp_ce u.1 0).mpr u.2
/-- Each expression has a canonical code: print the source with this value. -/
theorem code_ex' (u : Nx) : ∃ U : QiCode, ct U.val = prt (rea 0 (ce u.1)) :=
  cod_std.mp (Urd.cod_print ((Urd.leg_rea_real _ _).1 (hp0 u)))
/-- **The canonical code of an expression.** -/
noncomputable def code (u : Nx) : QiCode := (code_ex' u).choose
theorem ct_code (u : Nx) : ct (code u).val = prt (rea 0 (ce u.1)) := (code_ex' u).choose_spec

section
variable {E : Expr → Expr → Ordering} {C : Cnf → Cnf → Ordering} (h : IsOrd E C)
include h
theorem ord_ce (u v : Expr) : E u v = cE (ce u) (ce v) := by rw [(ord_unique h cmp_ord).1, cE_std]
theorem ord_swap (u v : Expr) : E u v = (E v u).swap := by rw [ord_ce h, ord_ce h, cE_swap]
/-- **The code keeps and reflects the order.** -/
theorem code_lt (u v : Nx) : E u.1 v.1 = .lt ↔ before (code u) (code v) := by
  have a := hp0 u
  have b := hp0 v
  rw [← clt_std, ct_code, ct_code, Urd.cLt_print ((Urd.leg_rea_real _ _).1 a) ((Urd.leg_rea_real _ _).1 b), sLt, rea_eq a, rea_eq b, ord_ce h]
/-- **≡ is equality of the codes.** -/
theorem code_eq (u v : Nx) : E u.1 v.1 = .eq ↔ code u = code v := by
  constructor
  · intro e
    rcases trichotomous_of before (code u) (code v) with l | l | l
    · rw [← code_lt h, e] at l; cases l
    · exact l
    · rw [← code_lt h, ord_swap h, e] at l; cases l
  · intro e
    have a : E u.1 v.1 ≠ .lt := fun l => by have := (code_lt h u v).mp l; rw [e] at this; exact irrefl_of before _ this
    have b : E v.1 u.1 ≠ .lt := fun l => by have := (code_lt h v u).mp l; rw [e] at this; exact irrefl_of before _ this
    rw [ord_swap h] at b
    revert a b; cases E u.1 v.1 <;> simp
end
/-- **Each canonical code is the code of an expression.** -/
theorem code_sur : Function.Surjective code := fun A => by
  have c : Cod (ct A.val) := cod_std.mpr ⟨A, rfl⟩
  have l := srcT_leg (ct A.val)
  have p := hp_cp l 0
  obtain ⟨u, hu⟩ := (hp_ex_ce _).1 _ p
  have q : HP 0 (ce u) := by rw [hu]; exact p
  refine ⟨⟨u, (hp_ce u 0).mp q⟩, ?_⟩
  have e : prt (srcT (ct A.val)) = ct A.val := c.2
  have r := (Urd.leg_rea_real _ _).1 q
  have v : cp 0 (rea 0 (ce u)) = cp 0 (srcT (ct A.val)) := (rea_eq q).trans hu
  rcases trichotomous_of before (code ⟨u, (hp_ce u 0).mp q⟩) A with k | k | k
  · rw [← clt_std, ct_code, ← e, Urd.cLt_print r l, sLt, v] at k; exact (cE_irrefl _ k).elim
  · exact k
  · rw [← clt_std, ct_code, ← e, Urd.cLt_print l r, sLt, v] at k; exact (cE_irrefl _ k).elim

/-! ### The classes -/

section
variable {E : Expr → Expr → Ordering} {C : Cnf → Cnf → Ordering} (h : IsOrd E C)
/-- **≡ on the expressions.** -/
def eqv : Setoid Nx where
  r u v := E u.1 v.1 = .eq
  iseqv := ⟨fun u => (code_eq h u u).mpr rfl, fun {u v} a => (code_eq h v u).mpr ((code_eq h u v).mp a).symm, fun {u v w} a b => (code_eq h u w).mpr (((code_eq h u v).mp a).trans ((code_eq h v w).mp b))⟩
/-- **The order of the classes**: that of the expressions in them. -/
def ltQ : Quotient (eqv h) → Quotient (eqv h) → Prop := Quotient.lift₂ (fun u v => E u.1 v.1 = .lt) fun u v u' v' a b =>
  propext (by rw [code_lt h, code_lt h, (code_eq h u u').mp a, (code_eq h v v').mp b])
theorem ltQ_mk (u v : Nx) : ltQ h (Quotient.mk (eqv h) u) (Quotient.mk (eqv h) v) ↔ E u.1 v.1 = .lt := Iff.rfl
/-- **The classes of expressions are isomorphic to the canonical codes.** -/
noncomputable def iso : ltQ h ≃r (before : QiCode → QiCode → Prop) where
  toEquiv := Equiv.ofBijective (Quotient.lift code fun u v a => (code_eq h u v).mp a) ⟨by
    rintro ⟨u⟩ ⟨v⟩ e; exact Quotient.sound (s := eqv h) ((code_eq h u v).mpr e), fun A => by
    obtain ⟨u, e⟩ := code_sur A; exact ⟨Quotient.mk (eqv h) u, e⟩⟩
  map_rel_iff' := by rintro ⟨u⟩ ⟨v⟩; exact (code_lt h u v).symm
instance wo_ltQ : IsWellOrder (Quotient (eqv h)) (ltQ h) := (iso h).toRelEmbedding.isWellOrder

/-- The least ξ with φ(1,0,0,ξ) = ξ, over the base x ↦ ω^x. -/
noncomputable def xi : Ordinal.{0} := Ordinal.deriv (FiniteArityVeblen.V (fun x : Ordinal.{0} => Ordinal.omega0 ^ x) [1, 0, 0]) 0
/-- **The order type of the expressions, with ≡ as equality.** -/
theorem expr_type : Ordinal.type (ltQ h) = xi := (Ordinal.type_eq.mpr ⟨iso h⟩).trans Calibration.qi_type
include h in
/-- **The same without classes.** -/
theorem expr_rank : ∃ r : Nx → Ordinal.{0}, (∀ u v, E u.1 v.1 = .lt ↔ r u < r v) ∧ (∀ u v, E u.1 v.1 = .eq ↔ r u = r v) ∧ ∀ a, a < xi ↔ ∃ u, r u = a := by
  refine ⟨fun u => Ordinal.typein (before : QiCode → QiCode → Prop) (code u), fun u v => (code_lt h u v).trans (Ordinal.typein_lt_typein _).symm, fun u v => (code_eq h u v).trans (Ordinal.typein_injective _).eq_iff.symm, fun a => ?_⟩
  rw [xi, ← Calibration.qi_type]
  constructor
  · intro l
    obtain ⟨A, e⟩ := Ordinal.typein_surj (before : QiCode → QiCode → Prop) l
    obtain ⟨u, rfl⟩ := code_sur A
    exact ⟨u, e⟩
  · rintro ⟨u, rfl⟩; exact Ordinal.typein_lt_type _ _
end
end LogicUnity.CrossRepo.WeakBase.Std
#print axioms LogicUnity.CrossRepo.WeakBase.Std.expr_type
#print axioms LogicUnity.CrossRepo.WeakBase.Std.expr_rank
