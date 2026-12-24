import LogicUnity.CrossRepo.RoadWeakBaseOmega

/-!
# WEAK BASE: `Sig0` is the class of the bounded formulas with parameters

A small syntax with parameters from the model inside the formulas, written as a test of the definitions in `RoadWeakBaseModel` (second reader, `audit-models`).

* **`sig0_iff`**: a relation is in `Sig0` iff it is defined by a bounded formula with parameters. `ind_formula`, `comp_formula`: induction and comprehension for formulas.
* **`rca_of_formulas`**: the eight basic axioms and the two schemes for formulas give `RCA0`.

The syntax without parameters, with set quantifiers and sentences, is in `RoadWeakBaseSynDef`.
-/

namespace LogicUnity.CrossRepo.WeakBase.Par
open LogicUnity.CrossRepo.WeakBase
universe u
variable (𝔐 : Model.{u})

/-- Numerical terms: variables, 0, 1, parameters, sums, products. -/
inductive Tm (n : ℕ) : Type u
  | var (i : Fin n) | zero | one | par (a : 𝔐.N) | add (s t : Tm n) | mul (s t : Tm n)

/-- Formulas: atoms, connectives, bounded and unbounded number quantifiers. The new variable is number 0; a bound is a term without it. -/
inductive Fo : ℕ → Type u
  | eq {n} (s t : Tm 𝔐 n) : Fo n
  | lt {n} (s t : Tm 𝔐 n) : Fo n
  | mem {n} (t : Tm 𝔐 n) (X : 𝔐.sets) : Fo n
  | not {n} (p : Fo n) : Fo n
  | and {n} (p q : Fo n) : Fo n
  | or {n} (p q : Fo n) : Fo n
  | imp {n} (p q : Fo n) : Fo n
  | balll {n} (t : Tm 𝔐 n) (p : Fo (n+1)) : Fo n
  | bexl {n} (t : Tm 𝔐 n) (p : Fo (n+1)) : Fo n
  | ball {n} (t : Tm 𝔐 n) (p : Fo (n+1)) : Fo n
  | bex {n} (t : Tm 𝔐 n) (p : Fo (n+1)) : Fo n

variable {𝔐}
def Tm.ev {n : ℕ} (v : Fin n → 𝔐.N) : Tm 𝔐 n → 𝔐.N
  | .var i => v i | .zero => 0 | .one => 1 | .par a => a | .add s t => s.ev v + t.ev v | .mul s t => s.ev v * t.ev v

/-- Truth. `balll`, `bexl` are the quantifiers with ≤, written with <. -/
def Fo.tr : {n : ℕ} → Fo 𝔐 n → (Fin n → 𝔐.N) → Prop
  | _, .eq s t, v => s.ev v = t.ev v
  | _, .lt s t, v => s.ev v < t.ev v
  | _, .mem t X, v => t.ev v ∈ X.1
  | _, .not p, v => ¬ p.tr v
  | _, .and p q, v => p.tr v ∧ q.tr v
  | _, .or p q, v => p.tr v ∨ q.tr v
  | _, .imp p q, v => p.tr v → q.tr v
  | _, .balll t p, v => ∀ x, (x < t.ev v ∨ x = t.ev v) → p.tr (Fin.cons x v)
  | _, .bexl t p, v => ∃ x, (x < t.ev v ∨ x = t.ev v) ∧ p.tr (Fin.cons x v)
  | _, .ball t p, v => ∀ x, x < t.ev v → p.tr (Fin.cons x v)
  | _, .bex t p, v => ∃ x, x < t.ev v ∧ p.tr (Fin.cons x v)

theorem ev_fn {n : ℕ} (t : Tm 𝔐 n) : TermFn 𝔐 fun v => t.ev v := by
  induction t with
  | var i => exact .var i
  | zero => exact .const 0
  | one => exact .const 1
  | par a => exact .const a
  | add _ _ a b => exact .add a b
  | mul _ _ a b => exact .mul a b

theorem fn_ev {n : ℕ} {f : (Fin n → 𝔐.N) → 𝔐.N} (h : TermFn 𝔐 f) : ∃ t : Tm 𝔐 n, (fun v => t.ev v) = f := by
  induction h with
  | var i => exact ⟨.var i, rfl⟩
  | const a => exact ⟨.par a, rfl⟩
  | add _ _ a b => obtain ⟨s, rfl⟩ := a; obtain ⟨t, rfl⟩ := b; exact ⟨.add s t, rfl⟩
  | mul _ _ a b => obtain ⟨s, rfl⟩ := a; obtain ⟨t, rfl⟩ := b; exact ⟨.mul s t, rfl⟩

/-- Not too narrow: each bounded formula gives a relation in `Sig0`. For the bound ≤ the axiom on < and + 1 is used. -/
theorem tr_sig [RCA0 𝔐] {n : ℕ} (p : Fo 𝔐 n) : Sig0 𝔐 p.tr := by
  induction p with
  | eq s t => exact .eq (ev_fn s) (ev_fn t)
  | lt s t => exact .lt (ev_fn s) (ev_fn t)
  | mem t X => exact .mem X.2 (ev_fn t)
  | not _ a => exact .not a
  | and _ _ a b => exact .and a b
  | or _ _ a b => exact .or a b
  | imp _ _ a b => exact .imp a b
  | balll t _ a => exact (Sig0.ball ((ev_fn t).add (.const 1)) a).of_iff fun v => forall_congr' fun x => imp_congr_left (RCA0.lt_succ _ _).symm
  | bexl t _ a =>
    refine (Sig0.ball ((ev_fn t).add (.const 1)) a.not).not.of_iff fun v => ?_
    refine Iff.trans (exists_congr fun x => and_congr_left' (RCA0.lt_succ _ _).symm) ?_
    push Not; rfl
  | ball t _ a => exact .ball (ev_fn t) a
  | bex t _ a =>
    refine (Sig0.ball (ev_fn t) a.not).not.of_iff fun v => ?_
    push Not; rfl

/-- Not too wide: each relation in `Sig0` is given by a bounded formula. -/
theorem sig_tr {n : ℕ} {P : (Fin n → 𝔐.N) → Prop} (h : Sig0 𝔐 P) : ∃ p : Fo 𝔐 n, p.tr = P := by
  induction h with
  | eq a b => obtain ⟨s, rfl⟩ := fn_ev a; obtain ⟨t, rfl⟩ := fn_ev b; exact ⟨.eq s t, rfl⟩
  | lt a b => obtain ⟨s, rfl⟩ := fn_ev a; obtain ⟨t, rfl⟩ := fn_ev b; exact ⟨.lt s t, rfl⟩
  | mem X a => obtain ⟨t, rfl⟩ := fn_ev a; exact ⟨.mem t ⟨_, X⟩, rfl⟩
  | not _ a => obtain ⟨p, rfl⟩ := a; exact ⟨.not p, rfl⟩
  | and _ _ a b => obtain ⟨p, rfl⟩ := a; obtain ⟨q, rfl⟩ := b; exact ⟨.and p q, rfl⟩
  | ball a _ b => obtain ⟨t, rfl⟩ := fn_ev a; obtain ⟨p, rfl⟩ := b; exact ⟨.ball t p, rfl⟩

theorem sig0_iff [RCA0 𝔐] {n : ℕ} (P : (Fin n → 𝔐.N) → Prop) : Sig0 𝔐 P ↔ ∃ p : Fo 𝔐 n, p.tr = P := ⟨sig_tr, fun ⟨p, e⟩ => e ▸ tr_sig p⟩

/-- The truth of ∃ x θ and ∀ x θ at one free variable. -/
def S1 (p : Fo 𝔐 2) (a : 𝔐.N) : Prop := ∃ x, p.tr (Fin.cons x fun _ => a)
def P1 (p : Fo 𝔐 2) (a : 𝔐.N) : Prop := ∀ x, p.tr (Fin.cons x fun _ => a)

theorem one_var (v : Fin 1 → 𝔐.N) : v = fun _ => v 0 := funext fun i => by rw [Subsingleton.elim i 0]

/-- Induction and comprehension in the form of Simpson: for formulas. -/
theorem ind_formula [RCA0 𝔐] (p : Fo 𝔐 2) : S1 p 0 → (∀ a, S1 p a → S1 p (a + 1)) → ∀ a, S1 p a :=
  RCA0.induction (S1 p) ⟨_, tr_sig p, fun v => by rw [one_var v]; rfl⟩
theorem comp_formula [RCA0 𝔐] (p q : Fo 𝔐 2) (h : ∀ a, S1 p a ↔ P1 q a) : ∃ X ∈ 𝔐.sets, ∀ a, a ∈ X ↔ S1 p a :=
  ⟨_, RCA0.comprehension (S1 p) ⟨_, tr_sig p, fun v => by rw [one_var v]; rfl⟩ ⟨_, tr_sig q, fun v => by rw [one_var v]; exact h _⟩, fun _ => Iff.rfl⟩

/-- **The class `RCA0` asks for nothing more**: the basic axioms and the two schemes for formulas give it. -/
theorem rca_of_formulas (b1 : ∀ x : 𝔐.N, x + 1 ≠ 0) (b2 : ∀ x y : 𝔐.N, x + 1 = y + 1 → x = y) (b3 : ∀ x : 𝔐.N, x + 0 = x) (b4 : ∀ x y : 𝔐.N, x + (y + 1) = (x + y) + 1)
    (b5 : ∀ x : 𝔐.N, x * 0 = 0) (b6 : ∀ x y : 𝔐.N, x * (y + 1) = x * y + x) (b7 : ∀ x : 𝔐.N, ¬ x < 0) (b8 : ∀ x y : 𝔐.N, x < y + 1 ↔ x < y ∨ x = y)
    (i : ∀ p : Fo 𝔐 2, S1 p 0 → (∀ a, S1 p a → S1 p (a + 1)) → ∀ a, S1 p a)
    (c : ∀ p q : Fo 𝔐 2, (∀ a, S1 p a ↔ P1 q a) → ∃ X ∈ 𝔐.sets, ∀ a, a ∈ X ↔ S1 p a) : RCA0 𝔐 := by
  refine ⟨b1, b2, b3, b4, b5, b6, b7, b8, fun P h => ?_, fun P h k => ?_⟩
  · obtain ⟨_, s, e⟩ := h; obtain ⟨p, rfl⟩ := sig_tr s
    obtain rfl : P = S1 p := funext fun a => propext (e fun _ => a)
    exact i p
  · obtain ⟨_, s, e⟩ := h; obtain ⟨p, rfl⟩ := sig_tr s
    obtain ⟨_, s', e'⟩ := k; obtain ⟨q, rfl⟩ := sig_tr s'
    obtain rfl : P = S1 p := funext fun a => propext (e fun _ => a)
    obtain ⟨X, hX, h⟩ := c p q fun a => e' fun _ => a
    exact (Set.ext h : X = {x | S1 p x}) ▸ hX

#print axioms sig0_iff
#print axioms rca_of_formulas
end LogicUnity.CrossRepo.WeakBase.Par
