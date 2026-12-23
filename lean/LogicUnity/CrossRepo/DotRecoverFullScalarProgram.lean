import LogicUnity.CrossRepo.DotRecoverFullConstraintElimination
namespace LogicUnity.CrossRepo.DotRecoverFullScalarProgram
open Function DotRecoverFullUnaryClosure DotRecoverFullConstraintElimination
variable {K : Type*}

/-- Only these scalar operations are required to eliminate a
finite graph/order constraint network. Closure means least
prefixed point above the input; it may require transfinite
iteration and is not silently replaced by finite iteration. -/
inductive Expr (K : Type*) where
  | bot
  | id
  | prim (k : K)
  | max (a b : Expr K)
  | comp (a b : Expr K)
  | close (a : Expr K)

variable {α : Type*} [CompleteLinearOrder α]

noncomputable def eval (f : K→α→α) : Expr K→α→α
  | .bot => fun _=>⊥
  | .id => id
  | .prim k => f k
  | .max a b => fun x=>max (eval f a x) (eval f b x)
  | .comp a b => eval f a ∘ eval f b
  | .close a => DotRecoverFullUnaryClosure.close (eval f a)

theorem eval_mono (f : K→α→α) (F : ∀ k,Monotone (f k)) (w : Expr K) :
    Monotone (eval f w) := by
  induction w with
  | bot => exact monotone_const
  | id => exact monotone_id
  | prim k => exact F k
  | max a b A B => exact A.sup B
  | comp a b A B => exact A.comp B
  | close a A => exact close_mono A

structure ExprNetwork (K : Type*) (ι : Type) where
  bound : ι→Expr K
  edge : ι→ι→Expr K

namespace ExprNetwork
variable {ι : Type}
variable (G : ExprNetwork K ι)

noncomputable def realize (f : K→α→α) (F : ∀ k,Monotone (f k)) : Network ι (α:=α) where
  bound i := eval f (G.bound i) ⊥
  edge i j := eval f (G.edge i j)
  mono i j := eval_mono f F _

def eliminate (G : ExprNetwork K (Option ι)) : ExprNetwork K ι where
  bound i := .max (G.bound (some i)) (.comp (G.edge none (some i))
    (.comp (.close (G.edge none none)) (G.bound none)))
  edge i j := .max (G.edge (some i) (some j)) (.comp (G.edge none (some j))
    (.comp (.close (G.edge none none)) (G.edge (some i) none)))

theorem realize_elim (G : ExprNetwork K (Option ι)) (f : K→α→α) (F : ∀ k,Monotone (f k)) :
    (G.eliminate).realize f F=(G.realize f F).eliminate := rfl

/-- A finite syntax expression obtained by exact elimination,
interpretable in any capped ordinal action. -/
def scalar : (n : ℕ)→ExprNetwork K (Vars n)→Expr K
  | 0,G => .comp (.close (G.edge () ())) (G.bound ())
  | n+1,G => scalar n G.eliminate

theorem scalar_correct (f : K→α→α) (F : ∀ k,Monotone (f k)) (n : ℕ)
    (G : ExprNetwork K (Vars n)) :
    eval f (scalar n G) ⊥=rootValue n (G.realize f F) := by
  induction n with
  | zero => rfl
  | succ n IH => rw [scalar,IH,realize_elim,rootValue];rfl

/-- One scalar test decides existence of an admissible tuple
for the entire finite network. A top-valued sink is failure. -/
theorem scalar_test (f : K→α→α) (F : ∀ k,Monotone (f k)) (n : ℕ) (G : ExprNetwork K (Vars n)) :
    eval f (scalar n G) ⊥<⊤ ↔
      ∃ x,(G.realize f F).Solves x ∧ x (sink n)<⊤ := by
  rw [scalar_correct f F]
  exact rootValue_lt n _ _

/-- Transfer of all such existential tests follows from a
single-variable expression comparison criterion. No
multivariable fixed-point operations have to be transported. -/
theorem universal_test {β : Type*} [CompleteLinearOrder β]
    (f : K→α→α) (F : ∀ k,Monotone (f k))
    (g : K→β→β) (H : ∀ k,Monotone (g k))
    (C : ∀ w : Expr K,eval f w ⊥<⊤↔eval g w ⊥<⊤) (n : ℕ) (G : ExprNetwork K (Vars n)) :
    (∃ x,(G.realize f F).Solves x ∧ x (sink n)<⊤) ↔
      (∃ y,(G.realize g H).Solves y ∧ y (sink n)<⊤) :=
  (scalar_test f F n G).symm.trans ((C _).trans (scalar_test g H n G))

#print axioms eval_mono
#print axioms scalar_correct
#print axioms scalar_test
#print axioms universal_test
end ExprNetwork
end LogicUnity.CrossRepo.DotRecoverFullScalarProgram
