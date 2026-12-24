import LogicUnity.CrossRepo.RoadCrossRootMainPlainMeas

/-!
# One measure: iterated ultrapowers along every linear order, from plain definitions

Definitions and statements only; they are proved in `RoadCrossRootMainPlainIterUnique` and
`RoadCrossRootMainPlainIterProof`. The notions `Str`, `IsIso`, `lev`, `NormalFor`, `System`, `IsIteration`, `IsIterate` are those of
`RoadCrossRootMainPlainMeas`.

`IsIteration` speaks about the least element, successors and limits. This determines the structures along a well-order. Along the rationals it does not: there the constant system
satisfies all clauses (`ConstantOld`). The definition here is by the elements and is meant for all linear orders W:

* there is a point κ_a in N for each a ∈ W;
* each element of N is j(f)(κ_b₁, …, κ_bₙ) for a function f of n variables on K in S₀;
* =, ∈ and the predicate hold for two such elements iff they hold in S₀ for almost all x₁ < … < xₙ: for almost all x₁, for almost all x₂, and so on.

The statements `IteratesExistAll` and `IteratesUniqueAll` replace `IteratesExist` of `RoadCrossRootMainPlainMeas` and `LevelIteratesExist` of `RoadCrossRootMainPlainMore` for orders that
are not well-orders. For well-orders the two definitions are equivalent, and the new one implies the old one
for all linear orders (`IterationsAgree`, `IteratesAgree`).
-/

namespace LogicUnity.CrossRepo.PlainMeas
open Cardinal Ordinal

set_option autoImplicit false

universe u v w

/-! ## Functions of n variables -/

namespace Str
variable (S : Str.{v})

/-- f(x₁)(x₂)…(xₙ) = y, in S. A function of n variables is a function whose values are functions, and so on. For n = 0 this is f = y. -/
def ValN : ∀ {n : ℕ}, S.M → (Fin n → S.M) → S.M → Prop
  | 0, f, _, y => f = y
  | n+1, f, x, y => ∃ g, ValN f (fun i : Fin n => x i.castSucc) g ∧ S.Val g (x (Fin.last n)) y

/-- f is a function of n variables on K, in S. For n = 0 it is any element. -/
def FunN : ℕ → S.M → S.M → Prop
  | 0, _, _ => True
  | n+1, f, K => FunN n f K ∧ ∀ x : Fin n → S.M, (∀ i, S.E (x i) K) → ∀ g, S.ValN f x g → S.Fun g K

/-- R(x₁, …, xₙ) for almost all x₁, for almost all x₂, …, for almost all xₙ in K. -/
def LargeN (K : S.M) : (n : ℕ) → ((Fin n → S.M) → Prop) → Prop
  | 0, R => R Fin.elim0
  | n+1, R => LargeN K n fun x => S.Large K fun y => R (Fin.snoc x y)

end Str

/-! ## Iterates -/

/-- **N is the iterated ultrapower of S₀ along W**, with the map j : S₀ → N and the points κ_a = k(a), a ∈ W. The numbers d(i), e(i) say which of the points
κ_a₁, …, κ_aₙ, a₁ < … < aₙ, are put into f and g; repetitions are allowed. -/
structure IsIterateAt {S₀ : Str.{v}} (K₀ : S₀.M) (W : Type w) [LinearOrder W] (N : Str.{v}) (j : S₀.M → N.M) (k : W → N.M) : Prop where
  value : ∀ (n : ℕ) (f : S₀.M) (b : Fin n → W), S₀.FunN n f K₀ → ∃ y, N.ValN (j f) (fun i => k (b i)) y
  onto : ∀ y, ∃ (n : ℕ) (f : S₀.M) (b : Fin n → W), S₀.FunN n f K₀ ∧ N.ValN (j f) (fun i => k (b i)) y
  ident : ∃ f, S₀.Fun f K₀ ∧ (∀ x, S₀.E x K₀ → S₀.Val f x x) ∧ ∀ a, N.Val (j f) (k a) (k a)
  eq : ∀ (n p q : ℕ) (a : Fin n → W) (d : Fin p → Fin n) (e : Fin q → Fin n) (f g : S₀.M) (y z : N.M), StrictMono a → S₀.FunN p f K₀ → S₀.FunN q g K₀ →
    N.ValN (j f) (fun i => k (a (d i))) y → N.ValN (j g) (fun i => k (a (e i))) z →
    (y = z ↔ S₀.LargeN K₀ n fun x => ∃ y z, S₀.ValN f (fun i => x (d i)) y ∧ S₀.ValN g (fun i => x (e i)) z ∧ y = z)
  mem : ∀ (n p q : ℕ) (a : Fin n → W) (d : Fin p → Fin n) (e : Fin q → Fin n) (f g : S₀.M) (y z : N.M), StrictMono a → S₀.FunN p f K₀ → S₀.FunN q g K₀ →
    N.ValN (j f) (fun i => k (a (d i))) y → N.ValN (j g) (fun i => k (a (e i))) z →
    (N.E y z ↔ S₀.LargeN K₀ n fun x => ∃ y z, S₀.ValN f (fun i => x (d i)) y ∧ S₀.ValN g (fun i => x (e i)) z ∧ S₀.E y z)
  pred : ∀ (n p : ℕ) (a : Fin n → W) (d : Fin p → Fin n) (f : S₀.M) (y : N.M), StrictMono a → S₀.FunN p f K₀ → N.ValN (j f) (fun i => k (a (d i))) y →
    (N.P y ↔ S₀.LargeN K₀ n fun x => ∃ y, S₀.ValN f (fun i => x (d i)) y ∧ S₀.P y)

/-- **The iteration along W as a system.** S_b is the iterate along the elements below b, and the map S_a → S_b keeps the values of functions at the points. So it sends the image of
each element of S₀ and each point κ_i, i < a, to the one of the same name. -/
structure IsIterationAt {S₀ : Str.{v}} (K₀ : S₀.M) {W : Type w} [LinearOrder W] (D : System S₀ W) (k : ∀ b, Set.Iio b → (D.S b).M) : Prop where
  at_ : ∀ b, IsIterateAt K₀ (Set.Iio b) (D.S b) (D.start b) (k b)
  maps : ∀ (a b : W) (h : a ≤ b) (n : ℕ) (f : S₀.M) (c : Fin n → Set.Iio a) (y : (D.S a).M), S₀.FunN n f K₀ → (D.S a).ValN (D.start a f) (fun i => k a (c i)) y →
    (D.S b).ValN (D.start b f) (fun i => k b ⟨(c i).1, lt_of_lt_of_le (c i).2 h⟩) (D.map h y)

/-- The constant system: all structures are S₀, and all maps are the identity. -/
def constant (S₀ : Str.{v}) (W : Type w) [LinearOrder W] : System S₀ W := ⟨fun _ => S₀, fun _ x => x, fun _ x => x⟩

/-! ## The statements

δ = ω^(ω^a) for a limit a, κ < δ, and V is a normal measure on κ for L_δ[V]; K is κ as an element of L_δ[V]. Each uncountable cardinal is such a δ. -/

/-- **Iterates exist**, along each linear order. -/
def IteratesExistAll : Prop := ∀ (κ a δ : Ordinal.{u}) (V : Set ZFSet.{u}), Order.IsSuccLimit a → δ = ω ^ (ω ^ a) → κ < δ → NormalFor V κ δ →
  ∃ K : (lev V δ).M, K.1 = κ.toZFSet ∧ ∀ (W : Type u) [LinearOrder W], ∃ N j k, IsIterateAt K W N j k

/-- **Iterates are unique** along each linear order, for every structure S₀: there is exactly one isomorphism that respects the maps and the points. -/
def IteratesUniqueAll : Prop := ∀ (S₀ : Str.{v}) (K₀ : S₀.M) (W : Type w) [LinearOrder W] (N N' : Str.{v}) (j : S₀.M → N.M) (j' : S₀.M → N'.M) (k : W → N.M) (k' : W → N'.M),
  IsIterateAt K₀ W N j k → IsIterateAt K₀ W N' j' k' → ∃! i : N.M → N'.M, IsIso i ∧ (∀ x, i (j x) = j' x) ∧ ∀ a, i (k a) = k' a

/-- **Iterations exist**, as systems, along each linear order; and the system satisfies the clauses of `IsIteration` too. -/
def IterationsExistAll : Prop := ∀ (κ a δ : Ordinal.{u}) (V : Set ZFSet.{u}), Order.IsSuccLimit a → δ = ω ^ (ω ^ a) → κ < δ → NormalFor V κ δ →
  ∃ K : (lev V δ).M, K.1 = κ.toZFSet ∧ ∀ (W : Type u) [LinearOrder W], ∃ (D : System (lev V δ) W) (k : _), IsIterationAt K D k ∧ IsIteration K D

/-- **Iterations are unique**, as systems, for every structure S₀: there is exactly one family of isomorphisms that respects the maps from S₀ and the points. It respects all maps
of the systems. -/
def IterationsUniqueAll : Prop := ∀ (S₀ : Str.{v}) (K₀ : S₀.M) (W : Type w) [LinearOrder W] (D D' : System S₀ W) (k : ∀ b, Set.Iio b → (D.S b).M)
  (k' : ∀ b, Set.Iio b → (D'.S b).M), IsIterationAt K₀ D k → IsIterationAt K₀ D' k' →
  ∃! i : ∀ b, (D.S b).M → (D'.S b).M, ∀ b, IsIso (i b) ∧ (∀ x, i b (D.start b x) = D'.start b x) ∧ (∀ c, i b (k b c) = k' b c) ∧
    ∀ (a : W) (h : a ≤ b) x, i b (D.map h x) = D'.map h (i a x)

/-- **The two definitions of an iterate.** An iterate in the new sense is one in the old sense, along each linear order. Along well-orders the converse holds. -/
def IteratesAgree : Prop := ∀ (κ a δ : Ordinal.{u}) (V : Set ZFSet.{u}), Order.IsSuccLimit a → δ = ω ^ (ω ^ a) → NormalFor V κ δ →
  ∀ K : (lev V δ).M, K.1 = κ.toZFSet → ∀ (W : Type u) [LinearOrder W] (N : Str.{u+1}) (j : (lev V δ).M → N.M),
    (∀ k, IsIterateAt K W N j k → IsIterate K W N j) ∧ (WellFoundedLT W → IsIterate K W N j → ∃ k, IsIterateAt K W N j k)

/-- **The two definitions of an iteration**, in the same way. -/
def IterationsAgree : Prop := ∀ (κ a δ : Ordinal.{u}) (V : Set ZFSet.{u}), Order.IsSuccLimit a → δ = ω ^ (ω ^ a) → NormalFor V κ δ →
  ∀ K : (lev V δ).M, K.1 = κ.toZFSet → ∀ (W : Type u) [LinearOrder W] (D : System (lev V δ) W),
    (∀ k, IsIterationAt K D k → IsIteration K D) ∧ (WellFoundedLT W → IsIteration K D → ∃ k, IsIterationAt K D k)

/-- **The constant system** along a dense order without a least element, for example the rationals, satisfies the clauses of `IsIteration`, for each structure S₀. -/
def ConstantOld : Prop := ∀ (S₀ : Str.{v}) (K₀ : S₀.M) (W : Type w) [LinearOrder W] [DenselyOrdered W] [NoMinOrder W], IsIteration K₀ (constant S₀ W)

/-- **It is not an iteration in the new sense**, for any level with a normal measure, any order with two elements, and any points; and L_δ[V] with the identity is not
an iterate of L_δ[V] along any order with an element. Here δ > κ is any ordinal. -/
def ConstantNew : Prop := ∀ (κ δ : Ordinal.{u}) (V : Set ZFSet.{u}), NormalFor V κ δ → ∀ K : (lev V δ).M, K.1 = κ.toZFSet → ∀ (W : Type w) [LinearOrder W],
  (Nontrivial W → ∀ k, ¬ IsIterationAt K (constant (lev V δ) W) k) ∧ (Nonempty W → ∀ k, ¬ IsIterateAt K W (lev V δ) (fun x => x) k)

end LogicUnity.CrossRepo.PlainMeas
