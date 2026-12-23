import Mathlib.SetTheory.ZFC.Ordinal
import Mathlib.SetTheory.ZFC.VonNeumann
import Mathlib.SetTheory.Cardinal.Regular

/-!
# One measure: the main theorems as statements, from plain definitions

This file contains definitions and statements only, no proofs. It imports only mathlib, and every notion that is used is defined here. The statements are proved in
`RoadCrossRootMainPlainMeasProof`.

* `Fml`, `Sat`: first-order formulas with ∈, = and one predicate, and their truth in a structure (M, E, P).
* `Def`, `L`: definable subsets, and the levels L_α[V] of the hierarchy that is constructible from V.
* `NormalFor V κ δ`: V is a normal measure on κ for the sets and functions in L_δ[V].
* `IsUltrapower`, `IsIteration`, `IsIterate`: the ultrapower of a structure by its own predicate, and its iterations along a linear order.
* `Same`: the same subsets of κ, the same large sets, the same levels.

All sets are elements of the model `ZFSet` of mathlib; `Ordinal.toZFSet` gives the von Neumann ordinals in it. `Ordinal.{u}` and `ZFSet.{u}` have the same ordinals.
"Level" always means L_δ[V]; in the statements on iterations δ is an uncountable cardinal.
-/

namespace LogicUnity.CrossRepo.PlainMeas
open Cardinal

set_option autoImplicit false

universe u v w

/-! ## Structures and formulas -/

/-- A structure: a set M with a binary relation E, read as membership, and a predicate P. -/
structure Str where
  M : Type v
  E : M → M → Prop
  P : M → Prop

/-- First-order formulas with the free variables 0, …, n-1. In `all φ` the bound variable has the number n. -/
inductive Fml : ℕ → Type
  | false {n : ℕ} : Fml n
  | eq {n : ℕ} (i j : Fin n) : Fml n
  | mem {n : ℕ} (i j : Fin n) : Fml n
  | pred {n : ℕ} (i : Fin n) : Fml n
  | imp {n : ℕ} (φ ψ : Fml n) : Fml n
  | all {n : ℕ} (φ : Fml (n+1)) : Fml n

/-- Truth of a formula in a structure, for the values x of the free variables. -/
def Sat (S : Str.{v}) : ∀ {n : ℕ}, Fml n → (Fin n → S.M) → Prop
  | _, .false, _ => False
  | _, .eq i j, x => x i = x j
  | _, .mem i j, x => S.E (x i) (x j)
  | _, .pred i, x => S.P (x i)
  | _, .imp φ ψ, x => Sat S φ x → Sat S ψ x
  | _, .all φ, x => ∀ y : S.M, Sat S φ (Fin.snoc x y)

/-- j keeps the truth of all formulas, in both directions. -/
def Elementary {S T : Str.{v}} (j : S.M → T.M) : Prop :=
  ∀ (n : ℕ) (φ : Fml n) (x : Fin n → S.M), Sat T φ (fun i => j (x i)) ↔ Sat S φ x

/-- j is an isomorphism of S with a part of T that contains, with each element, all its E-elements. -/
structure Initial {S T : Str.{v}} (j : S.M → T.M) : Prop where
  inj : ∀ x y, j x = j y → x = y
  mem : ∀ x y, S.E x y ↔ T.E (j x) (j y)
  pred : ∀ x, S.P x ↔ T.P (j x)
  closed : ∀ x y, T.E y (j x) → ∃ x', j x' = y

/-- j is an isomorphism. -/
structure IsIso {S T : Str.{v}} (j : S.M → T.M) : Prop where
  bij : Function.Bijective j
  mem : ∀ x y, S.E x y ↔ T.E (j x) (j y)
  pred : ∀ x, S.P x ↔ T.P (j x)

/-! ## The levels L_α[V] -/

/-- The structure (X, ∈, V): the elements of V that are not in X are not seen. -/
def on (X V : Set ZFSet.{u}) : Str.{u+1} := ⟨X, fun x y => x.1 ∈ y.1, fun x => x.1 ∈ V⟩

/-- The sets y of the form {z ∈ X : (X, ∈, V) satisfies φ(p, z)}, with a formula φ and a tuple p of elements of X. -/
def Def (V X : Set ZFSet.{u}) : Set ZFSet.{u} :=
  {y | ∃ (n : ℕ) (φ : Fml (n+1)) (p : Fin n → X), ∀ z, z ∈ y ↔ ∃ h : z ∈ X, Sat (on X V) φ (Fin.snoc p ⟨z, h⟩)}

/-- **L_α[V]** is the union of Def(L_β[V]) over all β < α. -/
def L (V : Set ZFSet.{u}) (α : Ordinal.{u}) : Set ZFSet.{u} := {y | ∃ β : Set.Iio α, y ∈ Def V (L V β.1)}
termination_by α
decreasing_by exact β.2

/-- The structure (L_δ[V], ∈, V). -/
def lev (V : Set ZFSet.{u}) (δ : Ordinal.{u}) : Str.{u+1} := on (L V δ) V

/-! ## Normal measures for a level -/

/-- The set {ξ < κ : R(ξ)}. -/
noncomputable def cut (κ : Ordinal.{u}) (R : Ordinal.{u} → Prop) : ZFSet.{u} := ZFSet.sep (fun x => ∃ ξ, x = ξ.toZFSet ∧ R ξ) κ.toZFSet

/-- F is the set of the pairs (ξ, f(ξ)), ξ < κ. -/
def IsGraph (κ : Ordinal.{u}) (f : Ordinal.{u} → Ordinal.{u}) (F : ZFSet.{u}) : Prop :=
  ∀ z, z ∈ F ↔ ∃ ξ < κ, z = ZFSet.pair ξ.toZFSet (f ξ).toZFSet

/-- **V is a normal measure on κ for the sets and functions in L_δ[V].** V is a class of subsets of κ, without ∅. For the subsets of κ in L_δ[V] it is closed under
intersections, and of each set and its complement one is in V. It contains the final segments of κ. If f : κ → κ is in L_δ[V] and f(ξ) < ξ for all ξ in a set of V,
then f is constant on a set of V. (For δ ≤ κ this says little, because L_δ[V] then has no function on κ.) -/
structure NormalFor (V : Set ZFSet.{u}) (κ δ : Ordinal.{u}) : Prop where
  sub : ∀ x ∈ V, x ⊆ κ.toZFSet
  empty : ∅ ∉ V
  inter : ∀ R T : Ordinal.{u} → Prop, cut κ R ∈ L V δ → cut κ T ∈ L V δ → cut κ R ∈ V → cut κ T ∈ V → cut κ (fun ξ => R ξ ∧ T ξ) ∈ V
  ultra : ∀ R : Ordinal.{u} → Prop, cut κ R ∈ L V δ → cut κ R ∈ V ∨ cut κ (fun ξ => ¬ R ξ) ∈ V
  tail : ∀ α < κ, cut κ (fun ξ => α < ξ) ∈ V
  normal : ∀ f : Ordinal.{u} → Ordinal.{u}, (∀ ξ < κ, f ξ < κ) → (∃ F ∈ L V δ, IsGraph κ f F) → cut κ (fun ξ => f ξ < ξ) ∈ V →
    ∃ α < κ, cut κ (fun ξ => f ξ = α) ∈ V

/-- V is a normal measure on κ for all sets and functions: the same conditions without L_δ[V]. -/
structure NormalAll (V : Set ZFSet.{u}) (κ : Ordinal.{u}) : Prop where
  sub : ∀ x ∈ V, x ⊆ κ.toZFSet
  empty : ∅ ∉ V
  inter : ∀ x ∈ V, ∀ y ∈ V, x ∩ y ∈ V
  ultra : ∀ R : Ordinal.{u} → Prop, cut κ R ∈ V ∨ cut κ (fun ξ => ¬ R ξ) ∈ V
  tail : ∀ α < κ, cut κ (fun ξ => α < ξ) ∈ V
  normal : ∀ f : Ordinal.{u} → Ordinal.{u}, cut κ (fun ξ => f ξ < ξ) ∈ V → ∃ α < κ, cut κ (fun ξ => f ξ = α) ∈ V

/-- The same subsets of κ in L_δ[V] and L_δ'[V'], the same large sets among them, and the same levels up to the smaller one of δ, δ'. -/
def Same (κ : Ordinal.{u}) (V V' : Set ZFSet.{u}) (δ δ' : Ordinal.{u}) : Prop :=
  (∀ y, y ⊆ κ.toZFSet → (y ∈ L V δ ↔ y ∈ L V' δ')) ∧ (∀ y ∈ L V δ, y ∈ V ↔ y ∈ V') ∧ ∀ d ≤ δ, d ≤ δ' → L V d = L V' d

/-! ## Ultrapowers -/

namespace Str
variable (S : Str.{v})

/-- p is the ordered pair {{x}, {x, y}}, in S. -/
def Pair (p x y : S.M) : Prop := ∃ a b, (∀ z, S.E z p ↔ z = a ∨ z = b) ∧ (∀ z, S.E z a ↔ z = x) ∧ ∀ z, S.E z b ↔ z = x ∨ z = y

/-- f(x) = y, in S: the pair (x, y) is an element of f. -/
def Val (f x y : S.M) : Prop := ∃ p, S.E p f ∧ S.Pair p x y

/-- f is a function with domain K, in S. -/
def Fun (f K : S.M) : Prop := (∀ x, S.E x K → ∃! y, S.Val f x y) ∧ ∀ p, S.E p f → ∃ x, S.E x K ∧ ∃ y, S.Pair p x y

/-- The set {x ∈ K : R(x)} is an element of S and has the predicate P. -/
def Large (K : S.M) (R : S.M → Prop) : Prop := ∃ u, (∀ x, S.E x u ↔ S.E x K ∧ R x) ∧ S.P u

end Str

/-- **T is the ultrapower of S by its own predicate**, with the functions f on K that are elements of S. ev(f) is the class of f. The classes of f and g are equal iff
f(x) = g(x) for almost all x in K, and in the same way for E and P. j(a) is the class of the constant function a, and k is the class of the identity on K.
S need not be well-founded: all is said inside S. -/
structure IsUltrapower (S : Str.{v}) (K : S.M) (T : Str.{v}) (j : S.M → T.M) (ev : S.M → T.M) (k : T.M) : Prop where
  onto : ∀ t, ∃ f, S.Fun f K ∧ ev f = t
  eq : ∀ f g, S.Fun f K → S.Fun g K → (ev f = ev g ↔ S.Large K fun x => ∃ y, S.Val f x y ∧ S.Val g x y)
  mem : ∀ f g, S.Fun f K → S.Fun g K → (T.E (ev f) (ev g) ↔ S.Large K fun x => ∃ y z, S.Val f x y ∧ S.Val g x z ∧ S.E y z)
  pred : ∀ f, S.Fun f K → (T.P (ev f) ↔ S.Large K fun x => ∃ y, S.Val f x y ∧ S.P y)
  const : ∀ a, ∃ f, S.Fun f K ∧ (∀ x, S.E x K → S.Val f x a) ∧ ev f = j a
  ident : ∃ f, S.Fun f K ∧ (∀ x, S.E x K → S.Val f x x) ∧ ev f = k

/-! ## Iterations -/

/-- Structures S_a for a ∈ W, maps S_a → S_b for a ≤ b, and maps from a structure S₀ to all S_a. -/
structure System (S₀ : Str.{v}) (W : Type w) [LinearOrder W] where
  S : W → Str.{v}
  map : ∀ {a b : W}, a ≤ b → (S a).M → (S b).M
  start : ∀ a, S₀.M → (S a).M

/-- b is a limit: not the least element, and without a predecessor. -/
def IsLim {W : Type w} [LinearOrder W] (b : W) : Prop := ¬ IsMin b ∧ ∀ a, ¬ a ⋖ b

/-- **The iterated ultrapower of S₀ by its predicate along W**, with the functions on K₀ and its images. The maps commute; S_a is S₀ for the least a; if b comes next after
a, then S_b is the ultrapower of S_a, with the canonical map; for a limit b, S_b is the direct limit of the earlier structures. -/
structure IsIteration {S₀ : Str.{v}} (K₀ : S₀.M) {W : Type w} [LinearOrder W] (D : System S₀ W) : Prop where
  map_refl : ∀ a x, D.map (le_refl a) x = x
  map_trans : ∀ {a b d} (h : a ≤ b) (k : b ≤ d) x, D.map k (D.map h x) = D.map (h.trans k) x
  map_start : ∀ {a b} (h : a ≤ b) x, D.map h (D.start a x) = D.start b x
  zero : ∀ a, IsMin a → IsIso (T := D.S a) (D.start a)
  succ : ∀ {a b} (h : a ⋖ b), ∃ ev k, IsUltrapower (D.S a) (D.start a K₀) (D.S b) (D.map h.le) ev k
  lim_onto : ∀ b, IsLim b → ∀ z, ∃ a, ∃ h : a < b, ∃ x, D.map h.le x = z
  lim_eq : ∀ b, IsLim b → ∀ a (h : a < b) x y, D.map h.le x = D.map h.le y ↔ ∃ d, ∃ l : a ≤ d, d < b ∧ D.map l x = D.map l y
  lim_mem : ∀ b, IsLim b → ∀ a (h : a < b) x y, (D.S b).E (D.map h.le x) (D.map h.le y) ↔ ∃ d, ∃ l : a ≤ d, d < b ∧ (D.S d).E (D.map l x) (D.map l y)
  lim_pred : ∀ b, IsLim b → ∀ a (h : a < b) x, (D.S b).P (D.map h.le x) ↔ ∃ d, ∃ l : a ≤ d, d < b ∧ (D.S d).P (D.map l x)

/-- **N is the iterated ultrapower of S₀ of length W, with the map j : S₀ → N**: the last structure of an iteration along W with one more element at the end. -/
def IsIterate {S₀ : Str.{v}} (K₀ : S₀.M) (W : Type w) [LinearOrder W] (N : Str.{v}) (j : S₀.M → N.M) : Prop :=
  ∃ D : System S₀ (WithTop W), IsIteration K₀ D ∧ ∃ i : (D.S ⊤).M → N.M, IsIso (S := D.S ⊤) i ∧ ∀ x, i (D.start ⊤ x) = j x

/-! ## The statements -/

/-- A normal measure on κ for all sets and functions is one for every level. So all statements below apply to it. -/
def AllLevels : Prop := ∀ (κ : Ordinal.{u}) (V : Set ZFSet.{u}), NormalAll V κ → ∀ δ, NormalFor V κ δ

/-- **One measure for κ.** If V and V' are normal measures on κ for all their levels, then they have the same levels, and the same elements in them. -/
def OneMeasure : Prop := ∀ (κ : Ordinal.{u}) (V V' : Set ZFSet.{u}), (∀ δ, NormalFor V κ δ) → (∀ δ, NormalFor V' κ δ) →
  ∀ d, L V d = L V' d ∧ ∀ y ∈ L V d, y ∈ V ↔ y ∈ V'

/-- The same for one level of each: μ and μ' are regular cardinals above 2^((2^|κ|)⁺). -/
def OneMeasureLevel : Prop := ∀ (κ : Ordinal.{u}) (V V' : Set ZFSet.{u}) (μ μ' : Cardinal.{u}), μ.IsRegular → μ'.IsRegular →
  (2 : Cardinal.{u}) ^ Order.succ ((2 : Cardinal.{u}) ^ κ.card) < μ → (2 : Cardinal.{u}) ^ Order.succ ((2 : Cardinal.{u}) ^ κ.card) < μ' →
  NormalFor V κ μ.ord → NormalFor V' κ μ'.ord → Same κ V V' μ.ord μ'.ord

/-- **Iterates exist**, along each linear order. ν is an uncountable cardinal, κ < ν, and V is a normal measure on κ for L_ν[V]. K is κ as an element of L_ν[V]. -/
def IteratesExist : Prop := ∀ (κ : Ordinal.{u}) (V : Set ZFSet.{u}) (ν : Cardinal.{u}), ℵ₀ < ν → κ < ν.ord → NormalFor V κ ν.ord →
  ∃ K : (lev V ν.ord).M, K.1 = κ.toZFSet ∧ ∀ (W : Type u) [LinearOrder W], ∃ N j, IsIterate K W N j

/-- **Iterates are unique** along each well-order, for every structure: there is an isomorphism that respects the maps. -/
def IteratesUnique : Prop := ∀ (S₀ : Str.{v}) (K₀ : S₀.M) (W : Type w) [LinearOrder W] [WellFoundedLT W] (N N' : Str.{v}) (j : S₀.M → N.M) (j' : S₀.M → N'.M),
  IsIterate K₀ W N j → IsIterate K₀ W N' j' → ∃ i : N.M → N'.M, IsIso i ∧ ∀ x, i (j x) = j' x

/-- **Iterates along well-orders are well-founded.** μ is a regular cardinal, V is a normal measure on κ for L_μ[V], and ν ≤ μ is an uncountable cardinal. Then this
holds for the iterates of L_ν[V]. -/
def IteratesWellFounded : Prop := ∀ (κ : Ordinal.{u}) (V : Set ZFSet.{u}) (μ ν : Cardinal.{u}), μ.IsRegular → ν ≤ μ → ℵ₀ < ν → NormalFor V κ μ.ord →
  ∀ K : (lev V ν.ord).M, K.1 = κ.toZFSet → ∀ (W : Type u) [LinearOrder W] [WellFoundedLT W] (N : Str.{u+1}) (j : (lev V ν.ord).M → N.M),
    IsIterate K W N j → WellFounded N.E

/-- **The maps are elementary.** μ is a regular uncountable cardinal, V is a normal measure on κ for L_μ[V], and D is an iteration of L_μ[V] along a well-order. Then all
maps of D keep the truth of all formulas. -/
def MapsElementary : Prop := ∀ (κ : Ordinal.{u}) (V : Set ZFSet.{u}) (μ : Cardinal.{u}), μ.IsRegular → ℵ₀ < μ → NormalFor V κ μ.ord →
  ∀ K : (lev V μ.ord).M, K.1 = κ.toZFSet → ∀ (W : Type u) [LinearOrder W] [WellFoundedLT W] (D : System (lev V μ.ord) W), IsIteration K D →
    (∀ a, Elementary (T := D.S a) (D.start a)) ∧ ∀ (a b : W) (h : a ≤ b), Elementary (S := D.S a) (T := D.S b) (D.map h)

/-- **Comparison.** V is a normal measure on κ for L_ν[V], V' is one on κ' for L_ν'[V'], with uncountable cardinals ν, ν' below a regular cardinal θ. If the iterates N, N'
of length θ are well-founded, then one of them is isomorphic to an initial part of the other. -/
def Comparison : Prop := ∀ (κ κ' : Ordinal.{u}) (V V' : Set ZFSet.{u}) (ν ν' θ : Cardinal.{u}), ℵ₀ < ν → ℵ₀ < ν' → θ.IsRegular → ν < θ → ν' < θ →
  NormalFor V κ ν.ord → NormalFor V' κ' ν'.ord → ∀ (K : (lev V ν.ord).M) (K' : (lev V' ν'.ord).M), K.1 = κ.toZFSet → K'.1 = κ'.toZFSet →
  ∀ (N N' : Str.{u+1}) (j : (lev V ν.ord).M → N.M) (j' : (lev V' ν'.ord).M → N'.M), IsIterate K θ.ord.ToType N j → IsIterate K' θ.ord.ToType N' j' →
    WellFounded N.E → WellFounded N'.E → (∃ i : N.M → N'.M, Initial i) ∨ ∃ i : N'.M → N.M, Initial i

/-- **Two ordinals κ ≤ κ'.** θ is the successor cardinal of 2^|κ'|. V is a normal measure on κ for L_μ[V], V' is one on κ' for L_μ'[V'], with regular μ, μ' above 2^θ.
Then some iterate of L_μ[V] of length α < θ is a level L_δ₁[V₁], κ goes to κ', V₁ is a normal measure on κ' for
this level, and V₁ and V' are the same on κ' in the sense of `Same`. -/
def TwoOrdinals : Prop := ∀ (κ κ' : Ordinal.{u}) (V V' : Set ZFSet.{u}) (μ μ' θ : Cardinal.{u}), κ ≤ κ' → θ = Order.succ ((2 : Cardinal.{u}) ^ κ'.card) →
  μ.IsRegular → μ'.IsRegular → (2 : Cardinal.{u}) ^ θ < μ → (2 : Cardinal.{u}) ^ θ < μ' → NormalFor V κ μ.ord → NormalFor V' κ' μ'.ord →
  ∀ K : (lev V μ.ord).M, K.1 = κ.toZFSet → ∃ α < θ.ord, ∃ (V₁ : Set ZFSet.{u}) (δ₁ : Ordinal.{u}) (j : (lev V μ.ord).M → (lev V₁ δ₁).M),
    IsIterate K α.ToType (lev V₁ δ₁) j ∧ (j K).1 = κ'.toZFSet ∧ NormalFor V₁ κ' δ₁ ∧ Same κ' V₁ V' δ₁ μ'.ord

end LogicUnity.CrossRepo.PlainMeas
