import LogicUnity.CrossRepo.RoadCrossRootMainPlainMeas
import Mathlib.SetTheory.Ordinal.Exponential

/-!
# One measure: further theorems as statements, from the same plain definitions

Continues `RoadCrossRootMainPlainMeas`; definitions and statements only, no proofs. Two new notions: `Bounded` (formulas in which every quantifier is bounded by a variable) and
`clubSets θ` (the subsets of θ that contain a closed unbounded set). The statements are proved in `RoadCrossRootMainPlainMoreProof`.

* `NormalUp`, `OneMeasurePlus`: a V that is normal for L_{κ⁺}[V] is normal for all levels, and there is at most one, as far as the levels can see.
* `Condensation`: a part X of L_δ[V] with witnesses for the statements ∃y φ, φ bounded, is isomorphic to a level L_d[V] with the same V.
* `LevelIteratesExist`, `LevelIteratesWellFounded`, `UltrapowerLevel`, `UltrapowerTheta`, `CompareTheta`: iterates of L_δ[V] for δ = ω^(ω^a), a a limit.
* `SmallLevel`: a countable level with a normal measure, all of whose iterates along well-orders are well-founded.
* `MapsElementaryCard`: the maps of an iteration of L_ν[V] are elementary if ν is an uncountable cardinal and cof ν ≠ cof κ.

"δ = ω^(ω^a), a a limit" holds for ω^(ω^ω), for every δ with ω^δ = δ, and for every uncountable cardinal. `Order.IsSuccLimit a` means that a is a limit and not 0.
-/

namespace LogicUnity.CrossRepo.PlainMeas
open Cardinal Ordinal

set_option autoImplicit false

universe u v w

/-! ## One measure for κ -/

/-- **Normal at κ⁺ is normal at all levels.** κ⁺ is the least cardinal above |κ|. -/
def NormalUp : Prop := ∀ (κ : Ordinal.{u}) (V : Set ZFSet.{u}), NormalFor V κ (Order.succ κ.card).ord → ∀ δ, NormalFor V κ δ

/-- **One measure for κ, from κ⁺.** If V and V' are normal measures on κ for L_{κ⁺}[V] and L_{κ⁺}[V'], then they have the same levels, and the same elements in them. -/
def OneMeasurePlus : Prop := ∀ (κ : Ordinal.{u}) (V V' : Set ZFSet.{u}), NormalFor V κ (Order.succ κ.card).ord → NormalFor V' κ (Order.succ κ.card).ord →
  ∀ d, L V d = L V' d ∧ ∀ y ∈ L V d, y ∈ V ↔ y ∈ V'

/-! ## Parts of a level -/

/-- Each quantifier in the formula has the form ∀z (z ∈ x → …), where x is a variable that is free at this place. -/
inductive Bounded : ∀ {n : ℕ}, Fml n → Prop
  | false {n : ℕ} : Bounded (.false : Fml n)
  | eq {n : ℕ} (i j : Fin n) : Bounded (.eq i j)
  | mem {n : ℕ} (i j : Fin n) : Bounded (.mem i j)
  | pred {n : ℕ} (i : Fin n) : Bounded (.pred i)
  | imp {n : ℕ} {φ ψ : Fml n} : Bounded φ → Bounded ψ → Bounded (.imp φ ψ)
  | all {n : ℕ} (j : Fin n) {φ : Fml (n+1)} : Bounded φ → Bounded (.all (.imp (.mem (Fin.last n) j.castSucc) φ))

/-- **Condensation.** δ > κ is an ordinal with ω^δ = δ, for example an uncountable cardinal, and V is any family of subsets of κ. X is a part of L_δ[V] that contains all ordinals
ξ ≤ κ. If a statement ∃y φ(v, y), φ bounded, v in X, is true in L_δ[V], then it has a witness y in X. Then (X, ∈, V) is isomorphic to a level L_d[V], with the same V, where
κ < d ≤ δ and d is a limit. The isomorphism fixes each subset of κ in X, and each element of a transitive set Y ⊆ X. -/
def Condensation : Prop := ∀ (κ δ : Ordinal.{u}) (V X : Set ZFSet.{u}), ω ^ δ = δ → κ < δ → (∀ x ∈ V, x ⊆ κ.toZFSet) → X ⊆ L V δ → (∀ ξ ≤ κ, ξ.toZFSet ∈ X) →
  (∀ (n : ℕ) (φ : Fml (n+1)), Bounded φ → ∀ v : Fin n → (lev V δ).M, (∀ i, (v i).1 ∈ X) →
    (∃ y, Sat (lev V δ) φ (Fin.snoc v y)) → ∃ y, y.1 ∈ X ∧ Sat (lev V δ) φ (Fin.snoc v y)) →
  ∃ d ≤ δ, κ < d ∧ Order.IsSuccLimit d ∧ ∃ i : (on X V).M → (lev V d).M, IsIso i ∧ (∀ x, x.1 ⊆ κ.toZFSet → (i x).1 = x.1) ∧
    ∀ Y ⊆ X, (∀ x ∈ Y, ∀ y ∈ x, y ∈ Y) → ∀ x, x.1 ∈ Y → (i x).1 = x.1

/-! ## Iterates of L_δ[V] for δ = ω^(ω^a) -/

/-- **Iterates exist** for these δ > κ, along each linear order. K is κ as an element of L_δ[V]. -/
def LevelIteratesExist : Prop := ∀ (κ a δ : Ordinal.{u}) (V : Set ZFSet.{u}), Order.IsSuccLimit a → δ = ω ^ (ω ^ a) → κ < δ → NormalFor V κ δ →
  ∃ K : (lev V δ).M, K.1 = κ.toZFSet ∧ ∀ (W : Type u) [LinearOrder W], ∃ N j, IsIterate K W N j

/-- **If V is a normal measure on κ for all sets and functions, the iterates along well-orders are well-founded**, for these δ. -/
def LevelIteratesWellFounded : Prop := ∀ (κ a δ : Ordinal.{u}) (V : Set ZFSet.{u}), Order.IsSuccLimit a → δ = ω ^ (ω ^ a) → NormalAll V κ →
  ∀ K : (lev V δ).M, K.1 = κ.toZFSet → ∀ (W : Type u) [LinearOrder W] [WellFoundedLT W] (N : Str.{u+1}) (j : (lev V δ).M → N.M), IsIterate K W N j → WellFounded N.E

/-- **A well-founded iterate is a level.** V is a normal measure on κ for L_δ[V], and N is a well-founded iterate of L_δ[V] along a well-order, with the map j. Then N is isomorphic
to L_δ'[V'] for a δ' ≥ δ of the same form and a normal measure V' on some κ' for this level, and κ goes to κ'. -/
def UltrapowerLevel : Prop := ∀ (κ a δ : Ordinal.{u}) (V : Set ZFSet.{u}), Order.IsSuccLimit a → δ = ω ^ (ω ^ a) → NormalFor V κ δ →
  ∀ K : (lev V δ).M, K.1 = κ.toZFSet → ∀ (W : Type u) [LinearOrder W] [WellFoundedLT W] (N : Str.{u+1}) (j : (lev V δ).M → N.M), IsIterate K W N j → WellFounded N.E →
    ∃ (κ' a' δ' : Ordinal.{u}) (V' : Set ZFSet.{u}), Order.IsSuccLimit a' ∧ δ' = ω ^ (ω ^ a') ∧ δ ≤ δ' ∧ NormalFor V' κ' δ' ∧
      ∃ i : N.M → (lev V' δ').M, IsIso i ∧ (i (j K)).1 = κ'.toZFSet

/-- The subsets of θ that contain a closed unbounded subset C of θ. -/
def clubSets (θ : Cardinal.{u}) : Set ZFSet.{u} := {y | y ⊆ θ.ord.toZFSet ∧ ∃ C : Set Ordinal.{u}, (∀ ξ ∈ C, ξ < θ.ord ∧ ξ.toZFSet ∈ y) ∧ (∀ α < θ.ord, ∃ ξ ∈ C, α < ξ) ∧
  ∀ ζ < θ.ord, ζ ≠ 0 → (∀ α < ζ, ∃ ξ ∈ C, α < ξ ∧ ξ < ζ) → ζ ∈ C}

/-- **The iterate of length θ**, for a regular uncountable cardinal θ > δ: if it is well-founded, it is L_δ'[C] where C = `clubSets θ` does not depend on κ, δ and V. C is a normal
measure on θ for this level, and κ goes to θ. -/
def UltrapowerTheta : Prop := ∀ (κ a δ : Ordinal.{u}) (V : Set ZFSet.{u}) (θ : Cardinal.{u}), Order.IsSuccLimit a → δ = ω ^ (ω ^ a) → NormalFor V κ δ →
  θ.IsRegular → ℵ₀ < θ → δ < θ.ord →
  ∀ K : (lev V δ).M, K.1 = κ.toZFSet → ∀ (N : Str.{u+1}) (j : (lev V δ).M → N.M), IsIterate K θ.ord.ToType N j → WellFounded N.E →
    ∃ a' δ' : Ordinal.{u}, Order.IsSuccLimit a' ∧ δ' = ω ^ (ω ^ a') ∧ δ ≤ δ' ∧ NormalFor (clubSets θ) θ.ord δ' ∧
      ∃ i : N.M → (lev (clubSets θ) δ').M, IsIso i ∧ (i (j K)).1 = θ.ord.toZFSet

/-- **Comparison** for two levels of this form below a regular uncountable cardinal θ: if the iterates N, N' of length θ are well-founded, then one of them is isomorphic to an initial
part of the other. -/
def CompareTheta : Prop := ∀ (κ κ' a a' δ δ' : Ordinal.{u}) (V V' : Set ZFSet.{u}) (θ : Cardinal.{u}), Order.IsSuccLimit a → Order.IsSuccLimit a' →
  δ = ω ^ (ω ^ a) → δ' = ω ^ (ω ^ a') → θ.IsRegular → ℵ₀ < θ → δ < θ.ord → δ' < θ.ord → NormalFor V κ δ → NormalFor V' κ' δ' →
  ∀ (K : (lev V δ).M) (K' : (lev V' δ').M), K.1 = κ.toZFSet → K'.1 = κ'.toZFSet →
  ∀ (N N' : Str.{u+1}) (j : (lev V δ).M → N.M) (j' : (lev V' δ').M → N'.M), IsIterate K θ.ord.ToType N j → IsIterate K' θ.ord.ToType N' j' →
    WellFounded N.E → WellFounded N'.E → (∃ i : N.M → N'.M, Initial i) ∨ ∃ i : N'.M → N.M, Initial i

/-! ## A countable level -/

/-- **A countable level with well-founded iterates.** Assume that some ordinal κ₀ has a normal measure for all sets and functions. Then there are countable ordinals κ < d, ω^d = d,
and a normal measure V on κ for L_d[V], V ⊆ L_d[V], such that all iterates of L_d[V] along well-orders are well-founded, and each element of L_d[V] is the only solution of a formula
without parameters. V is not closed under countable intersections: some sets G₀, G₁, … in V have no common element. And κ has no normal measure for all sets and functions.
(The last two clauses hold for every countable κ and every such V: `tails_countable`, `no_normal_countable`.) -/
def SmallLevel : Prop := (∃ (κ₀ : Ordinal.{u}) (V₀ : Set ZFSet.{u}), NormalAll V₀ κ₀) →
  ∃ (κ d : Ordinal.{u}) (V : Set ZFSet.{u}), κ < d ∧ d.card ≤ ℵ₀ ∧ ω ^ d = d ∧ (L V d).Countable ∧ NormalFor V κ d ∧ V ⊆ L V d ∧
    (∀ K : (lev V d).M, K.1 = κ.toZFSet → ∀ (W : Type u) [LinearOrder W] [WellFoundedLT W] (N : Str.{u+1}) (j : (lev V d).M → N.M), IsIterate K W N j → WellFounded N.E) ∧
    (∀ x : (lev V d).M, ∃ φ : Fml 1, ∀ z, Sat (lev V d) φ (fun _ => z) ↔ z = x) ∧
    (∃ G : ℕ → ZFSet.{u}, (∀ n, G n ∈ V) ∧ ∀ z, ∃ n, z ∉ G n) ∧ ∀ V' : Set ZFSet.{u}, ¬ NormalAll V' κ

/-! ## Elementary maps -/

/-- **The maps are elementary** for an uncountable cardinal ν, regular or singular, whose cofinality is not the one of κ. V is a normal measure on κ for L_ν[V], and D is an iteration
of L_ν[V] along a well-order. Then all maps of D keep the truth of all formulas. -/
def MapsElementaryCard : Prop := ∀ (κ : Ordinal.{u}) (V : Set ZFSet.{u}) (ν : Cardinal.{u}), ℵ₀ < ν → ν.ord.cof ≠ κ.cof → NormalFor V κ ν.ord →
  ∀ K : (lev V ν.ord).M, K.1 = κ.toZFSet → ∀ (W : Type u) [LinearOrder W] [WellFoundedLT W] (D : System (lev V ν.ord) W), IsIteration K D →
    (∀ a, Elementary (T := D.S a) (D.start a)) ∧ ∀ (a b : W) (h : a ≤ b), Elementary (S := D.S a) (T := D.S b) (D.map h)

end LogicUnity.CrossRepo.PlainMeas
