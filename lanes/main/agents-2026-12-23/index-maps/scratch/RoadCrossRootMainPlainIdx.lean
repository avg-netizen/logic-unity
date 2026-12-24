import LogicUnity.CrossRepo.RoadCrossRootMainPlainIter
import LogicUnity.CrossRepo.RoadCrossRootMainPlainMore
import Mathlib.Algebra.Order.Ring.Rat

/-!
# One measure: maps of the index order, critical points, well-foundedness, from plain definitions

Definitions and statements only. The iterates are those of `RoadCrossRootMainPlainIter` (`IsIterateAt`, `IsIterationAt`). Proofs: `RoadCrossRootMainPlainIdxMap` and
`RoadCrossRootMainPlainIdxLimit` (every structure S₀), `RoadCrossRootMainPlainIdxLevel` and `RoadCrossRootMainPlainIdxProof` (levels L_δ[V]).

* `IndexMaps`, `IndexCompose`, `IndexAut`, `SystemMaps`: an increasing map σ : W → W' gives exactly one map of the iterates. For every S₀.
* `IndexSigma`, `StartSigma`, `IndexAll`, `NotAll`: which formulas it preserves, for levels.
* `RationalShift`: along the rationals the map S₀ → N does not determine the points.
* `NotInRange`, `CriticalPoint`: the point κ_a is the first new element of S_b, a < b.
* `WfCountable`, `WfOmegaOne`: countable orders decide whether iterates are well-founded.
* `ExistFinite`: iterates along finite orders give iterates along all orders, for every S₀. `ExistLarge`: an application to levels.
-/

namespace LogicUnity.CrossRepo.PlainMeas
open Cardinal Ordinal

set_option autoImplicit false

universe u v w w'

/-! ## The map that belongs to an increasing map of the index orders -/

/-- **i : N → N' is the map of σ : W → W'**: if y is the value of a function f of S₀ at κ_b₁, …, κ_bₙ in N, then i(y) is the value of f at κ'_σ(b₁), …, κ'_σ(bₙ) in N'. -/
def IsIndexMap {S₀ : Str.{v}} (K₀ : S₀.M) {W : Type w} {W' : Type w'} {N N' : Str.{v}} (j : S₀.M → N.M) (k : W → N.M) (j' : S₀.M → N'.M) (k' : W' → N'.M)
    (σ : W → W') (i : N.M → N'.M) : Prop :=
  ∀ (n : ℕ) (f : S₀.M) (b : Fin n → W) (y : N.M), S₀.FunN n f K₀ → N.ValN (j f) (fun l => k (b l)) y → N'.ValN (j' f) (fun l => k' (σ (b l))) (i y)

/-- i is an isomorphism onto a part of T. -/
structure Embeds {S T : Str.{v}} (i : S.M → T.M) : Prop where
  inj : Function.Injective i
  mem : ∀ x y, S.E x y ↔ T.E (i x) (i y)
  pred : ∀ x, S.P x ↔ T.P (i x)

/-- **Existence and uniqueness**, for every structure S₀. The map is an isomorphism onto a part of N'; it respects the maps from S₀ and sends κ_a to κ'_σ(a). -/
def IndexMaps : Prop := ∀ (S₀ : Str.{v}) (K₀ : S₀.M) (W : Type w) (W' : Type w') [LinearOrder W] [LinearOrder W'] (σ : W → W') (N N' : Str.{v}) (j : S₀.M → N.M)
  (k : W → N.M) (j' : S₀.M → N'.M) (k' : W' → N'.M), StrictMono σ → IsIterateAt K₀ W N j k → IsIterateAt K₀ W' N' j' k' →
  (∃! i, IsIndexMap K₀ j k j' k' σ i) ∧
    ∀ i, IsIndexMap K₀ j k j' k' σ i → Embeds (S := N) (T := N') i ∧ (∀ x, i (j x) = j' x) ∧ ∀ a, i (k a) = k' (σ a)

/-- **Identity and composition**; and a map of W onto W' gives an isomorphism. -/
def IndexCompose : Prop := ∀ (S₀ : Str.{v}) (K₀ : S₀.M) (W W' W'' : Type w) [LinearOrder W] [LinearOrder W'] [LinearOrder W''] (N N' N'' : Str.{v})
  (j : S₀.M → N.M) (k : W → N.M) (j' : S₀.M → N'.M) (k' : W' → N'.M) (j'' : S₀.M → N''.M) (k'' : W'' → N''.M),
  IsIterateAt K₀ W N j k → IsIterateAt K₀ W' N' j' k' → IsIterateAt K₀ W'' N'' j'' k'' →
  IsIndexMap K₀ j k j k id (fun x => x) ∧
  (∀ (σ : W → W') (τ : W' → W'') i i', IsIndexMap K₀ j k j' k' σ i → IsIndexMap K₀ j' k' j'' k'' τ i' → IsIndexMap K₀ j k j'' k'' (τ ∘ σ) fun x => i' (i x)) ∧
  ∀ (σ : W → W') i, StrictMono σ → Function.Surjective σ → IsIndexMap K₀ j k j' k' σ i → IsIso (S := N) (T := N') i

/-- **Automorphisms.** Each automorphism of the order W gives exactly one automorphism of N that fixes the image of S₀ and moves the points in the same way. -/
def IndexAut : Prop := ∀ (S₀ : Str.{v}) (K₀ : S₀.M) (W : Type w) [LinearOrder W] (e : W ≃o W) (N : Str.{v}) (j : S₀.M → N.M) (k : W → N.M), IsIterateAt K₀ W N j k →
  ∃! i : N.M → N.M, IsIso (S := N) (T := N) i ∧ (∀ x, i (j x) = j x) ∧ ∀ a, i (k a) = k (e a)

/-- In a system the map S_a → S_b is the one of the inclusion of {c : c < a} in {c : c < b}. -/
def SystemMaps : Prop := ∀ (S₀ : Str.{v}) (K₀ : S₀.M) (W : Type w) [LinearOrder W] (D : System S₀ W) (k : ∀ b, Set.Iio b → (D.S b).M), IsIterationAt K₀ D k →
  ∀ (a b : W) (h : a ≤ b), IsIndexMap K₀ (D.start a) (k a) (D.start b) (k b) (fun c => ⟨c.1, lt_of_lt_of_le c.2 h⟩) (D.map h)

/-! ## Formulas

In the next statements δ = ω^(ω^a) for a limit a, V is a normal measure on κ for L_δ[V], and K is κ as an element of L_δ[V]. -/

/-- **Bounded formulas, and bounded formulas after one existential quantifier, are preserved in both directions**; and N' is not longer than the image of S₀: each element of N' is an
element of some j'(B). -/
def IndexSigma : Prop := ∀ (κ a δ : Ordinal.{u}) (V : Set ZFSet.{u}), Order.IsSuccLimit a → δ = ω ^ (ω ^ a) → NormalFor V κ δ → ∀ K : (lev V δ).M, K.1 = κ.toZFSet →
  ∀ (W W' : Type u) [LinearOrder W] [LinearOrder W'] (σ : W → W') (N N' : Str.{u+1}) (j : (lev V δ).M → N.M) (k : W → N.M) (j' : (lev V δ).M → N'.M) (k' : W' → N'.M),
  StrictMono σ → IsIterateAt K W N j k → IsIterateAt K W' N' j' k' → (∀ y, ∃ B, N'.E y (j' B)) ∧
    ∀ i, IsIndexMap K j k j' k' σ i →
      (∀ (n : ℕ) (φ : Fml n), Bounded φ → ∀ x : Fin n → N.M, Sat N' φ (fun l => i (x l)) ↔ Sat N φ x) ∧
      ∀ (n : ℕ) (φ : Fml (n+1)), Bounded φ → ∀ x : Fin n → N.M, (∃ y, Sat N' φ (Fin.snoc (fun l => i (x l)) y)) ↔ ∃ y, Sat N φ (Fin.snoc x y)

/-- The same for the map L_δ[V] → N. -/
def StartSigma : Prop := ∀ (κ a δ : Ordinal.{u}) (V : Set ZFSet.{u}), Order.IsSuccLimit a → δ = ω ^ (ω ^ a) → NormalFor V κ δ → ∀ K : (lev V δ).M, K.1 = κ.toZFSet →
  ∀ (W : Type u) [LinearOrder W] (N : Str.{u+1}) (j : (lev V δ).M → N.M) (k : W → N.M), IsIterateAt K W N j k →
    (∀ (n : ℕ) (φ : Fml n), Bounded φ → ∀ x : Fin n → (lev V δ).M, Sat N φ (fun l => j (x l)) ↔ Sat (lev V δ) φ x) ∧
    ∀ (n : ℕ) (φ : Fml (n+1)), Bounded φ → ∀ x : Fin n → (lev V δ).M, (∃ y, Sat N φ (Fin.snoc (fun l => j (x l)) y)) ↔ ∃ y, Sat (lev V δ) φ (Fin.snoc x y)

/-- **All formulas are preserved** if δ = ν is an uncountable cardinal whose cofinality is not the one of κ; W and W' are any linear orders. The map S₀ → N preserves them too. -/
def IndexAll : Prop := ∀ (κ : Ordinal.{u}) (V : Set ZFSet.{u}) (ν : Cardinal.{u}), ℵ₀ < ν → ν.ord.cof ≠ κ.cof → NormalFor V κ ν.ord → ∀ K : (lev V ν.ord).M, K.1 = κ.toZFSet →
  ∀ (W W' : Type u) [LinearOrder W] [LinearOrder W'] (σ : W → W') (N N' : Str.{u+1}) (j : (lev V ν.ord).M → N.M) (k : W → N.M) (j' : (lev V ν.ord).M → N'.M)
  (k' : W' → N'.M), StrictMono σ → IsIterateAt K W N j k → IsIterateAt K W' N' j' k' →
  Elementary (T := N) j ∧ ∀ i, IsIndexMap K j k j' k' σ i → Elementary (S := N) (T := N') i

/-- **Not all formulas are preserved in general.** For each κ > 0 there is δ > κ with ω^δ = δ such that for each V that is normal on κ for L_δ[V], and each iterate N of L_δ[V] along an
order with at least one element, some formula is true of κ in L_δ[V] and false of its image in N. -/
def NotAll : Prop := ∀ κ : Ordinal.{u}, 0 < κ → ∃ δ, κ < δ ∧ ω ^ δ = δ ∧ ∀ V : Set ZFSet.{u}, NormalFor V κ δ → ∀ K : (lev V δ).M, K.1 = κ.toZFSet →
  ∀ (W : Type u) [LinearOrder W] [Nonempty W] (N : Str.{u+1}) (j : (lev V δ).M → N.M) (k : W → N.M), IsIterateAt K W N j k →
    ∃ φ : Fml 1, Sat (lev V δ) φ (fun _ => K) ∧ ¬ Sat N φ fun _ => j K

/-! ## The points -/

/-- **The map S₀ → N does not determine the points.** There is an iterate N of L_δ[V] along ℚ, with j and κ_q, such that the points κ_(q+1) serve as well, with the same N and j. No
κ_q is κ_(q+1). There is an automorphism of N that fixes each j(x) and sends each κ_q to κ_(q+1). -/
def RationalShift : Prop := ∀ (κ a δ : Ordinal.{u}) (V : Set ZFSet.{u}), Order.IsSuccLimit a → δ = ω ^ (ω ^ a) → NormalFor V κ δ → ∀ K : (lev V δ).M, K.1 = κ.toZFSet →
  ∃ (N : Str.{u+1}) (j : (lev V δ).M → N.M) (k : ℚ → N.M), IsIterateAt K ℚ N j k ∧ IsIterateAt K ℚ N j (fun q => k (q + 1)) ∧ (∀ q, k q ≠ k (q + 1)) ∧
    ∃ i : N.M → N.M, IsIso (S := N) (T := N) i ∧ (∀ x, i (j x) = j x) ∧ ∀ q, i (k q) = k (q + 1)

/-- **κ_a is a new element of S_b**, for each S₀ in which no subset of K₀ with at most one element is large. Different indices have different points. -/
def NotInRange : Prop := ∀ (S₀ : Str.{v}) (K₀ : S₀.M) (W : Type w) [LinearOrder W], (∀ R : S₀.M → Prop, (∀ x y, R x → R y → x = y) → ¬ S₀.Large K₀ R) →
  (∀ (N : Str.{v}) (j : S₀.M → N.M) (k : W → N.M), IsIterateAt K₀ W N j k → Function.Injective k) ∧
  ∀ (D : System S₀ W) (k : ∀ b, Set.Iio b → (D.S b).M), IsIterationAt K₀ D k → ∀ (a b : W) (h : a < b) (x : (D.S a).M), D.map h.le x ≠ k b ⟨a, h⟩

/-- **The critical point.** Let a < b, and let K_a be the image of κ in S_a. Then the map S_a → S_b is an isomorphism of the part {x : x E K_a} of S_a onto the part {y : y E κ_a} of S_b;
κ_a is not in its range, and κ_a E K_b. So below K_a the map adds nothing, and κ_a takes the place of K_a. "Below" means the relation E of the structure; no well-foundedness is needed.
(If S_a and S_b are transitive sets with ∈, the map is the identity on the elements of K_a, κ_a = K_a, and K_a is moved.) -/
def CriticalPoint : Prop := ∀ (κ a₀ δ : Ordinal.{u}) (V : Set ZFSet.{u}), Order.IsSuccLimit a₀ → δ = ω ^ (ω ^ a₀) → NormalFor V κ δ → ∀ K : (lev V δ).M, K.1 = κ.toZFSet →
  ∀ (W : Type u) [LinearOrder W] (D : System (lev V δ) W) (k : ∀ b, Set.Iio b → (D.S b).M), IsIterationAt K D k → ∀ (a b : W) (h : a < b),
    Embeds (S := D.S a) (T := D.S b) (D.map h.le) ∧
    (∀ y, (D.S b).E y (k b ⟨a, h⟩) ↔ ∃ x, (D.S a).E x (D.start a K) ∧ D.map h.le x = y) ∧
    (∀ x, D.map h.le x ≠ k b ⟨a, h⟩) ∧ (D.S b).E (k b ⟨a, h⟩) (D.start b K)

/-! ## Well-foundedness -/

/-- **Countable parts of the index order decide**: for a level and any linear order W the iterate along W is well-founded iff the iterates along all countable subsets of W are. -/
def WfCountable : Prop := ∀ (κ a δ : Ordinal.{u}) (V : Set ZFSet.{u}), Order.IsSuccLimit a → δ = ω ^ (ω ^ a) → NormalFor V κ δ → ∀ K : (lev V δ).M, K.1 = κ.toZFSet →
  ∀ (W : Type u) [LinearOrder W] (N : Str.{u+1}) (j : (lev V δ).M → N.M) (k : W → N.M), IsIterateAt K W N j k →
    (WellFounded N.E ↔ ∀ (A : Set W), A.Countable → ∀ (N' : Str.{u+1}) (j' : (lev V δ).M → N'.M) (k' : A → N'.M), IsIterateAt K A N' j' k' → WellFounded N'.E)

/-- **One order decides for all well-orders**: the iterates of a level along all well-orders are well-founded iff those along the countable well-orders are, and iff the one along the first
uncountable ordinal is. -/
def WfOmegaOne : Prop := ∀ (κ a δ : Ordinal.{u}) (V : Set ZFSet.{u}), Order.IsSuccLimit a → δ = ω ^ (ω ^ a) → NormalFor V κ δ → ∀ K : (lev V δ).M, K.1 = κ.toZFSet →
  let Wf := fun (W : Type u) [LinearOrder W] => ∀ (N : Str.{u+1}) (j : (lev V δ).M → N.M) (k : W → N.M), IsIterateAt K W N j k → WellFounded N.E
  ((∀ (W : Type u) [LinearOrder W] [WellFoundedLT W], Wf W) ↔ ∀ (W : Type u) [LinearOrder W] [WellFoundedLT W], Countable W → Wf W) ∧
  ((∀ (W : Type u) [LinearOrder W] [WellFoundedLT W], Wf W) ↔ Wf (ℵ₁ : Cardinal.{u}).ord.ToType)

/-! ## Existence for other structures -/

/-- s = {x, y}, in S. -/
def Str.Two (S : Str.{v}) (s x y : S.M) : Prop := ∀ z, S.E z s ↔ z = x ∨ z = y

/-- **Finite orders are enough.** Let S₀ be any structure. Suppose that for each n there is an iterate along n = {0, …, n-1}, and that the maps between iterates along finite orders keep the
relation s = {x, y}. Then there is an iterate along each linear order. -/
def ExistFinite : Prop := ∀ (S₀ : Str.{v}) (K₀ : S₀.M), (∀ n : ℕ, ∃ N j k, IsIterateAt K₀ (Fin n) N j k) →
  (∀ (m n : ℕ) (σ : Fin m → Fin n) (N N' : Str.{v}) (j : S₀.M → N.M) (k : Fin m → N.M) (j' : S₀.M → N'.M) (k' : Fin n → N'.M) (i : N.M → N'.M), StrictMono σ →
    IsIterateAt K₀ (Fin m) N j k → IsIterateAt K₀ (Fin n) N' j' k' → IsIndexMap K₀ j k j' k' σ i → ∀ s x y, N.Two s x y → N'.Two (i s) (i x) (i y)) →
  ∀ (W : Type v) [LinearOrder W], ∃ N j k, IsIterateAt K₀ W N j k

/-- The levels satisfy the two conditions. So their iterates exist also along linear orders of the next universe, for example along the class of all ordinals of the universe of V. -/
def ExistLarge : Prop := ∀ (κ a δ : Ordinal.{u}) (V : Set ZFSet.{u}), Order.IsSuccLimit a → δ = ω ^ (ω ^ a) → NormalFor V κ δ → ∀ K : (lev V δ).M, K.1 = κ.toZFSet →
  ∀ (W : Type (u+1)) [LinearOrder W], ∃ N j k, IsIterateAt K W N j k

end LogicUnity.CrossRepo.PlainMeas
