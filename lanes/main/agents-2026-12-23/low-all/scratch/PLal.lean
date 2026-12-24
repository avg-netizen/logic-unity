import LogicUnity.CrossRepo.RoadCrossRootMainPlainAle

/-!
# One measure: parts of a level, and two critical points, for every limit δ, as statements from the same plain definitions

Continues `RoadCrossRootMainPlainMeas`, `…PlainMore` and `…PlainAle`; definitions and statements only, no proofs. Two new notions: `HasWitnesses` and `succL V κ`, the ordinal κ⁺ of L[V].
The statements are proved in `RoadCrossRootMainPlainLalProof`. δ is any limit ordinal, for example κ + ω; `Order.IsSuccLimit δ` means that δ is a limit and not 0.

* `LimitCondensation`: a part X of L_δ[V] with witnesses for finitely many bounded formulas is isomorphic to a level L_d[V'], where V' is the image of V. No κ, no condition on V or on the ordinals in X.
* `LimitCondensationSame`: if V is a family of subsets of κ and X has all ordinals ξ ≤ κ, it is the same V. This is `Condensation` without the condition ω^δ = δ.
* `LimitCondensationNormal`: if V is a normal measure on κ, then V' is one on the image κ' of κ. When it is the same measure, and when not.
* `LimitKappaMoves`: for uncountable κ, each countable part of L_δ[V] is in an X with κ' < κ.
* `LimitIterationsExist`: iterations of L_δ[V] along each linear order.
* `LimitTwoKappas`: κ ≤ κ', lengths from κ⁺ of L[V] and κ'⁺ of L[V'] on: L_δ'[V'] and a stage of the iteration of L_δ[V] have the same measure and the same levels, as far as both go.
-/

namespace LogicUnity.CrossRepo.PlainMeas
open Cardinal Ordinal

set_option autoImplicit false

universe u

/-! ## Parts of a level -/

/-- If the statement ∃y φ(v, y), v in X, is true in L_δ[V], then it has a witness y in X. -/
def HasWitnesses (V : Set ZFSet.{u}) (δ : Ordinal.{u}) (X : Set ZFSet.{u}) {n : ℕ} (φ : Fml (n+1)) : Prop := ∀ v : Fin n → (lev V δ).M, (∀ i, (v i).1 ∈ X) →
  (∃ y, Sat (lev V δ) φ (Fin.snoc v y)) → ∃ y, y.1 ∈ X ∧ Sat (lev V δ) φ (Fin.snoc v y)

/-- **Condensation for every limit δ, with one finite list F of bounded formulas.** V is any class of sets, δ any limit, and X a part of L_δ[V] that has witnesses for the formulas of F.
Then (X, ∈, V) is isomorphic to a level L_d[V'], where d ≤ δ is a limit and V' ⊆ L_d[V']. So V' is the image of V ∩ X. The isomorphism fixes each element of a transitive set Y ⊆ X. -/
def LimitCondensation : Prop := ∃ F : List (Σ n : ℕ, Fml (n+1)), (∀ p ∈ F, Bounded p.2) ∧ ∀ (δ : Ordinal.{u}) (V X : Set ZFSet.{u}), Order.IsSuccLimit δ → X ⊆ L V δ →
  (∀ p ∈ F, HasWitnesses V δ X p.2) → ∃ d ≤ δ, Order.IsSuccLimit d ∧ ∃ V' ⊆ L V' d, ∃ i : (on X V).M → (lev V' d).M, IsIso i ∧
    ∀ Y ⊆ X, (∀ x ∈ Y, ∀ y ∈ x, y ∈ Y) → ∀ x, x.1 ∈ Y → (i x).1 = x.1

/-- **Condensation with the same V**, for every limit δ. This is `Condensation` with "δ is a limit" in place of ω^δ = δ. V is any family of subsets of κ, and X contains all ordinals ξ ≤ κ and has witnesses
for all bounded formulas. Then (X, ∈, V) is isomorphic to a level L_d[V], with the same V, κ < d ≤ δ, and the isomorphism fixes each subset of κ in X and each element of a transitive set Y ⊆ X. -/
def LimitCondensationSame : Prop := ∀ (κ δ : Ordinal.{u}) (V X : Set ZFSet.{u}), Order.IsSuccLimit δ → κ < δ → (∀ x ∈ V, x ⊆ κ.toZFSet) → X ⊆ L V δ → (∀ ξ ≤ κ, ξ.toZFSet ∈ X) →
  (∀ (n : ℕ) (φ : Fml (n+1)), Bounded φ → HasWitnesses V δ X φ) →
  ∃ d ≤ δ, κ < d ∧ Order.IsSuccLimit d ∧ ∃ i : (on X V).M → (lev V d).M, IsIso i ∧ (∀ x, x.1 ⊆ κ.toZFSet → (i x).1 = x.1) ∧
    ∀ Y ⊆ X, (∀ x ∈ Y, ∀ y ∈ x, y ∈ Y) → ∀ x, x.1 ∈ Y → (i x).1 = x.1

/-- **Condensation of a level with a normal measure**, for every limit δ > κ. V is a normal measure on κ for L_δ[V], and X ⊆ L_δ[V] has witnesses for all bounded formulas. Then κ is in X, and
(X, ∈, V) is isomorphic to a level L_d[V'], d ≤ δ a limit, where V' ⊆ L_d[V'] is a normal measure on some κ' ≤ κ for this level, and κ goes to κ'. Moreover:
* δ = κ + ω gives d = κ' + ω, and ω·δ = δ gives ω·d = d;
* if all ordinals below κ are in X, then κ' = κ, and V' and V have the same levels up to d and the same elements in L_d[V'];
* if κ' < κ, then the set κ' is in V' and not in V. -/
def LimitCondensationNormal : Prop := ∀ (κ δ : Ordinal.{u}) (V X : Set ZFSet.{u}), Order.IsSuccLimit δ → κ < δ → NormalFor V κ δ → X ⊆ L V δ →
  (∀ (n : ℕ) (φ : Fml (n+1)), Bounded φ → HasWitnesses V δ X φ) → ∃ (hκ : κ.toZFSet ∈ X) (κ' d : Ordinal.{u}) (V' : Set ZFSet.{u}), κ' ≤ κ ∧ κ' < d ∧ d ≤ δ ∧ Order.IsSuccLimit d ∧
    NormalFor V' κ' d ∧ V' ⊆ L V' d ∧ (∃ i : (on X V).M → (lev V' d).M, IsIso i ∧ (i ⟨κ.toZFSet, hκ⟩).1 = κ'.toZFSet) ∧ (δ = κ + ω → d = κ' + ω) ∧ (ω * δ = δ → ω * d = d) ∧
    ((∀ ξ < κ, ξ.toZFSet ∈ X) → κ' = κ ∧ (∀ a ≤ d, L V' a = L V a) ∧ ∀ y ∈ L V' d, y ∈ V' ↔ y ∈ V) ∧ (κ' < κ → κ'.toZFSet ∈ V' ∧ κ'.toZFSet ∉ V)

/-- **Parts in which κ moves.** κ is not countable, δ > κ is a limit, and V is a normal measure on κ for L_δ[V]. Then each countable P ⊆ L_δ[V] is contained in an X as in the last theorem with κ' < κ. -/
def LimitKappaMoves : Prop := ∀ (κ δ : Ordinal.{u}) (V P : Set ZFSet.{u}), Order.IsSuccLimit δ → κ < δ → NormalFor V κ δ → ℵ₀ < κ.card → P ⊆ L V δ → P.Countable →
  ∃ X, P ⊆ X ∧ X ⊆ L V δ ∧ (∀ (n : ℕ) (φ : Fml (n+1)), Bounded φ → HasWitnesses V δ X φ) ∧ ∃ (hκ : κ.toZFSet ∈ X) (κ' d : Ordinal.{u}) (V' : Set ZFSet.{u}), κ' < κ ∧ κ' < d ∧ d ≤ δ ∧
    Order.IsSuccLimit d ∧ NormalFor V' κ' d ∧ V' ⊆ L V' d ∧ ∃ i : (on X V).M → (lev V' d).M, IsIso i ∧ (i ⟨κ.toZFSet, hκ⟩).1 = κ'.toZFSet

/-! ## Two critical points -/

/-- A function in some L_β[V] maps κ, or a part of κ, onto the ordinal e. -/
def HasMap (V : Set ZFSet.{u}) (κ e : Ordinal.{u}) : Prop := ∃ β, ∃ F ∈ L V β, (∀ a y y', ZFSet.pair a y ∈ F → ZFSet.pair a y' ∈ F → y = y') ∧ ∀ ξ < e, ∃ α < κ, ZFSet.pair α.toZFSet ξ.toZFSet ∈ F

/-- **κ⁺ of L[V]**: the least ordinal e for which no function in a level of V maps κ onto e. -/
noncomputable def succL (V : Set ZFSet.{u}) (κ : Ordinal.{u}) : Ordinal.{u} := sInf {e | ¬ HasMap V κ e}

/-- **Iterations exist** for each limit δ, along each linear order. K is κ as an element of L_δ[V]. -/
def LimitIterationsExist : Prop := ∀ (κ δ : Ordinal.{u}) (V : Set ZFSet.{u}), Order.IsSuccLimit δ → NormalFor V κ δ → ∀ K : (lev V δ).M, K.1 = κ.toZFSet →
  ∀ (W : Type u) [LinearOrder W], ∃ D : System (lev V δ) W, IsIteration K D

/-- **Two critical points κ ≤ κ', lengths from κ⁺ of L[V] and κ'⁺ of L[V'] on.** δ is any limit and δ' any ordinal with these bounds. κ and κ' are of the form ω^(ω^a), a > 0; each uncountable cardinal is. V is a normal measure on κ for L_δ[V],
δ ≥ κ⁺ of L[V], and V' is one on κ' for L_δ'[V'], δ' ≥ κ'⁺ of L[V']. D is an iteration of L_δ[V] along θ = (2^|κ'|)⁺. Then all structures of D are well-founded, and one of them is isomorphic to a
level L_d[U] such that κ goes to κ', U is a normal measure on κ' for this level, U and V' have the same elements among the sets that are in both levels, and the levels are the same up to the smaller one of
d and δ'. -/
def LimitTwoKappas : Prop := ∀ (κ κ' a a' δ δ' : Ordinal.{u}) (V V' : Set ZFSet.{u}) (θ : Cardinal.{u}), 0 < a → κ = ω ^ (ω ^ a) → 0 < a' → κ' = ω ^ (ω ^ a') → κ ≤ κ' →
  Order.IsSuccLimit δ → κ' < δ' → NormalFor V κ δ → NormalFor V' κ' δ' → succL V κ ≤ δ → succL V' κ' ≤ δ' → θ = Order.succ (2 ^ κ'.card) →
  ∀ K : (lev V δ).M, K.1 = κ.toZFSet → ∀ D : System (lev V δ) θ.ord.ToType, IsIteration K D →
    (∀ b, WellFounded (D.S b).E) ∧ ∃ (b : θ.ord.ToType) (d : Ordinal.{u}) (U : Set ZFSet.{u}), (∃ i : (D.S b).M → (lev U d).M, IsIso (S := D.S b) i ∧ (i (D.start b K)).1 = κ'.toZFSet) ∧
      NormalFor U κ' d ∧ (∀ y ∈ L U d, y ∈ L V' δ' → (y ∈ U ↔ y ∈ V')) ∧ ∀ e ≤ d, e ≤ δ' → L U e = L V' e

end LogicUnity.CrossRepo.PlainMeas
