import LogicUnity.CrossRepo.RoadCrossRootMainPlainLal
import LogicUnity.CrossRepo.RoadCrossRootMainPlainMix

/-!
# One measure: the form of κ, and short levels, as statements from the same plain definitions

Continues `RoadCrossRootMainPlainLal`; statements only, no new notion and no proofs. The statements are proved in `RoadCrossRootMainPlainClaProof`.

* `KappaForm`: if V is a normal measure on κ for L_δ[V], δ > κ a limit, then κ = ω^(ω^a) for some a > 0. δ = κ + ω is enough.
* `KappaFormPlus`: the same if κ is infinite and δ ≥ κ⁺ of L[V], δ any ordinal.
* `TwoKappas`: `LimitTwoKappas` without any hypothesis on the form of κ and κ', and without κ' < δ'.
* `ShortSameKappa`: a short first level against a long second one **fails** for κ = κ'.
* `ShortToMeasure`: it holds if κ' has a normal measure on all its subsets and κ < δ < κ'; δ is any limit.
* `LargePart`: V is a normal measure on all subsets of κ. A part X of L_δ[V] with witnesses, for which X ∩ κ is in V, collapses to a level L_d[V] of the same V, also if some ordinals below κ are not in X.
-/

namespace LogicUnity.CrossRepo.PlainMeas
open Cardinal Ordinal

set_option autoImplicit false

universe u

/-- **The form of κ.** δ > κ is any limit, and V is a normal measure on κ for L_δ[V]. Then κ = ω^(ω^a) with a > 0. So κ > ω, and κ is closed under addition and multiplication. -/
def KappaForm : Prop := ∀ (κ δ : Ordinal.{u}) (V : Set ZFSet.{u}), Order.IsSuccLimit δ → κ < δ → NormalFor V κ δ → ∃ a : Ordinal.{u}, 0 < a ∧ κ = ω ^ (ω ^ a)

/-- **The form of κ**, for infinite κ and any length δ ≥ κ⁺ of L[V]. -/
def KappaFormPlus : Prop := ∀ (κ δ : Ordinal.{u}) (V : Set ZFSet.{u}), ω ≤ κ → succL V κ ≤ δ → NormalFor V κ δ → ∃ a : Ordinal.{u}, 0 < a ∧ κ = ω ^ (ω ^ a)

/-- **Two critical points κ ≤ κ', lengths from κ⁺ of L[V] and κ'⁺ of L[V'] on**, for any ordinals κ ≤ κ'. V is a normal measure on κ for L_δ[V], δ a limit, δ > κ (as K exists) and δ ≥ κ⁺ of L[V];
V' is one on κ' for L_δ'[V'], δ' ≥ κ'⁺ of L[V']. D is an iteration of L_δ[V] along θ = (2^|κ'|)⁺. The conclusion is that of `LimitTwoKappas`. -/
def TwoKappas : Prop := ∀ (κ κ' δ δ' : Ordinal.{u}) (V V' : Set ZFSet.{u}) (θ : Cardinal.{u}), κ ≤ κ' →
  Order.IsSuccLimit δ → NormalFor V κ δ → NormalFor V' κ' δ' → succL V κ ≤ δ → succL V' κ' ≤ δ' → θ = Order.succ (2 ^ κ'.card) →
  ∀ K : (lev V δ).M, K.1 = κ.toZFSet → ∀ D : System (lev V δ) θ.ord.ToType, IsIteration K D →
    (∀ b, WellFounded (D.S b).E) ∧ ∃ (b : θ.ord.ToType) (d : Ordinal.{u}) (U : Set ZFSet.{u}), (∃ i : (D.S b).M → (lev U d).M, IsIso (S := D.S b) i ∧ (i (D.start b K)).1 = κ'.toZFSet) ∧
      NormalFor U κ' d ∧ (∀ y ∈ L U d, y ∈ L V' δ' → (y ∈ U ↔ y ∈ V')) ∧ ∀ e ≤ d, e ≤ δ' → L U e = L V' e

/-- **A short first level against a long second one, κ = κ': no stage fits.** V is a normal measure on κ for all sets and functions, so L_δ'[V] is as long as one likes. Then there is a small level L_d[V'] at κ
(|d| ≤ |κ|, all iterates along well-orders are well-founded), such that each stage of each iteration of it in which κ goes to κ, written as a level L_e[U], disagrees with V: some y ∈ L_e[U] ∩ L_d[V] is in U and not in V. -/
def ShortSameKappa : Prop := ∀ (κ : Ordinal.{u}) (V : Set ZFSet.{u}), NormalAll V κ → ∃ (V' : Set ZFSet.{u}) (d : Ordinal.{u}), SmallAt V' κ d ∧
  ∀ K : (lev V' d).M, K.1 = κ.toZFSet → ∀ (W : Type u) [LinearOrder W] [WellFoundedLT W] (D : System (lev V' d) W), IsIteration K D →
    ∀ (b : W) (e : Ordinal.{u}) (U : Set ZFSet.{u}) (i : (D.S b).M → (lev U e).M), IsIso (S := D.S b) i → (i (D.start b K)).1 = κ.toZFSet → ∃ y ∈ L U e, y ∈ L V d ∧ y ∈ U ∧ y ∉ V

/-- **A short first level against a long second one, δ < κ'.** κ' is an uncountable regular cardinal θ that has a normal measure V₀ on all its subsets. V' is a normal measure on θ for L_δ'[V'], where δ' ≥ θ⁺ of L[V'].
V is a normal measure on κ for L_δ[V], where δ < θ is any limit, for example κ + ω. If the iterate N of L_δ[V] of length θ is well-founded, it is a level L_e[V'], with the same V', and κ goes to θ. -/
def ShortToMeasure : Prop := ∀ (κ δ δ' : Ordinal.{u}) (V V' : Set ZFSet.{u}) (θ : Cardinal.{u}), (∃ V₀ : Set ZFSet.{u}, NormalAll V₀ θ.ord) → NormalFor V' θ.ord δ' → succL V' θ.ord ≤ δ' →
  θ.IsRegular → ℵ₀ < θ → Order.IsSuccLimit δ → NormalFor V κ δ → δ < θ.ord →
  ∀ K : (lev V δ).M, K.1 = κ.toZFSet → ∀ (N : Str.{u+1}) (j : (lev V δ).M → N.M), IsIterate K θ.ord.ToType N j → WellFounded N.E →
    ∃ e : Ordinal.{u}, Order.IsSuccLimit e ∧ δ ≤ e ∧ θ.ord < e ∧ NormalFor V' θ.ord e ∧ ∃ i : N.M → (lev V' e).M, IsIso i ∧ (i (j K)).1 = θ.ord.toZFSet

/-- **A collapse with κ' = κ.** V is a normal measure on κ for all sets and functions, δ > κ any limit, and X ⊆ L_δ[V] has witnesses for all bounded formulas. The set of the ordinals ξ < κ with ξ ∈ X is in V; κ ⊆ X
is not assumed. Then (X, ∈, V) is isomorphic to a level L_d[V] with the same V, κ < d ≤ δ, d a limit, and κ goes to κ. -/
def LargePart : Prop := ∀ (κ δ : Ordinal.{u}) (V X : Set ZFSet.{u}), NormalAll V κ → Order.IsSuccLimit δ → κ < δ → X ⊆ L V δ → (∀ (n : ℕ) (φ : Fml (n+1)), Bounded φ → HasWitnesses V δ X φ) →
  cut κ (fun ξ => ξ.toZFSet ∈ X) ∈ V → ∃ (hκ : κ.toZFSet ∈ X) (d : Ordinal.{u}), κ < d ∧ d ≤ δ ∧ Order.IsSuccLimit d ∧ ∃ i : (on X V).M → (lev V d).M, IsIso i ∧ (i ⟨κ.toZFSet, hκ⟩).1 = κ.toZFSet

end LogicUnity.CrossRepo.PlainMeas
