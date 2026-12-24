import LogicUnity.CrossRepo.RoadCrossRootMainPlainMeas

/-!
# One measure: small levels need not agree

Definitions and statements only, no proofs. The file uses `RoadCrossRootMainPlainMeas` (which imports only mathlib) and nothing else of the project. The statements are proved in
`RoadCrossRootMainPlainDisProof`.

Let V be a normal measure on κ for the sets and functions in L_d[V], and V' one on the same κ for L_d'[V']. Do V and V' agree on the sets that are in both levels?

* `AgreeFromPlus`: yes, if d and d' are at least κ⁺, the least cardinal above |κ|.
* `Disagree κ`: κ has two such levels with |d|, |d'| ≤ |κ|, both with well-founded iterates, and a set y in both levels with y ∈ V and y ∉ V'.
* `DisagreeAlmostAll`: if V₀ is a normal measure on κ₀ for all sets and functions, `Disagree ξ` holds for almost all ξ < κ₀ in the sense of V₀.
* `DisagreeSomewhere`: so it holds for some infinite ξ < κ₀.
* `DisagreeCountable`: and it holds for some countable ξ; then d and d' are countable too.

So the bound κ⁺ in `AgreeFromPlus` cannot be replaced by "|κ| ≤ |d|, |d'|", also not with well-founded iterates as an additional condition. Not treated: d < κ⁺ ≤ d'.
-/

namespace LogicUnity.CrossRepo.PlainMeas
open Cardinal Ordinal

set_option autoImplicit false

universe u

/-- **"Well-founded iterates"** means here: K is κ as an element of L_d[V]. For every well-order W, each iterated ultrapower N of (L_d[V], ∈, V) by its predicate V along W, with
the functions on κ in the structure itself, has a well-founded relation E. Only iterations along well-orders are meant, and in each step the image of V is used: there is one measure and
no choice. W is any well-order, not only a countable one. -/
def WfIterates (V : Set ZFSet.{u}) (κ d : Ordinal.{u}) : Prop :=
  ∀ K : (lev V d).M, K.1 = κ.toZFSet → ∀ (W : Type u) [LinearOrder W] [WellFoundedLT W] (N : Str.{u+1}) (j : (lev V d).M → N.M), IsIterate K W N j → WellFounded N.E

/-- L_d[V] is a small level at κ: κ < d, |d| ≤ |κ|, ω^d = d, V is a normal measure on κ for the sets and functions in L_d[V], and the iterates along well-orders are well-founded. -/
structure SmallAt (V : Set ZFSet.{u}) (κ d : Ordinal.{u}) : Prop where
  lt : κ < d
  card : d.card ≤ κ.card
  eps : ω ^ d = d
  normal : NormalFor V κ d
  wf : WfIterates V κ d

/-- **Two small levels at the same κ disagree**: some set y is in both levels, in V, and not in V'. (So y ⊆ κ.) -/
def Disagree (κ : Ordinal.{u}) : Prop := ∃ (V V' : Set ZFSet.{u}) (d d' : Ordinal.{u}) (y : ZFSet.{u}), SmallAt V κ d ∧ SmallAt V' κ d' ∧ y ∈ L V d ∧ y ∈ L V' d' ∧ y ∈ V ∧ y ∉ V'

/-- **From κ⁺ on there is agreement.** V and V' are normal measures on κ for L_d[V] and L_d'[V'], where d, d' ≥ κ⁺. Then they agree on all sets in both levels. No condition on iterates. -/
def AgreeFromPlus : Prop := ∀ (κ d d' : Ordinal.{u}) (V V' : Set ZFSet.{u}), (Order.succ κ.card).ord ≤ d → (Order.succ κ.card).ord ≤ d' → NormalFor V κ d → NormalFor V' κ d' →
  ∀ y, y ∈ L V d → y ∈ L V' d' → (y ∈ V ↔ y ∈ V')

/-- **Below κ⁺ there is disagreement, at almost all ξ.** V₀ is a normal measure on κ₀ for all sets and functions. Then the set of the infinite ξ < κ₀ with `Disagree ξ` is in V₀. -/
def DisagreeAlmostAll : Prop := ∀ (κ₀ : Ordinal.{u}) (V₀ : Set ZFSet.{u}), NormalAll V₀ κ₀ → cut κ₀ (fun ξ => ω ≤ ξ ∧ Disagree ξ) ∈ V₀

/-- In particular at some infinite ξ < κ₀. -/
def DisagreeSomewhere : Prop := ∀ (κ₀ : Ordinal.{u}) (V₀ : Set ZFSet.{u}), NormalAll V₀ κ₀ → ∃ ξ < κ₀, ω ≤ ξ ∧ Disagree ξ

/-- **And at some countable ξ.** Both levels are then countable, because |d|, |d'| ≤ |ξ|. The assumption is the same: some κ₀ has a normal measure for all sets and functions. -/
def DisagreeCountable : Prop := (∃ (κ₀ : Ordinal.{u}) (V₀ : Set ZFSet.{u}), NormalAll V₀ κ₀) → ∃ ξ : Ordinal.{u}, ω ≤ ξ ∧ ξ.card ≤ ℵ₀ ∧ Disagree ξ

end LogicUnity.CrossRepo.PlainMeas
