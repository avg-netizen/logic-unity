import LogicUnity.CrossRepo.RoadCrossRootMainPlainMore

/-!
# One measure: iterates of L_δ[V] for every limit δ, as statements from the same plain definitions

Continues `RoadCrossRootMainPlainMeas` and `RoadCrossRootMainPlainMore`; definitions and statements only, no proofs. One new notion: `IsClub θ C` (C is closed and unbounded in θ).
The statements are proved in `RoadCrossRootMainPlainAleProof`. δ is any limit ordinal above κ, for example κ + ω; `Order.IsSuccLimit δ` means that δ is a limit and not 0. Functions are taken from L_δ[V].
Well-foundedness of the iterate is a hypothesis wherever it is used.

* `LimitIteratesExist`, `LimitIteratesWellFounded`: iterates of L_δ[V] exist; if V is normal for all sets and functions, they are well-founded.
* `LimitUltrapowerLevel`: a well-founded iterate of L_δ[V] is a level L_δ'[V']. `ClosedUltrapowerLevel`: the form δ = ω^(ω^a) is kept.
* `LimitUltrapowerTheta`, `LimitCompareTheta`: the iterate of length θ, and comparison.
* `LimitAgreeClub`: the measures of two iterations agree at the stages in a closed unbounded set.
* `SuccNoUltrapower`: if δ is a successor, L_δ[V] has no ultrapower with functions in L_δ[V].
-/

namespace LogicUnity.CrossRepo.PlainMeas
open Cardinal Ordinal

set_option autoImplicit false

universe u v w

/-- **Iterates exist** for each limit δ > κ, along each linear order. K is κ as an element of L_δ[V]. -/
def LimitIteratesExist : Prop := ∀ (κ δ : Ordinal.{u}) (V : Set ZFSet.{u}), Order.IsSuccLimit δ → κ < δ → NormalFor V κ δ →
  ∃ K : (lev V δ).M, K.1 = κ.toZFSet ∧ ∀ (W : Type u) [LinearOrder W], ∃ N j, IsIterate K W N j

/-- **If V is a normal measure on κ for all sets and functions, the iterates of L_δ[V] along well-orders are well-founded**, for each limit δ. -/
def LimitIteratesWellFounded : Prop := ∀ (κ δ : Ordinal.{u}) (V : Set ZFSet.{u}), Order.IsSuccLimit δ → NormalAll V κ →
  ∀ K : (lev V δ).M, K.1 = κ.toZFSet → ∀ (W : Type u) [LinearOrder W] [WellFoundedLT W] (N : Str.{u+1}) (j : (lev V δ).M → N.M), IsIterate K W N j → WellFounded N.E

/-- **A well-founded iterate is a level**, for each limit δ. V is a normal measure on κ for L_δ[V], and N is a well-founded iterate of L_δ[V] along a well-order, with the map j. Then N is
isomorphic to L_δ'[V'] for a limit δ' ≥ δ and a normal measure V' on some κ' for this level, and κ goes to κ'. If δ = κ + ω, then δ' = κ' + ω. -/
def LimitUltrapowerLevel : Prop := ∀ (κ δ : Ordinal.{u}) (V : Set ZFSet.{u}), Order.IsSuccLimit δ → NormalFor V κ δ →
  ∀ K : (lev V δ).M, K.1 = κ.toZFSet → ∀ (W : Type u) [LinearOrder W] [WellFoundedLT W] (N : Str.{u+1}) (j : (lev V δ).M → N.M), IsIterate K W N j → WellFounded N.E →
    ∃ (κ' δ' : Ordinal.{u}) (V' : Set ZFSet.{u}), Order.IsSuccLimit δ' ∧ δ ≤ δ' ∧ κ' < δ' ∧ NormalFor V' κ' δ' ∧ (δ = κ + ω → δ' = κ' + ω) ∧
      ∃ i : N.M → (lev V' δ').M, IsIso i ∧ (i (j K)).1 = κ'.toZFSet

/-- **The form δ = ω^(ω^a), a > 0, is kept.** These are the δ > ω that are closed under multiplication.
`UltrapowerLevel` says more for limits a: a' is a limit too, and κ goes to κ'. -/
def ClosedUltrapowerLevel : Prop := ∀ (κ a δ : Ordinal.{u}) (V : Set ZFSet.{u}), 0 < a → δ = ω ^ (ω ^ a) → NormalFor V κ δ →
  ∀ K : (lev V δ).M, K.1 = κ.toZFSet → ∀ (W : Type u) [LinearOrder W] [WellFoundedLT W] (N : Str.{u+1}) (j : (lev V δ).M → N.M), IsIterate K W N j → WellFounded N.E →
    ∃ (κ' a' δ' : Ordinal.{u}) (V' : Set ZFSet.{u}), 0 < a' ∧ δ' = ω ^ (ω ^ a') ∧ δ ≤ δ' ∧ κ' < δ' ∧ NormalFor V' κ' δ' ∧ ∃ i : N.M → (lev V' δ').M, IsIso i

/-- **The iterate of length θ**, for a limit δ and a regular uncountable cardinal θ > δ: if it is well-founded, it is L_δ'[C] where C = `clubSets θ` does not depend on κ, δ and V. C is a normal
measure on θ for this level, and κ goes to θ. If δ = κ + ω, then δ' = θ + ω. -/
def LimitUltrapowerTheta : Prop := ∀ (κ δ : Ordinal.{u}) (V : Set ZFSet.{u}) (θ : Cardinal.{u}), Order.IsSuccLimit δ → NormalFor V κ δ → θ.IsRegular → ℵ₀ < θ → δ < θ.ord →
  ∀ K : (lev V δ).M, K.1 = κ.toZFSet → ∀ (N : Str.{u+1}) (j : (lev V δ).M → N.M), IsIterate K θ.ord.ToType N j → WellFounded N.E →
    ∃ δ' : Ordinal.{u}, Order.IsSuccLimit δ' ∧ δ ≤ δ' ∧ θ.ord < δ' ∧ NormalFor (clubSets θ) θ.ord δ' ∧ (δ = κ + ω → δ' = θ.ord + ω) ∧
      ∃ i : N.M → (lev (clubSets θ) δ').M, IsIso i ∧ (i (j K)).1 = θ.ord.toZFSet

/-- **Comparison** for two levels at limits δ, δ' below a regular uncountable cardinal θ: if the iterates N, N' of length θ are well-founded, then one of them is isomorphic to an initial
part of the other. -/
def LimitCompareTheta : Prop := ∀ (κ κ' δ δ' : Ordinal.{u}) (V V' : Set ZFSet.{u}) (θ : Cardinal.{u}), Order.IsSuccLimit δ → Order.IsSuccLimit δ' →
  θ.IsRegular → ℵ₀ < θ → δ < θ.ord → δ' < θ.ord → NormalFor V κ δ → NormalFor V' κ' δ' →
  ∀ (K : (lev V δ).M) (K' : (lev V' δ').M), K.1 = κ.toZFSet → K'.1 = κ'.toZFSet →
  ∀ (N N' : Str.{u+1}) (j : (lev V δ).M → N.M) (j' : (lev V' δ').M → N'.M), IsIterate K θ.ord.ToType N j → IsIterate K' θ.ord.ToType N' j' →
    WellFounded N.E → WellFounded N'.E → (∃ i : N.M → N'.M, Initial i) ∨ ∃ i : N'.M → N.M, Initial i

/-- C is a closed unbounded subset of θ. -/
def IsClub (θ : Cardinal.{u}) (C : Set Ordinal.{u}) : Prop := (∀ ξ ∈ C, ξ < θ.ord) ∧ (∀ α < θ.ord, ∃ ξ ∈ C, α < ξ) ∧ ∀ ζ < θ.ord, ζ ≠ 0 → (∀ α < ζ, ∃ ξ ∈ C, α < ξ ∧ ξ < ζ) → ζ ∈ C

/-- **The measures of two iterations agree at the stages in a closed unbounded set.** V and V' are normal measures on κ and κ' for L_δ[V] and L_δ'[V'], with limits δ, δ' below a regular uncountable
cardinal θ. D and D' are iterations of these levels along θ, and all their structures are well-founded. Then there is a closed unbounded set C ⊆ θ with this property. Let α ∈ C, and let a be the
element of the well-order θ with α elements below it. Then D_a and D'_a are isomorphic to levels L_d[U] and L_d'[U'], κ and κ' both go to α, U and U' are normal measures on α for these levels, they
have the same elements among the sets that are in both levels, and the levels are the same up to the smaller one of d, d'. -/
def LimitAgreeClub : Prop := ∀ (κ κ' δ δ' : Ordinal.{u}) (V V' : Set ZFSet.{u}) (θ : Cardinal.{u}), Order.IsSuccLimit δ → Order.IsSuccLimit δ' →
  θ.IsRegular → ℵ₀ < θ → δ < θ.ord → δ' < θ.ord → NormalFor V κ δ → NormalFor V' κ' δ' →
  ∀ (K : (lev V δ).M) (K' : (lev V' δ').M), K.1 = κ.toZFSet → K'.1 = κ'.toZFSet →
  ∀ (D : System (lev V δ) θ.ord.ToType) (D' : System (lev V' δ') θ.ord.ToType), IsIteration K D → IsIteration K' D' →
    (∀ a, WellFounded (D.S a).E) → (∀ a, WellFounded (D'.S a).E) →
    ∃ C, IsClub θ C ∧ ∀ α ∈ C, ∀ a : θ.ord.ToType, typein (α := θ.ord.ToType) (· < ·) a = α → ∃ (d d' : Ordinal.{u}) (U U' : Set ZFSet.{u}),
      (∃ i : (D.S a).M → (lev U d).M, IsIso (S := D.S a) i ∧ (i (D.start a K)).1 = α.toZFSet) ∧ (∃ i : (D'.S a).M → (lev U' d').M, IsIso (S := D'.S a) i ∧ (i (D'.start a K')).1 = α.toZFSet) ∧
        NormalFor U α d ∧ NormalFor U' α d' ∧ (∀ y ∈ L U d, y ∈ L U' d' → (y ∈ U ↔ y ∈ U')) ∧ ∀ e ≤ d, e ≤ d' → L U e = L U' e

/-- **Why δ is a limit.** If δ is a successor and 0 < κ < δ, then no structure is the ultrapower of L_δ[V] with functions in L_δ[V], for any V: the constant function on κ with the value d,
where δ = d + 1, is not in L_δ[V]. -/
def SuccNoUltrapower : Prop := ∀ (κ d : Ordinal.{u}) (V : Set ZFSet.{u}), 0 < κ → ∀ K : (lev V (Order.succ d)).M, K.1 = κ.toZFSet →
  ∀ (T : Str.{u+1}) (j ev : (lev V (Order.succ d)).M → T.M) (k : T.M), ¬ IsUltrapower (lev V (Order.succ d)) K T j ev k

end LogicUnity.CrossRepo.PlainMeas
