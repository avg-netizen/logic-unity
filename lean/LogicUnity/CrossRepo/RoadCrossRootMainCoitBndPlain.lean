import LogicUnity.CrossRepo.RoadCrossRootMainCoitBndMain
import LogicUnity.CrossRepo.RoadCrossRootMainPlainMixProof

/-!
# From which length on small levels agree with a measure: plain statements

The definitions are those of `RoadCrossRootMainPlainMeas`, `RoadCrossRootMainPlainDis` and `RoadCrossRootMainPlainMix`. New: `MapsOnto V κ e`, a function in some L_β[V] maps κ onto the ordinal e, and `plusL V κ`, the least e for which there is no such function.
This is the ordinal κ⁺ of L[V]. V is a normal measure on κ for all sets and functions, μ = `plusL V κ`.

* `same_length`: two small levels of the same length that disagree. So κ and the length do not determine the measure.
* `disagree_below`: **for each e < μ, small levels of length > e that disagree with V, and two of them that disagree with each other.** `same_length_below`: with V itself at the same length.
* `agree_exact`: **V' is a normal measure on κ for L_d[V'], d ≥ μ. Then V' and V agree on the sets in L_d[V'] and L_d[V] iff κ⁺ of L[V'] is at most d.**
* `agree_own_plus`: if d and d' are at least κ⁺ of L[V] and of L[V'], then V and V' agree, for every uncountable cardinal κ, and the two κ⁺ are the same.
* `plusL_le`, `lt_plusL`: κ < μ ≤ κ⁺. Nothing is said on when μ = κ⁺. `disagree_remaining`: a V' of length d ≥ μ that disagrees with V has d < κ⁺ of L[V']. Whether there is such a V' with well-founded iterates is not decided here.
-/

namespace LogicUnity.CrossRepo.PlainMeas
open Set Ordinal Cardinal
open MainCoitPart (place place_onto)
open MainCoitPart.Rel (Lev)
open MainCoitPart.Sam (SmL fam)
open MainCoitPart.Mix (Bad)
open MainCoitPart.Bnd (OntoV Od plus)

set_option autoImplicit false

universe u

/-- A function in some L_β[V] maps κ (or a part of κ) onto the ordinal e. -/
def MapsOnto (V : Set ZFSet.{u}) (κ e : Ordinal.{u}) : Prop := ∃ β, ∃ F ∈ L V β, (∀ a y y', ZFSet.pair a y ∈ F → ZFSet.pair a y' ∈ F → y = y') ∧ ∀ ξ < e, ∃ α < κ, ZFSet.pair α.toZFSet ξ.toZFSet ∈ F

/-- **κ⁺ of L[V]**: the least ordinal that is not the image of κ under a function in L[V]. -/
noncomputable def plusL (V : Set ZFSet.{u}) (κ : Ordinal.{u}) : Ordinal.{u} := sInf {e | ¬ MapsOnto V κ e}

theorem plusL_eq (V : Set ZFSet.{u}) (κ : Ordinal.{u}) : plusL V κ = plus V κ := by
  refine congrArg sInf (Set.ext fun e => not_congr (exists_congr fun β => ?_))
  rw [L_eq]
  refine exists_congr fun F => and_congr_right fun _ => and_congr_right fun _ => ⟨?_, fun h ξ l => h _ ⟨ξ, l, rfl⟩⟩
  rintro h _ ⟨ξ, l, rfl⟩; exact h ξ l

/-- It is at most κ⁺. -/
theorem plusL_le (V : Set ZFSet.{u}) (κ : Ordinal.{u}) : plusL V κ ≤ (Order.succ κ.card).ord := by rw [plusL_eq]; exact MainCoitPart.Bnd.plus_le

section
variable {V : Set ZFSet.{u}} {κ : Ordinal.{u}} (h : NormalAll V κ)
include h

theorem closed_of : MainCoitPart.Closed κ := by
  obtain ⟨A, _, _, c, rfl⟩ := exists_place κ
  exact MainCoitPart.Bnd.fam_closed h.measure

theorem lt_plusL : κ < plusL V κ := by
  rw [plusL_eq]
  exact MainCoitPart.Bnd.kap_plus (MainCoitPart.Bnd.topd_of ((normal_iff V κ 1).mp (all_levels κ V h 1)) one_pos) (closed_of h)

/-- The levels of the measure itself are small levels, for κ < d < κ⁺, ω^d = d. -/
theorem self_small {d : Ordinal.{u}} (l : κ < d) (c : d.card ≤ κ.card) (e : ω ^ d = d) : SmallAt V κ d :=
  ⟨l, c, e, all_levels κ V h d, fun K hK W _ _ N j hN => level_iterates_wf κ d d V (eps_form e).1 (eps_form e).2 h K hK W N j hN⟩

/-- **Two small levels of the same length that disagree.** So κ and the length d do not determine the measure. -/
theorem same_length : ∃ (V' : Set ZFSet.{u}) (d : Ordinal.{u}) (y : ZFSet.{u}), SmallAt V κ d ∧ SmallAt V' κ d ∧ y ∈ L V d ∧ y ∈ L V' d ∧ y ∈ V' ∧ y ∉ V := by
  obtain ⟨V', d, y, k⟩ := disagree_with_measure κ V h
  exact ⟨V', d, y, self_small h k.small.lt k.small.card k.small.eps, k.small, k.mem', k.mem, k.large, k.not⟩

/-- **Below κ⁺ of L[V]**: for each e < μ there are small levels L_d[V'], L_d'[V''] of lengths > e that disagree with V, on y and on y', and y, which is in V', is in L_d'[V''] and not in V''. -/
theorem disagree_below {e : Ordinal.{u}} (l : e < plusL V κ) : ∃ V' d y V'' d' y', Differ κ V' d y V ∧ Differ κ V'' d' y' V ∧ e < d ∧ e < d' ∧ y ∈ L V'' d' ∧ y ∉ V'' := by
  obtain ⟨A, _, _, c, rfl⟩ := exists_place κ
  rw [plusL_eq, ← fam_measure h] at l
  obtain ⟨W, d, y, W', d', y', b, b', k, k', -, m, -, n⟩ := MainCoitPart.Bnd.two_below h.measure l
  exact ⟨W, d, y, W', d', y', differ_of h b, differ_of h b', k, k', by rw [L_eq]; exact m, n⟩

/-- **At the same length**: for each e < μ two small levels of one length d > e, that of V and another one, that disagree. -/
theorem same_length_below {e : Ordinal.{u}} (l : e < plusL V κ) : ∃ V' d y, e < d ∧ SmallAt V κ d ∧ SmallAt V' κ d ∧ y ∈ L V d ∧ y ∈ L V' d ∧ y ∈ V' ∧ y ∉ V := by
  obtain ⟨V', d, y, -, -, -, k, -, ed, -⟩ := disagree_below h l
  exact ⟨V', d, y, ed, self_small h k.small.lt k.small.card k.small.eps, k.small, k.mem', k.mem, k.large, k.not⟩

/-- **From κ⁺ of L[V] on.** V' is a normal measure on κ for L_d[V'], d ≥ μ. Then V' and V agree on the common sets iff κ⁺ of L[V'] is at most d. -/
theorem agree_exact {V' : Set ZFSet.{u}} {d : Ordinal.{u}} (l : plusL V κ ≤ d) (h' : NormalFor V' κ d) : (∀ y ∈ L V' d, y ∈ L V d → (y ∈ V' ↔ y ∈ V)) ↔ plusL V' κ ≤ d := by
  obtain ⟨A, _, _, c, rfl⟩ := exists_place κ
  have e := fam_measure h
  rw [plusL_eq] at l ⊢
  rw [L_eq, L_eq]
  have := MainCoitPart.Bnd.agree_iff h.measure (W := V') (d := d) ((normal_iff _ _ _).mp h') (by rw [e]; exact l)
  rw [e] at this; exact this

/-- **The remaining case**: V' of length d ≥ μ that disagrees with V has d < κ⁺ of L[V'] ≤ κ⁺. -/
theorem disagree_remaining {V' : Set ZFSet.{u}} {d : Ordinal.{u}} (l : plusL V κ ≤ d) (h' : NormalFor V' κ d) {y : ZFSet.{u}} (m : y ∈ L V' d) (m' : y ∈ L V d) (k : ¬ (y ∈ V' ↔ y ∈ V)) :
    d < plusL V' κ ∧ plusL V' κ ≤ (Order.succ κ.card).ord :=
  ⟨not_le.mp fun l' => k ((agree_exact h l h').mpr l' y m m'), plusL_le V' κ⟩

end

/-- **Each measure up to its own κ⁺.** κ is an uncountable cardinal, V and V' are normal measures on κ for L_d[V] and L_d'[V'], d is at least κ⁺ of L[V] and d' at least κ⁺ of L[V']. Then all levels of V and V' are the same, V and V' agree on them, and the two κ⁺ are the same. -/
theorem agree_own_plus {κ d d' : Ordinal.{u}} {V V' : Set ZFSet.{u}} (hκ : ω < κ) (card : κ.card.ord = κ) (l : plusL V κ ≤ d) (l' : plusL V' κ ≤ d') (h0 : 0 < d) (h0' : 0 < d') (h : NormalFor V κ d) (h' : NormalFor V' κ d') :
    (∀ a, L V a = L V' a ∧ ∀ y ∈ L V a, y ∈ V ↔ y ∈ V') ∧ plusL V κ = plusL V' κ := by
  have hc : MainCoitPart.Closed κ := by
    rw [← card]; exact MainCoitPart.closed_card (by rw [← Cardinal.ord_lt_ord, Cardinal.ord_aleph0, card]; exact hκ)
  rw [plusL_eq] at l l' ⊢
  rw [plusL_eq]
  obtain ⟨k, e⟩ := MainCoitPart.Bnd.same_plus hc ((normal_iff _ _ _).mp h) ((normal_iff _ _ _).mp h') l l' h0 h0'
  exact ⟨fun a => by rw [L_eq, L_eq]; exact k a, e⟩

end LogicUnity.CrossRepo.PlainMeas
