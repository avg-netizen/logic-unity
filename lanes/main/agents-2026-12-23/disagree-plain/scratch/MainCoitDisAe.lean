import LogicUnity.CrossRepo.RoadCrossRootMainCoitDisLev

/-!
# Almost all ξ < κ are closed

U is a normal measure on all subsets of κ. `fam_inacc`: κ is a strongly inaccessible cardinal. `closure_ae`: **for almost all ξ < κ the elements of rank < κ that are definable in L_e[V] from κ, p and elements of rank < ξ have rank < ξ**; and ξ is a limit, ξ ≥ ω.
-/

namespace LogicUnity.CrossRepo.MainCoitPart
open Set Ordinal FirstOrder Cardinal
open SubtleOmega (NormalMeasure)
open Rel Str Cert Stg
open Tru (lz lz_mem mem_lz goo_lz Goo gc nu ev vt Pg pair_iff Full)
open Sam (Sp dfS_sub fam place_iso sp_elm sp_card)

set_option autoImplicit false
set_option linter.unusedSectionVars false

universe u v w

local postfix:max "↟" => Fin.castSucc

namespace Dis

section Ae
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω] (U : NormalMeasure Ω)

/-- **κ is strongly inaccessible.** -/
theorem fam_inacc (U : NormalMeasure Ω) : ∃ θ : Cardinal.{u}, θ.IsInaccessible ∧ θ.ord = typeLT Ω := by
  obtain ⟨θ, r, hθ, eθ⟩ := fam_card U
  refine ⟨θ, isInaccessible_def.mpr ⟨hθ, r, ⟨(aleph0_pos.trans hθ).ne', fun x hx => not_le.mp fun no => ?_⟩⟩, eθ⟩
  obtain ⟨a, ha⟩ := place_onto (A := Ω) (o := x.ord) (by rw [← eθ]; exact Cardinal.ord_lt_ord.mpr hx)
  have cS : #(Set.Iio a) = x := by
    have : #(Iio a) = (place a).card := card_place a
    rw [this, ha, Cardinal.card_ord]
  have cΩ : #Ω = θ := by rw [← Ordinal.card_type (· < · : Ω → Ω → Prop), ← eθ, Cardinal.card_ord]
  have i : #Ω ≤ #(Set (Iio a)) := by rw [Cardinal.mk_set, cS, cΩ]; exact no
  obtain ⟨h⟩ := Cardinal.le_def _ _ |>.mp i
  have ch (y : Iio a) : ∃ b : Prop, {x | y ∈ h x ↔ b} ∈ U.U := by
    by_cases k : {x | y ∈ h x} ∈ U.U
    · exact ⟨True, by simpa using k⟩
    · exact ⟨False, Filter.mem_of_superset (Ultrafilter.compl_mem_iff_notMem.mpr k) fun x hx => iff_of_false hx id⟩
  choose b hb using ch
  have D := U.diag (fun y => {x | ∀ k : y < a, ⟨y, k⟩ ∈ h x ↔ b ⟨y, k⟩}) fun y => by
    by_cases k : y < a
    · exact Filter.mem_of_superset (hb ⟨y, k⟩) fun x hx _ => hx
    · exact Filter.mem_of_superset Filter.univ_mem fun x _ k' => absurd k' k
  have D' := Filter.inter_mem D (U.tail a)
  obtain ⟨x1, h1, -⟩ := U.above D' a
  obtain ⟨x2, h2, l⟩ := U.above D' x1
  refine l.ne (h.injective ?_)
  ext y
  exact (h1.1 y.1 (lt_trans y.2 h1.2) y.2).trans (h2.1 y.1 (lt_trans y.2 h2.2) y.2).symm

theorem gs_card (V : Set ZFSet.{u}) (κ e : Ordinal.{u}) (p : ZFSet.{u}) (ξ : Ordinal.{u}) : max ℵ₀ #(Gs V κ e p ξ) ≤ max ℵ₀ (Cardinal.lift.{u+1} (preBeth ξ)) := by
  refine max_le (le_max_left _ _) ?_
  let S : Set ZFSet.{u} := {κ.toZFSet, p} ∪ ((ZFSet.vonNeumann ξ : ZFSet.{u}) : Set ZFSet.{u})
  have h1 : #(Gs V κ e p ξ) ≤ #S := Cardinal.mk_le_of_injective (f := fun y => (⟨y.1.1, by
    rcases y.2 with h | h | h
    · exact .inl (.inl h)
    · exact .inl (.inr h)
    · exact .inr (ZFSet.mem_vonNeumann.mpr h)⟩ : S)) fun y y' h => Subtype.ext (Subtype.ext (congrArg (fun z : S => z.1) h))
  refine h1.trans ((Cardinal.mk_union_le _ _).trans ((Cardinal.add_le_max _ _).trans (max_le (max_le ?_ ?_) (le_max_left _ _))))
  · exact (Set.Countable.le_aleph0 (Set.toFinite _).countable).trans (le_max_left _ _)
  · refine le_trans ?_ (le_max_right _ _)
    rw [← ZFSet.card_vonNeumann]
    exact (ZFSet.cardinalMk_coe_sort (x := ZFSet.vonNeumann ξ)).le

/-- **Almost all ξ are closed.** -/
theorem closure_ae (V : Set ZFSet.{u}) (e : Ordinal.{u}) (p : ZFSet.{u}) :
    {x : Ω | ω ≤ place x ∧ Order.IsSuccLimit (place x) ∧ ∀ y ∈ Sp (Gs V (typeLT Ω) e p (place x)), y.rank < typeLT Ω → y.rank < place x} ∈ U.U := by
  obtain ⟨θ, I, eθ⟩ := fam_inacc U
  obtain ⟨hθ, r, -⟩ := isInaccessible_def.mp I
  have L : Order.IsSuccLimit (typeLT Ω) := by rw [← eθ]; exact isSuccLimit_ord hθ.le
  have on {o : Ordinal.{u}} (h : o < typeLT Ω) : ∃ x : Ω, place x = o := place_onto h
  have lt (x : Ω) : place x < typeLT Ω := typein_lt_type _ x
  have bd (x : Ω) : ∃ y : Ω, ∀ z ∈ Sp (Gs V (typeLT Ω) e p (place x)), z.rank < typeLT Ω → z.rank < place y := by
    let S := {a : Ordinal.{u} | a < typeLT Ω ∧ ∃ z ∈ Sp (Gs V (typeLT Ω) e p (place x)), z.rank = a}
    have h1 : #S ≤ max ℵ₀ (Cardinal.lift.{u+1} (preBeth (place x))) := by
      choose z hz ez using fun a : S => a.2.2
      exact (Cardinal.mk_le_of_injective (f := fun a : S => (⟨z a, hz a⟩ : Sp (Gs V (typeLT Ω) e p (place x)))) fun a b e9 => Subtype.ext ((ez a).symm.trans ((congrArg (fun y : Sp (Gs V (typeLT Ω) e p (place x)) => y.1.rank) e9).trans (ez b)))).trans
        ((sp_card _).trans (gs_card _ _ _ _ _))
    have h2 : max ℵ₀ (Cardinal.lift.{u+1} (preBeth (place x))) < Cardinal.lift.{u+1} θ := by
      refine max_lt (Cardinal.aleph0_lt_lift.mpr hθ) (Cardinal.lift_lt.mpr ?_)
      rw [← I.preBeth_ord, preBeth_lt_preBeth, eθ]; exact lt x
    have sm : Small.{u} S := small_subset (s := Iio (typeLT Ω)) (t := S) fun a h => h.1
    have h3 : ⨆ a : S, a.1 < typeLT Ω := by
      refine Ordinal.lift_iSup_lt_of_lt_cof ?_ fun a => a.2.1
      rw [← eθ, Cardinal.lift_id'.{u, u+1}, Cardinal.lift_ord, (Cardinal.IsRegular.lift r).cof_ord]
      exact h1.trans_lt h2
    obtain ⟨y, hy⟩ := on (L.succ_lt h3)
    refine ⟨y, fun z hz k => ?_⟩
    rw [hy]
    exact Order.lt_succ_of_le (le_ciSup (f := fun a : S => a.1) (Ordinal.bddAbove_of_small) ⟨_, k, z, hz, rfl⟩)
  choose f hf using bd
  obtain ⟨o, ho⟩ := on (show ω < typeLT Ω by rw [← eθ, ← Cardinal.ord_aleph0]; exact Cardinal.ord_lt_ord.mpr hθ)
  choose s hs using fun x : Ω => on (L.succ_lt (lt x))
  filter_upwards [U.tail o, U.diag (fun a => Ioi (f a)) fun a => U.tail _, U.diag (fun a => Ioi (s a)) fun a => U.tail _] with x h1 h2 h3
  have ox : ω < place x := ho ▸ place_lt.mpr h1
  have up {a : Ordinal.{u}} (ha : a < place x) : ∃ b : Ω, b < x ∧ place b = Order.succ a := by
    obtain ⟨b, rfl⟩ := on (ha.trans (lt x))
    exact ⟨s b, h3 b (place_lt.mp ha), hs b⟩
  have Lx : Order.IsSuccLimit (place x) := ⟨not_isMin_iff.mpr ⟨_, ox⟩, Order.isSuccPrelimit_iff_succ_lt.mpr fun a ha => by
    obtain ⟨b, hb, e⟩ := up ha; rw [← e]; exact place_lt.mpr hb⟩
  refine ⟨ox.le, Lx, fun z ⟨m, q, hq, k⟩ hz => ?_⟩
  have h4 (i) : ∃ b < place x, q i ∈ Gs V (typeLT Ω) e p b := by
    rcases hq i with h | h | h
    · exact ⟨0, pos_of_gt ox, .inl h⟩
    · exact ⟨0, pos_of_gt ox, .inr (.inl h)⟩
    · exact ⟨_, Lx.succ_lt h, .inr (.inr (Order.lt_succ _))⟩
  choose b hb hb' using h4
  have h5 : Finset.univ.sup b < place x := (Finset.sup_lt_iff (pos_of_gt ox)).mpr fun i _ => hb i
  obtain ⟨w, hw⟩ := on (h5.trans (lt x))
  refine (hf w z ⟨m, q, fun i => ?_, k⟩ hz).trans (place_lt.mpr (h2 w (place_lt.mp (hw.trans_lt h5))))
  have l : b i ≤ place w := (Finset.le_sup (Finset.mem_univ i)).trans hw.ge
  exact (hb' i).imp id (Or.imp id fun h => h.trans_le l)

end Ae

end Dis
end LogicUnity.CrossRepo.MainCoitPart
