import LogicUnity.CrossRepo.RoadCrossRootMainCoitKapSmall
import LogicUnity.CrossRepo.RoadCrossRootMainCoitElemRefl

/-!
# Subsets of a level appear before the next cardinal

V is a family of subsets of κ, nothing else is needed (no measure, no normality). β is an infinite ordinal, κ ≤ β.

`small_ord`: **each subset of β in some L_E[V] is in L_{|β|⁺}[V].** `small_part`: the same for subsets of L_β[V]. `small_kap`: for β = κ, an index
below κ⁺ is found. `small_count`: at most |β|⁺ subsets of L_β[V] lie in the levels, for all levels together.

`Acc V δ`: each part of L_b[V], b < δ, that is definable over L_δ[V] is an element of L_δ[V]. `acc_card`: this holds for all cardinals δ > κ, regular or
singular.
-/

namespace LogicUnity.CrossRepo.MainCoitPart
open Set Ordinal FirstOrder Cardinal
open Rel Str

set_option autoImplicit false
set_option linter.unusedSectionVars false

universe u v w

namespace Stg

variable {V : Set ZFSet.{u}} {κ : Ordinal.{u}} (hV : ∀ x ∈ V, x ⊆ κ.toZFSet)
include hV

/-- **Subsets of an ordinal β ≥ κ** appear before the next cardinal. -/
theorem small_ord {β : Ordinal.{u}} (inf : ω ≤ β) (κβ : κ ≤ β) {E : Ordinal.{u}} {y : ZFSet.{u}} (hy : y ∈ Lev V E) (sub : y ⊆ β.toZFSet) :
    y ∈ Lev V (Order.succ β.card).ord := by
  have h0 : ℵ₀ ≤ β.card := by simpa using Ordinal.card_le_card inf
  let ν := Order.succ (max (max E.card β.card) ℵ₀)
  have hν : Ample ν.ord := ample_card ((le_max_right _ _).trans_lt (Order.lt_succ _))
  have E1 : E < ν.ord := lt_ord.mpr (((le_max_left _ _).trans (le_max_left _ _)).trans_lt (Order.lt_succ _))
  have B1 : β < ν.ord := lt_ord.mpr (((le_max_right _ _).trans (le_max_left _ _)).trans_lt (Order.lt_succ _))
  rw [← lev_low hV] at hy
  obtain ⟨b, hb, eb⟩ := number (N := low κ V) hν E1 hy
  have tE : typeLT ν.ord.ToType = ν.ord := Ordinal.type_toType _
  obtain ⟨c, hc⟩ := place_onto (A := ν.ord.ToType) (B1.trans_eq tE.symm)
  obtain ⟨a, rfl⟩ := place_onto (A := ν.ord.ToType) (hb.trans_eq tE.symm)
  have l : Loc (place c) (low κ V) := fun X Y h => low_loc κ V X Y fun o ho => h o (ho.trans_le (κβ.trans_eq hc.symm))
  have h1 : ℵ₀ ≤ #(Iio c) := by rw [card_place, hc]; exact h0
  obtain ⟨o, ho, k⟩ := small_number c h1 l a
  rw [card_place, hc] at ho
  rw [hc] at k
  obtain ⟨b', -, s, m⟩ := (same_sets (N := low κ V) (ample_card (h0.trans_lt (Order.lt_succ _))) (T (low κ V) o)).mp ⟨o, ho, rfl⟩
  obtain ⟨y', hy', ky⟩ := lev_part (κ := β) m fun w hw => by obtain ⟨a, -, -, e⟩ := Rel.mem_os.mp hw; exact ⟨a, e⟩
  have : y = y' := by
    ext w
    rw [ky]
    constructor
    · intro hw
      have h2 := sub hw
      obtain ⟨x, hx, rfl⟩ := Ordinal.mem_toZFSet_iff.mp h2
      have := (k x hx).mpr (by rw [eb]; exact hw)
      exact ⟨Rel.ord_os.mpr ⟨s this, this⟩, h2⟩
    · rintro ⟨h1, h2⟩
      obtain ⟨x, h3, h4, rfl⟩ := Rel.mem_os.mp h1
      have := (k x (Ordinal.toZFSet_mem_toZFSet_iff.mp h2)).mp h4
      rw [eb] at this; exact this
  rw [this, ← lev_low hV]; exact hy'

/-- **For β = κ**: the index is below κ⁺. -/
theorem small_kap (inf : ω ≤ κ) {E : Ordinal.{u}} {y : ZFSet.{u}} (hy : y ∈ Lev V E) (sub : y ⊆ κ.toZFSet) :
    ∃ d < (Order.succ κ.card).ord, y ∈ Lev V d := by
  have h0 : ℵ₀ ≤ κ.card := by simpa using Ordinal.card_le_card inf
  exact lev_lt (isSuccLimit_ord (h0.trans (Order.le_succ _))) (small_ord hV inf le_rfl hy sub)

/-- **Subsets of the level L_β[V]**, κ ≤ β, appear before the next cardinal. -/
theorem small_part {β : Ordinal.{u}} (inf : ω ≤ β) (κβ : κ ≤ β) {E : Ordinal.{u}} {y : ZFSet.{u}} (hy : y ∈ Lev V E) (sub : ∀ z ∈ y, z ∈ Lev V β) :
    y ∈ Lev V (Order.succ β.card).ord := by
  have h0 : ℵ₀ ≤ β.card := by simpa using Ordinal.card_le_card inf
  have hμ := ample_card (h0.trans_lt (Order.lt_succ _))
  have Lμ : Order.IsSuccLimit (Order.succ β.card).ord := isSuccLimit_ord (h0.trans (Order.le_succ _))
  have βμ : β < (Order.succ β.card).ord := lt_ord.mpr (Order.lt_succ _)
  obtain ⟨D, eo, d, h1, h2, h3, h4, h5⟩ := exists_ready (N := low κ V) hμ βμ
  obtain ⟨g, hg, kg⟩ := nam_graph hμ h4 h3 h2 h5
  rw [lev_low hV] at hg
  -- the names of the elements of y
  let F := max E (Order.succ β.card).ord
  have hyF : y ∈ Lev V F := lev_mono (le_max_left _ _) hy
  have hgF : g ∈ Lev V F := lev_mono (le_max_right _ _) hg
  have t (a) := lev_transitive (V := V) a
  have def1 : Dl V (Lev V F) 1 fun v => ∃ z : Lev V F, z.1 ∈ y ∧ ZFSet.pair (v 0).1 z.1 ∈ g :=
    Df.ex (Q := fun (v : Fin 1 → Lev V F) (z : Lev V F) => z.1 ∈ y ∧ ZFSet.pair (v 0).1 z.1 ∈ g) ((Dl.memc hyF _).and
      (((Dl.at (t F) (Fin.last 2) 0 1).fix (⟨g, hgF⟩ : Lev V F)).congr fun v => Iff.rfl))
  obtain ⟨y', hy', ky⟩ := Dl.cut (Q := fun x => ∃ z : Lev V F, z.1 ∈ y ∧ ZFSet.pair x z.1 ∈ g) def1
  have Dβ : D.card = β.card := le_antisymm (Order.lt_succ_iff.mp (lt_ord.mp (h2.trans h3))) (Ordinal.card_le_card h1.le)
  have sub' : y' ⊆ D.toZFSet := fun x hx => by
    obtain ⟨-, z, -, k⟩ := (ky x).mp hx
    obtain ⟨a, ha, e⟩ := (kg _).mp k
    rw [(ZFSet.pair_injective e).1]; exact Ordinal.toZFSet_mem_toZFSet_iff.mpr ha
  have m := small_ord hV (inf.trans h1.le) (κβ.trans h1.le) hy' sub'
  rw [Dβ] at m
  -- back to y
  obtain ⟨a₁, l1, m1⟩ := lev_lt Lμ m
  obtain ⟨a₂, l2, m2⟩ := lev_lt Lμ hg
  let G := max a₁ a₂
  have m1 : y' ∈ Lev V G := lev_mono (le_max_left _ _) m1
  have m2 : g ∈ Lev V G := lev_mono (le_max_right _ _) m2
  have def2 : Dl V (Lev V G) 1 fun v => ∃ x : Lev V G, x.1 ∈ y' ∧ ZFSet.pair x.1 (v 0).1 ∈ g :=
    Df.ex (Q := fun (v : Fin 1 → Lev V G) (x : Lev V G) => x.1 ∈ y' ∧ ZFSet.pair x.1 (v 0).1 ∈ g) ((Dl.memc m1 _).and
      (((Dl.at (t G) (Fin.last 2) 1 0).fix (⟨g, m2⟩ : Lev V G)).congr fun v => Iff.rfl))
  obtain ⟨y₂, hy₂, k₂⟩ := Dl.cut (Q := fun z => ∃ x : Lev V G, x.1 ∈ y' ∧ ZFSet.pair x.1 z ∈ g) def2
  have : y = y₂ := by
    ext z
    rw [k₂]
    constructor
    · intro hz
      have hzD : z ∈ Lev (cls (low κ V)) D := by rw [lev_low hV]; exact lev_mono h1.le (sub z hz)
      obtain ⟨a, ha, e⟩ := h5.onto hzD
      have p : ZFSet.pair a.toZFSet z ∈ g := (kg _).mpr ⟨a, ha, by rw [e]⟩
      have aF : a.toZFSet ∈ Lev V F := (ord_mem _ _).mpr ((ha.trans (h2.trans h3)).trans_le (le_max_right _ _))
      have ay : a.toZFSet ∈ y' := (ky _).mpr ⟨aF, ⟨z, t F _ hyF _ hz⟩, hz, p⟩
      exact ⟨right_mem (t G) (t G _ m2 _ p), ⟨_, t G _ m1 _ ay⟩, ay, p⟩
    · rintro ⟨_, ⟨x, hxG⟩, hx, p⟩
      obtain ⟨-, z', hz', p'⟩ := (ky x).mp hx
      obtain ⟨a, -, e⟩ := (kg _).mp p
      obtain ⟨a', -, e'⟩ := (kg _).mp p'
      obtain ⟨e1, e2⟩ := ZFSet.pair_injective e
      obtain ⟨e3, e4⟩ := ZFSet.pair_injective e'
      rw [Ordinal.toZFSet_injective (e3.symm.trans e1), ← e2] at e4
      exact e4 ▸ hz'
  rw [this]
  exact lev_mono (Order.succ_le_of_lt (max_lt l1 l2)) hy₂

/-- **At most |β|⁺ subsets of L_β[V]** in all levels together. -/
theorem small_count {β : Ordinal.{u}} (inf : ω ≤ β) (κβ : κ ≤ β) :
    #{y : ZFSet.{u} // (∃ E, y ∈ Lev V E) ∧ ∀ z ∈ y, z ∈ Lev V β} ≤ Cardinal.lift.{u+1} (Order.succ β.card) := by
  have h0 : ℵ₀ ≤ Order.succ β.card := (show ℵ₀ ≤ β.card by simpa using Ordinal.card_le_card inf).trans (Order.le_succ _)
  haveI : Infinite (Order.succ β.card).out := infinite_iff.mpr (by rw [mk_out]; exact h0)
  obtain ⟨g, hg⟩ := few_lev (Ω := (Order.succ β.card).out) V (Order.succ β.card).ord (by rw [card_ord, mk_out])
  have key (y : {y : ZFSet.{u} // (∃ E, y ∈ Lev V E) ∧ ∀ z ∈ y, z ∈ Lev V β}) : ∃ i, g i = y.1 := by
    obtain ⟨y, ⟨E, hE⟩, sub⟩ := y
    exact hg (small_part hV inf κβ hE sub)
  choose f hf using key
  have inj : Function.Injective f := fun y y' e => Subtype.ext ((hf y).symm.trans ((congrArg g e).trans (hf y')))
  have := Cardinal.mk_le_of_injective (f := fun y => ULift.up.{u+1} (f y)) fun _ _ e => inj (congrArg ULift.down e)
  rwa [mk_uLift, mk_out] at this

omit hV in
/-- **Parts of the levels below δ that are definable over L_δ[V] are elements of L_δ[V].** -/
def Acc (V : Set ZFSet.{u}) (δ : Ordinal.{u}) : Prop := ∀ b < δ, ∀ y ∈ Lev V (Order.succ δ), (∀ z ∈ y, z ∈ Lev V b) → y ∈ Lev V δ

/-- **This holds for every cardinal δ > κ**, regular or singular. -/
theorem acc_card {μ : Cardinal.{u}} (h : ℵ₀ < μ) (κμ : κ < μ.ord) : Acc V μ.ord := by
  intro b hb y hy sub
  have ωμ : ω < μ.ord := by rw [← ord_aleph0]; exact ord_lt_ord.mpr h
  have lt : max (max b κ) ω < μ.ord := max_lt (max_lt hb κμ) ωμ
  exact lev_mono (ord_le_ord.mpr (Order.succ_le_of_lt (lt_ord.mp lt)))
    (small_part hV (le_max_right _ _) ((le_max_right _ _).trans (le_max_left _ _)) hy fun z hz =>
      lev_mono ((le_max_left _ _).trans (le_max_left _ _)) (sub z hz))

end Stg
end LogicUnity.CrossRepo.MainCoitPart
