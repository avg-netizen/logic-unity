import LogicUnity.CrossRepo.RoadCrossRootMainPlainJ
import LogicUnity.CrossRepo.RoadCrossRootMainPlainMoreProof

/-!
# Normal measures on all subsets and measurable cardinals

`NormalAll.complete`: a normal measure is closed under intersections of fewer than κ sets. `NormalAll.is_card`: κ is a cardinal. So κ is measurable (`NormalAll.measurable`).
`Measurable.normal`: conversely, let U be an ultrafilter as in the definition. Take f : A → κ that is least modulo U among the functions that are unbounded modulo U; its image measure is normal.
`omega_differs`: at ω there is the ultrafilter, but no normal measure.
-/

namespace LogicUnity.CrossRepo.PlainMeas
open Ordinal Cardinal Set

set_option autoImplicit false

universe u

/-! ### From a normal measure to an ultrafilter -/

section To
variable {κ : Ordinal.{u}} {V : Set ZFSet.{u}} (h : NormalAll V κ)
include h

/-- **Completeness**, from normality. -/
theorem NormalAll.complete {l : Ordinal.{u}} (hl : l < κ) (R : Ordinal.{u} → Ordinal.{u} → Prop) (k : ∀ i < l, cut κ (R i) ∈ V) : cut κ (fun ξ => ∀ i < l, R i ξ) ∈ V := by
  have all : cut κ (fun _ => True) ∈ V := h.mono (h.tail 0 (pos_of_gt h.omega_lt)) fun _ _ _ => trivial
  have := h.diag (fun i ξ => i < l → R i ξ) fun i _ => by
    by_cases c : i < l
    · exact h.mono (k i c) fun ξ _ r _ => r
    · exact h.mono all fun ξ _ _ q => absurd q c
  exact h.mono (h.and this (h.tail l hl)) fun ξ _ ⟨p, q⟩ i hi => p i (hi.trans q) hi

theorem NormalAll.is_card : κ = κ.card.ord := by
  refine le_antisymm (not_lt.mp fun l => ?_) (ord_card_le κ)
  have e : #(κ.card.ord.ToType) = #κ.ToType := by simp
  obtain ⟨g⟩ := Cardinal.eq.mp e
  -- the i-th ordinal below κ
  let R : Ordinal.{u} → Ordinal.{u} → Prop := fun i ξ => ∀ hi : i < κ.card.ord, ξ ≠ (g (ToType.mk ⟨i, hi⟩)).toOrd.1
  have := h.complete l R fun i hi => h.mono (h.tail (g (ToType.mk ⟨i, hi⟩)).toOrd.1 (g (ToType.mk ⟨i, hi⟩)).toOrd.2) fun ξ _ p _ => (show (g (ToType.mk ⟨i, hi⟩)).toOrd.1 < ξ from p).ne'
  obtain ⟨ξ, hξ, k⟩ := h.exists this
  let i := g.symm (ToType.mk ⟨ξ, hξ⟩)
  refine k i.toOrd.1 i.toOrd.2 i.toOrd.2 ?_
  have e1 : (ToType.mk ⟨i.toOrd.1, i.toOrd.2⟩ : κ.card.ord.ToType) = i := ToType.mk.apply_symm_apply i
  have e2 : g i = ToType.mk ⟨ξ, hξ⟩ := g.apply_symm_apply _
  rw [e1, e2]; exact (congrArg Subtype.val (ToType.mk.symm_apply_apply (⟨ξ, hξ⟩ : Iio κ))).symm

/-- The ordinals of the elements of S. -/
def ords (κ : Ordinal.{u}) (S : Set κ.ToType) (ξ : Ordinal.{u}) : Prop := ∃ hξ : ξ < κ, ToType.mk ⟨ξ, hξ⟩ ∈ S

theorem NormalAll.measurable : Measurable κ.card := by
  have big : ℵ₀ < κ.card := by
    have := h.omega_lt
    rw [h.is_card, ← ord_aleph0] at this; exact ord_lt_ord.mp this
  let F : Filter κ.ToType :=
    { sets := {S | cut κ (ords κ S) ∈ V}
      univ_sets := h.mono (h.tail 0 (pos_of_gt h.omega_lt)) fun ξ hξ _ => ⟨hξ, trivial⟩
      sets_of_superset := fun k s => h.mono k fun ξ _ ⟨hξ, m⟩ => ⟨hξ, s m⟩
      inter_sets := fun k k' => h.mono (h.and k k') fun ξ _ ⟨⟨hξ, m⟩, ⟨_, m'⟩⟩ => ⟨hξ, m, m'⟩ }
  have mF (S : Set κ.ToType) : S ∈ F ↔ cut κ (ords κ S) ∈ V := Iff.rfl
  let U : Ultrafilter κ.ToType := Ultrafilter.ofComplNotMemIff F fun S => by
    rw [mF, mF]
    constructor
    · intro k
      refine (h.ultra (ords κ S)).resolve_right fun q => k (h.mono q fun ξ hξ p => ⟨hξ, fun m => p ⟨hξ, m⟩⟩)
    · intro k q
      obtain ⟨ξ, _, ⟨hξ, m⟩, ⟨_, m'⟩⟩ := h.exists (h.and k q)
      exact m' m
  have mU (S : Set κ.ToType) : S ∈ U ↔ cut κ (ords κ S) ∈ V := Iff.rfl
  refine ⟨big, κ.ToType, U, by simp, fun a k => ?_, ⟨fun T hT k => ?_⟩⟩
  · obtain ⟨ξ, _, ⟨hξ, m⟩, p⟩ := h.exists (h.and ((mU _).mp k) (h.tail a.toOrd.1 a.toOrd.2))
    have : a.toOrd = ⟨ξ, hξ⟩ := by rw [← (show ToType.mk ⟨ξ, hξ⟩ = a from m)]; exact ToType.mk.symm_apply_apply _
    rw [this] at p; exact lt_irrefl _ p
  · -- T is enumerated by an ordinal below κ
    have l : (#T).ord < κ := (ord_lt_ord.mpr hT).trans_eq h.is_card.symm
    have e : #((#T).ord.ToType) = #T := by simp
    obtain ⟨g⟩ := Cardinal.eq.mp e
    have := h.complete l (fun i ξ => ∀ hi : i < (#T).ord, ords κ (g (ToType.mk ⟨i, hi⟩)).1 ξ) fun i hi => h.mono ((mU _).mp (k _ (g (ToType.mk ⟨i, hi⟩)).2)) fun ξ _ m _ => m
    refine (mU _).mpr (h.mono this fun ξ hξ m => ⟨hξ, fun S hS => ?_⟩)
    let i := g.symm ⟨S, hS⟩
    obtain ⟨_, m⟩ := m i.toOrd.1 i.toOrd.2 i.toOrd.2
    have e1 : (ToType.mk ⟨i.toOrd.1, i.toOrd.2⟩ : (#T).ord.ToType) = i := ToType.mk.apply_symm_apply i
    rw [e1, show g i = ⟨S, hS⟩ from g.apply_symm_apply _] at m; exact m
end To

/-! ### From an ultrafilter to a normal measure -/

theorem Measurable.normal {c : Cardinal.{u}} (h : Measurable c) : ∃ V : Set ZFSet.{u}, NormalAll V c.ord := by
  obtain ⟨big, A, U, hA, np, comp⟩ := h
  have L : Order.IsSuccLimit c.ord := isSuccLimit_ord big.le
  -- a union of fewer than c small sets is small
  have uni {ι : Type u} (S : ι → Set A) (hι : #ι < c) (k : (⋃ i, S i) ∈ U) : ∃ i, S i ∈ U := by
    by_contra no; push Not at no
    have : (⋂ i, (S i)ᶜ) ∈ (U : Filter A) := (Filter.cardinal_iInter_mem hι).mpr fun i => Ultrafilter.compl_mem_iff_notMem.mpr (no i)
    rw [← compl_iUnion] at this
    exact Ultrafilter.compl_mem_iff_notMem.mp this k
  let P : Set (A → Ordinal.{u}) := {f | (∀ a, f a < c.ord) ∧ ∀ ξ < c.ord, {a | ξ < f a} ∈ U}
  have hP : P.Nonempty := by
    have e : #A = #c.ord.ToType := by simp [hA]
    obtain ⟨g⟩ := Cardinal.eq.mp e
    refine ⟨fun a => (g a).toOrd.1, fun a => (g a).toOrd.2, fun ξ hξ => ?_⟩
    by_contra no
    have k : {a | ξ < (g a).toOrd.1}ᶜ ∈ U := Ultrafilter.compl_mem_iff_notMem.mpr no
    have l : #((Order.succ ξ).ToType) < c := by rw [mk_toType]; exact lt_ord.mp (L.succ_lt hξ)
    obtain ⟨i, hi⟩ := uni (fun i : (Order.succ ξ).ToType => {a | (g a).toOrd.1 = i.toOrd.1}) l (Filter.mem_of_superset k fun a ha => by
      have ha : (g a).toOrd.1 < Order.succ ξ := Order.lt_succ_iff.mpr (not_lt.mp ha)
      exact mem_iUnion.mpr ⟨ToType.mk ⟨_, ha⟩, (congrArg Subtype.val (ToType.mk.symm_apply_apply (⟨_, ha⟩ : Iio (Order.succ ξ)))).symm⟩)
    obtain ⟨a, ha⟩ := U.nonempty_of_mem hi
    refine np a (Filter.mem_of_superset hi fun b hb => ?_)
    have : (g b).toOrd = (g a).toOrd := Subtype.ext (hb.trans ha.symm)
    exact g.injective (ToType.mk.symm.injective this)
  -- the order modulo U is well-founded
  have wf : WellFounded fun f g : A → Ordinal.{u} => {a | f a < g a} ∈ U := by
    rw [wellFounded_iff_isEmpty_descending_chain]
    refine ⟨fun ⟨f, hf⟩ => ?_⟩
    have : (⋂ n : ULift.{u} ℕ, {a | f (n.down + 1) a < f n.down a}) ∈ (U : Filter A) := (Filter.cardinal_iInter_mem (by simpa using big)).mpr fun n => hf n.down
    obtain ⟨a, ha⟩ := U.nonempty_of_mem this
    exact (wellFounded_iff_isEmpty_descending_chain.mp (wellFounded_lt (α := Ordinal.{u}))).false ⟨fun n => f n a, fun n => mem_iInter.mp ha ⟨n⟩⟩
  obtain ⟨f, hf, min⟩ := wf.has_min P hP
  let V : Set ZFSet.{u} := {x | x ⊆ c.ord.toZFSet ∧ {a | (f a).toZFSet ∈ x} ∈ U}
  have mV (R : Ordinal.{u} → Prop) : cut c.ord R ∈ V ↔ {a | R (f a)} ∈ U := by
    have : {a | (f a).toZFSet ∈ cut c.ord R} = {a | R (f a)} := by ext a; exact mem_cut'.trans (and_iff_right (hf.1 a))
    change _ ∧ _ ↔ _
    rw [this]; exact and_iff_right (cut_sub _ _)
  refine ⟨V, fun x hx => hx.1, fun k => ?_, fun x hx y hy => ⟨fun z hz => hx.1 (ZFSet.mem_inter.mp hz).1, ?_⟩, fun R => ?_, fun α hα => (mV _).mpr (hf.2 α hα), fun g hg => ?_⟩
  · obtain ⟨a, ha⟩ := U.nonempty_of_mem k.2
    exact ZFSet.notMem_empty (f a).toZFSet ha
  · exact Filter.mem_of_superset (Filter.inter_mem hx.2 hy.2) fun a ha => show (f a).toZFSet ∈ x ∩ y from ZFSet.mem_inter.mpr ⟨ha.1, ha.2⟩
  · rw [mV, mV]; exact U.em fun a => R (f a)
  · rw [mV] at hg
    classical
    let k : A → Ordinal.{u} := fun a => if g (f a) < f a then g (f a) else 0
    have k1 (a) : k a < c.ord := by
      change (if g (f a) < f a then g (f a) else 0) < _
      split_ifs with q; exacts [q.trans (hf.1 a), L.bot_lt]
    have k2 : {a | k a = g (f a)} ∈ U := Filter.mem_of_superset hg fun a ha => if_pos ha
    have k3 : {a | k a < f a} ∈ U := Filter.mem_of_superset (Filter.inter_mem hg k2) fun a ⟨h1, h2⟩ => (show k a = g (f a) from h2).trans_lt h1
    have no : k ∉ P := fun q => min k q k3
    have : ∃ ξ < c.ord, {a | ξ < k a} ∉ U := by by_contra q; push Not at q; exact no ⟨k1, q⟩
    obtain ⟨ξ, hξ, q⟩ := this
    have l : #((Order.succ ξ).ToType) < c := by rw [mk_toType]; exact lt_ord.mp (L.succ_lt hξ)
    obtain ⟨i, hi⟩ := uni (fun i : (Order.succ ξ).ToType => {a | k a = i.toOrd.1}) l (Filter.mem_of_superset (Ultrafilter.compl_mem_iff_notMem.mpr q) fun a ha => by
      have ha : k a < Order.succ ξ := Order.lt_succ_iff.mpr (not_lt.mp ha)
      exact mem_iUnion.mpr ⟨ToType.mk ⟨_, ha⟩, (congrArg Subtype.val (ToType.mk.symm_apply_apply (⟨_, ha⟩ : Iio (Order.succ ξ)))).symm⟩)
    exact ⟨i.toOrd.1, i.toOrd.2.trans_le (Order.succ_le_of_lt hξ), (mV _).mpr (Filter.mem_of_superset (Filter.inter_mem hi k2) fun a ⟨h1, h2⟩ => (show k a = g (f a) from h2).symm.trans h1)⟩

theorem measurable_iff : MeasurableIff.{u} := by
  intro κ
  constructor
  · rintro ⟨V, h⟩; exact ⟨κ.card, h.is_card, h.measurable⟩
  · rintro ⟨c, rfl, h⟩; exact h.normal

theorem omega_differs : OmegaDiffers.{u} := by
  refine ⟨⟨Filter.hyperfilter ℕ, fun n => (finite_singleton n).notMem_hyperfilter, Filter.cardinalInterFilter_aleph0 _⟩, ?_⟩
  rintro ⟨V, h⟩; exact lt_irrefl _ h.omega_lt

end LogicUnity.CrossRepo.PlainMeas
