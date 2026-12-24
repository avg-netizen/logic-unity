import LogicUnity.CrossRepo.RoadCrossRootMainCoitGapTree

/-!
# Good nodes that disagree

* `split_ae`: **at almost all ξ there are good nodes p, p' with subsets A, A' of κ in their hulls that have the same part below ξ, A ∈ U and A' ∉ U.** Otherwise the sets A ∩ ξ, for A ∈ U in the hull of a good node at ξ, are a definable family B_ξ that gives back U:
the diagonal set S of `exists_diag`, ξ ∈ S iff S ∩ ξ ∉ B_ξ, is in U iff it is not in U.
* `exists_len`: a long m above κ such that L_m[V] contains, for each of its elements R, a rank function of R on κ or a subset of κ without an R-least element.
* `small_of`: **a good node p at ξ, a set A in its hull and countably many well-founded relations R_k ∈ L_m[V] on ordinals give a small level at ξ** that contains A ∩ ξ, as a large set iff A ∈ U, and ordinals u_k(a), a < ξ, in the order of R_k.
-/

namespace LogicUnity.CrossRepo.MainCoitPart
open Set Ordinal FirstOrder Cardinal Filter
open SubtleOmega (NormalMeasure)
open Rel Str Cert Stg
open Tru (lz lz_mem mem_lz goo_lz gc nu ev vt Pg pair_iff Full)
open Sam (Sp fam SmL sp_elm sp_card)
open Dis Mix Bnd
open Mny (kap_lim om_kap exists_big)

set_option autoImplicit false
set_option linter.unusedSectionVars false

universe u v w

namespace Gap

section Main
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω] (U : NormalMeasure Ω) {m : Ordinal.{u}} (lm : LongC (typeLT Ω) m) (κm : typeLT Ω < m)
include lm κm

section Split
variable {X ρ : ZFSet.{u}} {β : Ordinal.{u}} (K : Rnk U (m := m) X ρ β) (μm : plus (fam U) (typeLT Ω) ≤ m)
include K μm

/-- **Two good nodes that disagree**, at almost all ξ. -/
theorem split_ae : ∀ᶠ x in (U.U : Filter Ω), ∃ p p' A A', Gd U m ρ (place x) p ∧ Gd U m ρ (place x) p' ∧ A ∈ Hl U m (place x) p ∧ A' ∈ Hl U m (place x) p' ∧ A ∈ fam U ∧ A' ∉ fam U ∧ A' ⊆ (typeLT Ω).toZFSet ∧
    ∀ a < place x, a.toZFSet ∈ A ↔ a.toZFSet ∈ A' := by
  by_contra no
  have no := Ultrafilter.eventually_not.mpr no
  have dH := ev_hr U lm κm
  have dC := ev_cls U lm κm
  have iρ := K.inl
  let B (x s : ZFSet.{u}) : Prop := ∃ p ∈ lz (fam U) m, Cls U m x p ∧ (∀ o ∈ β.toZFSet, ZFSet.pair (ZFSet.pair x p) o ∉ ρ) ∧ ∃ A ∈ lz (fam U) m, HR U m x p A ∧ A ∈ fam U ∧ ∀ a ∈ x, a ∈ s ↔ a ∈ A
  have dB : Ev (fam U) 2 fun v => B (v 0) (v 1) := by
    refine Ev.bex (Q := fun _ _ => _) ?_ ?_
    · evt
    · refine Ev.and (dC.sub2 (Tm.var _) (Tm.var _)) (Ev.and (by evt) ?_)
      evw dH
  obtain ⟨S, iS, Sκ, eS⟩ := exists_diag dB (typeLT Ω)
  have mS := small_m' U μm iS Sκ
  have good := good_ae U lm κm K μm mS
  have cutS (x : Ω) (z : ZFSet.{u}) : z ∈ ZFSet.sep (fun z => z ∈ (place x).toZFSet) S ↔ z ∈ S ∧ z ∈ (place x).toZFSet := ZFSet.mem_sep
  have b_iff {x : Ω} (pt : Pt Ω (place x)) (s : ZFSet.{u}) : B (place x).toZFSet s ↔ ∃ p A, Gd U m ρ (place x) p ∧ A ∈ Hl U m (place x) p ∧ A ∈ fam U ∧ ∀ a < place x, a.toZFSet ∈ s ↔ a.toZFSet ∈ A := by
    constructor
    · rintro ⟨p, hp, h1, h2, A, -, h3, h4, h5⟩
      have hp := (mem_lz _ _).mp hp
      refine ⟨p, A, ⟨pt, hp, (cls_iff U pt hp).mp h1, fun o ho => ?_⟩, ((hr_iff U m).mp h3).2.2, h4, fun a ha => h5 _ (Ordinal.toZFSet_mem_toZFSet_iff.mpr ha)⟩
      obtain ⟨_, -, o', ho', e, -⟩ := K.rk _ ho
      obtain ⟨-, rfl⟩ := pair_iff.mp e
      exact h2 _ ho' ho
    · rintro ⟨p, A, g, h1, h2, h3⟩
      refine ⟨p, (mem_lz _ _).mpr g.mem, (cls_iff U pt g.mem).mpr g.cl, fun o _ => g.no o, A, (mem_lz _ _).mpr (by obtain ⟨_, _, _, k⟩ := h1; exact k.1), (hr_iff U m).mpr ⟨pt, g.mem, h1⟩, h2, fun a ha => ?_⟩
      obtain ⟨a, ha', rfl⟩ := Ordinal.mem_toZFSet_iff.mp ha
      exact h3 a ha'
  have mc (x : Ω) (a : Ordinal.{u}) (ha : a < place x) : a.toZFSet ∈ ZFSet.sep (fun z => z ∈ (place x).toZFSet) S ↔ a.toZFSet ∈ S := (cutS x _).trans (and_iff_left (Ordinal.toZFSet_mem_toZFSet_iff.mpr ha))
  by_cases h : ∀ᶠ x in (U.U : Filter Ω), (place x).toZFSet ∈ S
  · obtain ⟨x, h1, g⟩ := (h.and good).exists
    exact (eS _ (place_lt' x) _ (cutS x)).mp h1 ((b_iff g.pt _).mpr ⟨S, S, g, hl_par U mS, ⟨Sκ, h⟩, mc x⟩)
  · obtain ⟨x, h1, g, n⟩ := ((Ultrafilter.eventually_not.mpr h).and (good.and no)).exists
    have := not_not.mp (mt (eS _ (place_lt' x) _ (cutS x)).mpr h1)
    obtain ⟨p, A, g', h2, h3, h4⟩ := (b_iff g.pt _).mp this
    exact n ⟨p, S, A, S, g', g, h2, hl_par U mS, h3, fun k => h k.2, Sκ, fun a ha => (h4 a ha).symm.trans (mc x a ha)⟩

end Split

end Main

/-- R has no least element on some nonempty subset s of X. -/
def NoL (X R s : ZFSet.{u}) : Prop := s ⊆ X ∧ (∃ x, x ∈ s) ∧ ∀ x ∈ s, ∃ y ∈ s, ZFSet.pair y x ∈ R

/-- **The length m.** -/
theorem exists_len {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω] (U : NormalMeasure Ω) : ∃ m, LongC (typeLT Ω) m ∧ typeLT Ω < m ∧ plus (fam U) (typeLT Ω) ≤ m ∧
    ∀ R ∈ Lev (fam U) m, (∃ F ∈ Lev (fam U) m, OrF (typeLT Ω).toZFSet R F) ∨ ∃ s ∈ Lev (fam U) m, NoL (typeLT Ω).toZFSet R s := by
  classical
  let μ := plus (fam U) (typeLT Ω)
  let Ok (R : ZFSet.{u}) (a : Ordinal.{u}) : Prop := (∃ F ∈ Lev (fam U) a, OrF (typeLT Ω).toZFSet R F) ∨ ∃ s ∈ Lev (fam U) a, NoL (typeLT Ω).toZFSet R s
  have ok {R : ZFSet.{u}} (h : InL (fam U) R) : ∃ a, Ok R a := by
    rcases exists_ord (V := fam U) (inl_ord (typeLT Ω)) h with ⟨F, ⟨a, ha⟩, h⟩ | ⟨s, ⟨a, ha⟩, h⟩
    · exact ⟨a, .inl ⟨F, ha, h⟩⟩
    · exact ⟨a, .inr ⟨s, ha, h⟩⟩
  let f (x : {x // x ∈ lz (fam U) μ}) : Ordinal.{u} := (ok ((inl_lz (V := fam U) μ).up x.2)).choose
  have sm : Small.{u} {x // x ∈ lz (fam U) μ} := inferInstance
  obtain ⟨ν, ν0, νs, h1, h2, h3, -⟩ := exists_big (typeLT Ω) μ (⨆ x, f x) 0
  refine ⟨ν.ord, long_card ν0 νs h1, h1, h2.le, fun R hR => ?_⟩
  -- only the pairs on κ count
  obtain ⟨R0, i0, e0⟩ := Ev.sep (V := fam U) (P := fun w => ∃ a ∈ (typeLT Ω).toZFSet, ∃ b ∈ (typeLT Ω).toZFSet, w = ZFSet.pair a b) (by evt) (inl_lev hR)
  have hR0 : R0 ∈ lz (fam U) μ := (mem_lz _ _).mpr (small_m U (m := μ) le_rfl i0 fun w hw => ((e0 w).mp hw).2)
  have e0 {a b : ZFSet.{u}} (ha : a ∈ (typeLT Ω).toZFSet) (hb : b ∈ (typeLT Ω).toZFSet) : ZFSet.pair a b ∈ R0 ↔ ZFSet.pair a b ∈ R := (e0 _).trans (and_iff_left ⟨a, ha, b, hb, rfl⟩)
  have le : f ⟨R0, hR0⟩ ≤ ν.ord := (le_ciSup (f := f) Ordinal.bddAbove_of_small ⟨R0, hR0⟩).trans h3.le
  rcases (ok ((inl_lz (V := fam U) μ).up hR0)).choose_spec with ⟨F, hF, k1, k2⟩ | ⟨s, hs, k1, k2, k3⟩
  · refine .inl ⟨F, lev_mono le hF, k1, fun x o h => ?_⟩
    obtain ⟨h4, h5, h6⟩ := k2 x o h
    exact ⟨h4, h5, fun y hy k => h6 y hy ((e0 hy h4).mpr k)⟩
  · refine .inr ⟨s, lev_mono le hs, k1, k2, fun x hx => ?_⟩
    obtain ⟨y, hy, k⟩ := k3 x hx
    exact ⟨y, hy, (e0 (k1 hy) (k1 hx)).mp k⟩

end Gap
end LogicUnity.CrossRepo.MainCoitPart
