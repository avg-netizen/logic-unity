import CldDiag
import LogicUnity.CrossRepo.RoadCrossRootMainCoitAgreeUnique

/-!
# One measure for one κ, for all levels

`measure_unique` of `CoitAgreeUnique` is about ample δ and δ'. `sub_small`: κ infinite, V ⊆ P(κ), δ ample and at least κ⁺. **Each subset of κ in some L_d[V] is in L_δ[V]**, for all ordinals d.
`unique_all`: so under the hypotheses of `measure_unique` for one pair of ample δ, δ' the conclusion holds for all levels: **L_d[V] = L_d[V'] for all d, and V and V' agree on the sets in L_d[V].**
No condition on d.
-/

namespace LogicUnity.CrossRepo.MainCoitPart.Dir.Cld
open Set Ordinal FirstOrder Cardinal
open MainCoit (Stage clubs ClubIn)
open Rel Str Cert
open MainCoitPart.Stg (lev_common low_loc os_self small_number kap_inf)

set_option autoImplicit false
set_option linter.unusedSectionVars false

universe u

theorem sub_small {A : Type u} [LinearOrder A] [WellFoundedLT A] {c : A} {V : Set ZFSet.{u}} (hE : Ample (typeLT A)) (hV : ∀ x ∈ V, x ⊆ (place c).toZFSet) (inf : ℵ₀ ≤ #(Iio c))
    (hA : (Order.succ #(Iio c)).ord ≤ typeLT A) (d : Ordinal.{u}) {y : ZFSet.{u}} (sub : y ⊆ (place c).toZFSet) (hy : y ∈ Lev V d) : y ∈ Lev V (typeLT A) := by
  -- an ample ordinal above d and δ
  obtain ⟨D, hD, h1, h2⟩ : ∃ D : Ordinal.{u}, Ample D ∧ d < D ∧ typeLT A < D := by
    let ν : Cardinal.{u} := Order.succ (max (max d.card (typeLT A).card) ℵ₀)
    exact ⟨ν.ord, ample_card ((le_max_right _ _).trans_lt (Order.lt_succ _)), lt_ord.mpr (((le_max_left _ _).trans (le_max_left _ _)).trans_lt (Order.lt_succ _)),
      lt_ord.mpr (((le_max_right _ _).trans (le_max_left _ _)).trans_lt (Order.lt_succ _))⟩
  let A' := D.ToType
  have eD : typeLT A' = D := type_toType D
  have hE' : Ample (typeLT A') := by rw [eD]; exact hD
  obtain ⟨c', hc'⟩ := place_onto (A := A') (o := place c) (by rw [eD]; exact (typein_lt_type _ c).trans h2)
  have cc : #(Iio c') = #(Iio c) := by
    have e1 : #(Iio c) = (place c).card := by rw [place, card_typein]; rfl
    have e2 : #(Iio c') = (place c').card := by rw [place, card_typein]; rfl
    rw [e1, e2, hc']
  let X : Set Ordinal.{u} := {o | o.toZFSet ∈ y}
  have eX : os (place c) X = y := os_self sub fun o _ => Iff.rfl
  have Xs : X ⊆ Iio (place c) := fun o ho => Ordinal.toZFSet_mem_toZFSet_iff.mp (sub ho)
  obtain ⟨b, hb, eb⟩ := (same_sets (N := low (place c) V) hE' X).mpr ⟨place c, by rw [eD]; exact (typein_lt_type _ c).trans h2, Xs, by
    rw [eX, lev_low hV]; exact lev_mono (by rw [eD]; exact h1.le) hy⟩
  obtain ⟨a, rfl⟩ := place_onto (A := A') hb
  have lo : MainCoitPart.Stg.Loc (place c') (low (place c) V) := by rw [hc']; exact low_loc _ _
  obtain ⟨o, ho, ko⟩ := small_number c' (cc ▸ inf) lo a
  rw [cc] at ho
  obtain ⟨b, hb, s, k⟩ := (same_sets (N := low (place c) V) hE _).mp ⟨o, ho.trans_le hA, rfl⟩
  rw [lev_low hV] at k
  have k2 := MainCoitPart.Stg.lev_inter (V := V) hE c k (lev_kap (c := c) (V := V) hE)
  have : os b (T (low (place c) V) o) ∩ (place c).toZFSet = y := by
    ext z
    rw [ZFSet.mem_inter, Rel.mem_os]
    constructor
    · rintro ⟨⟨a', -, h, rfl⟩, h3⟩
      have h3 := Ordinal.toZFSet_mem_toZFSet_iff.mp h3
      have := (ko a' (hc' ▸ h3)).mp h
      rw [eb] at this; exact this
    · intro hz
      obtain ⟨a', h3, rfl⟩ := Ordinal.mem_toZFSet_iff.mp (sub hz)
      have := (ko a' (hc' ▸ h3)).mpr (by rw [eb]; exact hz)
      exact ⟨⟨a', s this, this, rfl⟩, Ordinal.toZFSet_mem_toZFSet_iff.mpr h3⟩
  rwa [this] at k2

/-- **One measure for one κ, at all levels.** The hypotheses are those of `measure_unique`: δ, δ' ample, V and V' normal on the same κ at δ and δ', the iterates of length < θ well-founded, θ regular,
uncountable and above 2^κ, δ₀ regular, θ < δ₀ ≤ δ, δ', μ^κ < δ₀ for μ < δ₀. -/
theorem unique_all {A : Type u} [LinearOrder A] [WellFoundedLT A] {c : A} {V : Set ZFSet.{u}} (hE : Ample (typeLT A)) (H : NormalAt V (place c) (typeLT A))
    {B : Type u} [LinearOrder B] [WellFoundedLT B] {c' : B} {V' : Set ZFSet.{u}} (hE' : Ample (typeLT B)) (H' : NormalAt V' (place c') (typeLT B))
    (ec : place c = place c') {θ : Cardinal.{u}} (r : θ.IsRegular) (h : ℵ₀ < θ) (pw : 2 ^ #(Iio c) < θ)
    [∀ a : Stage θ, WellFoundedLT (MainCoitPart.Stg.OI hE H (Iio a))] [∀ a : Stage θ, WellFoundedLT (MainCoitPart.Stg.OI hE' H' (Iio a))] {δ₀ : Cardinal.{u}} (r₀ : δ₀.IsRegular) (hθ : θ < δ₀)
    (pw₀ : ∀ μ < δ₀, μ ^ #(Iio c) < δ₀) (hA : δ₀.ord ≤ typeLT A) (hB : δ₀.ord ≤ typeLT B) (d : Ordinal.{u}) :
    Lev V d = Lev V' d ∧ ∀ y ∈ Lev V d, y ∈ V ↔ y ∈ V' := by
  have s := MainCoitPart.Stg.measure_unique hE H hE' H' ec r h pw r₀ hθ pw₀ hA hB
  have inf := kap_inf hE H
  have k : (Order.succ #(Iio c)).ord ≤ typeLT A := (ord_le_ord.mpr (((Order.succ_le_of_lt (cantor _)).trans_lt (pw.trans hθ)).le)).trans hA
  have pr (y) (hy : y ∈ Lev V d) : y ∈ V ↔ y ∈ V' := by
    by_cases sub : y ⊆ (place c).toZFSet
    · exact s.2.1 y (sub_small hE H.sub inf k d sub hy)
    · exact ⟨fun h => absurd (H.sub y h) sub, fun h => absurd (ec ▸ H'.sub y h) sub⟩
  exact ⟨lev_common (d := d) (d' := d) (fun y h _ => pr y h) d le_rfl le_rfl, pr⟩

end LogicUnity.CrossRepo.MainCoitPart.Dir.Cld
