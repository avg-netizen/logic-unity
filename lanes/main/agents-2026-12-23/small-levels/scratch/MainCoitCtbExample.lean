import LogicUnity.CrossRepo.RoadCrossRootMainCoitCtbUnif
import LogicUnity.CrossRepo.RoadCrossRootMainCoitInnLong

/-!
# The example, from one hypothesis

`small_level_exists`: **if some well-order Ω has a normal measure on all its subsets, then there are a countable ordinal d, κ' < d and a family W such that W is a normal measure on κ' for the sets and functions in L_d[W], d is ample,
the iterates of (L_d[W], ∈, W) along all well-orders are well-founded, and each element of L_d[W] is the only solution of a formula; W is not a normal measure on all subsets of κ', and there is none.**
-/

namespace LogicUnity.CrossRepo.MainCoitPart
open Set Ordinal FirstOrder Cardinal
open SubtleOmega (NormalMeasure)
open Rel Str Cert Stg

set_option autoImplicit false
set_option linter.unusedSectionVars false

universe u v w

/-- The iterates of (L_d[W], ∈, W) along well-orders are well-founded; W is normal on κ at d. -/
def WfAll (W : Set ZFSet.{u}) (κ d : Ordinal.{u}) : Prop := ∀ (A : Type u) [LinearOrder A] [WellFoundedLT A] (c : A) (hE : Ample (typeLT A)) (H : NormalAt W (place c) (typeLT A)), typeLT A = d → place c = κ →
  ∀ (I : Type u) [LinearOrder I] [WellFoundedLT I], WellFounded (SIter.mem hE H I)

/-- There is a limit cardinal above each cardinal. -/
theorem exists_limit (ν : Cardinal.{u}) : ∃ μ : Cardinal.{u}, ν < μ ∧ ∀ x < μ, Order.succ x < μ := by
  let f : ℕ → Cardinal.{u} := fun n => (Order.succ)^[n] ν
  have fs (n) : f (n+1) = Order.succ (f n) := Function.iterate_succ_apply' _ _ _
  have bd : BddAbove (range f) := Cardinal.bddAbove_of_small
  have lt (n) : f n < ⨆ n, f n := (Order.lt_succ (f n)).trans_le (fs n ▸ le_ciSup bd (n+1))
  refine ⟨⨆ n, f n, lt 0, fun x hx => ?_⟩
  obtain ⟨n, hn⟩ := exists_lt_of_lt_ciSup hx
  exact (Order.succ_le_of_lt hn).trans_lt (lt n)

/-- **Small levels exist**, from a normal measure on all subsets of one set. -/
theorem small_level_exists {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω] (U : NormalMeasure Ω) : ∃ (W : Set ZFSet.{u}) (κ d : Ordinal.{u}), κ < d ∧ d.card ≤ ℵ₀ ∧ (Lev W d).Countable ∧ Ample d ∧
    NormalAt W κ d ∧ W ⊆ Lev W d ∧ Ptw W d Fin.elim0 ∧ WfAll W κ d ∧
    (∀ (A : Type u) [LinearOrder A] [WellFoundedLT A] (c : A), place c = κ → IsEmpty (NormalMeasure (Iio c))) ∧ ∃ G : ℕ → ZFSet.{u}, (∀ n, G n ∈ W) ∧ ∀ z, ∃ n, z ∉ G n := by
  obtain ⟨μ, h1, h2⟩ := exists_limit (max #Ω ℵ₀)
  let A := μ.ord.ToType
  have tA : typeLT A = μ.ord := Ordinal.type_toType _
  have hΩ : typeLT Ω < μ.ord := Cardinal.lt_ord.mpr (by rw [Ordinal.card_type]; exact (le_max_left _ _).trans_lt h1)
  obtain ⟨c, hc⟩ := place_onto (A := A) (o := typeLT Ω) (by rw [tA]; exact hΩ)
  have e : Nonempty (Ω ≃o Iio c) := by
    obtain ⟨f⟩ := Ordinal.type_eq.mp (show typeLT Ω = typeLT (Iio c) from hc.symm.trans (type_below c).symm)
    exact ⟨OrderIso.ofRelIsoLT f⟩
  obtain ⟨e⟩ := e
  let U' : NormalMeasure (Iio c) := U.along e
  have l : LongC (place c) (typeLT A) := by rw [tA]; exact long_card ((le_max_right _ _).trans_lt h1) h2 (hc ▸ hΩ)
  obtain ⟨W, κ, d, a1, a2, a3, a4, a5, a6, -, a7, -⟩ := full_ptw U' l
  have cd := card_level a1
  have ck : κ.card ≤ ℵ₀ := (Ordinal.card_le_card a2.le).trans cd
  have cI : (Iio κ).Countable := by
    have : #(Iio κ) ≤ ℵ₀ := by rw [Cardinal.mk_Iio_ordinal, ← Cardinal.lift_aleph0.{u+1, u}]; exact Cardinal.lift_le.mpr ck
    exact Cardinal.mk_le_aleph0_iff.mp this
  have k0 : 0 < κ := by
    refine pos_iff_ne_zero.mpr fun k => ?_
    have h3 := kap_big a4 (pos_of_gt a2)
    rw [k] at h3
    exact a4.empty (by simpa using h3)
  refine ⟨W, κ, d, a2, cd, a1, a3, a4, a5, a6, a7, fun A _ _ c hc => ⟨fun M => not_countable M ?_⟩, empty_inter a4 cI k0⟩
  have : #(Iio c) = κ.card := by rw [← hc, ← type_below c]; exact (Ordinal.card_type (α := Iio c) (· < ·)).symm
  exact Cardinal.mk_le_aleph0_iff.mp (this.le.trans ck)

end LogicUnity.CrossRepo.MainCoitPart
