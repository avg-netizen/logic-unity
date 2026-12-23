import LogicUnity.CrossRepo.RoadCrossRootMainCoitAgreeUnique

/-!
# Two normal measures on κ

Ω is a well-order of type κ, W and W' are normal measures on Ω (countably complete ultrafilters, defined for all subsets). `zs W`: the subsets of κ in W, as sets.

`one_measure`: **L_d[W] = L_d[W'] for every ordinal d, and W and W' agree on the subsets of κ in L_d[W].**

So the hypotheses of `measure_unique` are met by each pair of normal measures on one κ, with δ = δ' any large cardinal number; and the conclusion then holds for all d.
-/

namespace LogicUnity.CrossRepo.MainCoitPart
open Set Ordinal FirstOrder Cardinal
open MainCoit (Stage clubs)
open SubtleOmega (NormalMeasure)
open Rel Str

set_option autoImplicit false
set_option linter.unusedSectionVars false

universe u v w

namespace Stg

/-- The iterates are well-founded for a normal measure on all subsets. -/
theorem ofZ_wf {A : Type u} [LinearOrder A] [WellFoundedLT A] {c : A} (hE : Ample (typeLT A)) (W : NormalMeasure (Iio c)) (I : Type u) [LinearOrder I] [WellFoundedLT I] :
    WellFoundedLT (OI hE (normalAt_ofZ W (typeLT A)) I) := by
  refine wf_ord hE _ I (siter_wf_of_common hE (normalAt_ofZ W (typeLT A)) I fun S hS => ?_)
  choose Y h1 _ h2 using hS
  have h3 (n) : Y n ∈ W.U := (mem_ofZ W (Y n)).mp (h2 n)
  obtain ⟨x, hx⟩ := W.U.nonempty_of_mem (W.countable Y h3)
  exact ⟨x, mem_iInter.mpr fun n => h1 n (mem_iInter.mp hx n)⟩

variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω]

/-- The subsets of κ in W, as sets. -/
def zs (W : NormalMeasure Ω) : Set ZFSet.{u} := {y | y ⊆ (typeLT Ω).toZFSet ∧ {x : Ω | (place x).toZFSet ∈ y} ∈ W.U}

/-- **Two normal measures on κ.** -/
theorem one_measure (W W' : NormalMeasure Ω) (d : Ordinal.{u}) : Lev (zs W) d = Lev (zs W') d ∧ ∀ y ∈ Lev (zs W) d, y ∈ zs W ↔ y ∈ zs W' := by
  let θ : Cardinal.{u} := Order.succ (2 ^ #Ω)
  let μ : Cardinal.{u} := max (Order.succ (max d.card ℵ₀)) (max (Order.succ (2 ^ θ)) (Order.succ #Ω))
  have hμ : ℵ₀ < μ := ((le_max_right _ _).trans_lt (Order.lt_succ _)).trans_le (le_max_left _ _)
  let A := μ.ord.ToType
  have tA : typeLT A = μ.ord := type_toType _
  have hE : Ample (typeLT A) := by rw [tA]; exact ample_card hμ
  have dA : d ≤ typeLT A := by
    rw [tA]; exact (lt_ord.mpr (((le_max_left _ _).trans_lt (Order.lt_succ _)).trans_le (le_max_left _ _))).le
  obtain ⟨c, hc⟩ := place_onto (A := A) (o := typeLT Ω) (by
    rw [tA, lt_ord, card_type]; exact (Order.lt_succ _).trans_le ((le_max_right _ _).trans (le_max_right _ _)))
  -- Ω as the part of A below c
  have lt (x : Ω) : place x < typeLT A := ((typein_lt_type _ x).trans_eq hc.symm).trans (typein_lt_type _ c)
  choose f hf using fun x : Ω => place_onto (A := A) (lt x)
  have fc (x : Ω) : f x < c := place_lt.mp (by rw [hf, hc]; exact typein_lt_type _ x)
  have fm : StrictMono fun x : Ω => (⟨f x, fc x⟩ : Iio c) := fun x y h => show f x < f y from place_lt.mp (by rw [hf, hf]; exact place_lt.mpr h)
  have fs : Function.Surjective fun x : Ω => (⟨f x, fc x⟩ : Iio c) := fun y => by
    obtain ⟨x, hx⟩ := place_onto (A := Ω) ((place_lt.mpr y.2).trans_eq hc)
    exact ⟨x, Subtype.ext (place_inj ((hf x).trans hx))⟩
  let e : Ω ≃o Iio c := StrictMono.orderIsoOfSurjective _ fm fs
  have ez (W : NormalMeasure Ω) : ofZ (W.along e) = zs W := by
    ext y
    change y ⊆ (place c).toZFSet ∧ {x : Ω | (place (f x)).toZFSet ∈ y} ∈ W.U ↔ y ⊆ (typeLT Ω).toZFSet ∧ _
    simp only [hf, hc]
  have cc : #(Iio c) = #Ω := (mk_congr e.toEquiv).symm
  have big : (Order.succ (2 ^ θ : Cardinal.{u})).ord ≤ typeLT A := by rw [tA]; exact ord_le_ord.mpr ((le_max_left _ _).trans (le_max_right _ _))
  have wf (W : NormalMeasure Ω) (a : Stage θ) := ofZ_wf hE (W.along e) (Iio a)
  have wf1 := wf W
  have wf2 := wf W'
  have s := measure_unique_explicit hE (normalAt_ofZ (W.along e) _) hE (normalAt_ofZ (W'.along e) _) rfl (θ := θ) (by rw [cc]) big big
  rw [ez, ez] at s
  exact ⟨s.2.2 d dA dA, fun y hy => s.2.1 y (lev_mono dA hy)⟩

end Stg
end LogicUnity.CrossRepo.MainCoitPart
