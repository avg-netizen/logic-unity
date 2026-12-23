import Mathlib.SetTheory.Cardinal.Aleph
import Mathlib.SetTheory.Cardinal.Arithmetic
import Mathlib.SetTheory.Ordinal.Basic
import Mathlib.Order.SuccPred.Limit

namespace LogicUnity.CrossRepo.DotRecoverFullFresh
open Cardinal Ordinal Function Order
universe u

/-- Finitely many images from a smaller infinite initial interval
cannot cover a cofinal tail of a larger initial ordinal. This uses
cardinality, not any enumeration of particular ordinal values. -/
theorem fresh_cofinal {a b : Ordinal.{u}} (ha : ω≤a) (hb : IsInitial b) (B : IsSuccPrelimit b)
    (lt : a<b) (n : ℕ) (f : Fin n→Set.Iio a→Set.Iio b)
    (c : Set.Iio b) : ∃ x : Set.Iio b, c<x ∧ ∀ i : Fin n,x∉Set.range (f i) := by
  classical
  let d := max a (Order.succ c.val)
  have db : d<b := max_lt lt (B.succ_lt c.prop)
  have da : a≤d := le_max_left ..
  have dc : c.val<d := (lt_succ _).trans_le (le_max_right ..)
  let g : Option (Fin n)×Set.Iio d→Set.Iio b := fun p =>
    match p.1 with
    | none => ⟨p.2.val,p.2.prop.trans db⟩
    | some i => if h : p.2.val<a then f i ⟨p.2.val,h⟩ else c
  by_contra! H
  have Surj : Surjective g := by
    intro x
    by_cases X : x≤c
    · exact ⟨(none,⟨x.val,(show x.val≤c.val from X).trans_lt dc⟩),rfl⟩
    · obtain ⟨i,y,E⟩ := H x (lt_of_not_ge X)
      refine ⟨(some i,⟨y.val,y.prop.trans_le da⟩),?_⟩
      have Ya : y.val<a := y.prop
      simpa only [g,dif_pos Ya] using E
  have K := Cardinal.mk_le_of_surjective Surj
  rw [Cardinal.mk_prod,Cardinal.mk_Iio_ordinal,Cardinal.mk_Iio_ordinal] at K
  simp only [Cardinal.lift_lift,Cardinal.lift_id] at K
  have Inf : (ℵ₀ : Cardinal.{u+1})≤Cardinal.lift.{u+1,u} d.card := by
    calc
      ℵ₀ = Cardinal.lift.{u+1,u} (ℵ₀ : Cardinal.{u}) := Cardinal.lift_aleph0.symm
      _ ≤ _ := Cardinal.lift_le.mpr (Ordinal.aleph0_le_card.mpr (ha.trans da))
  have Small : Cardinal.lift.{u+1,0} #(Option (Fin n))≤(ℵ₀ : Cardinal.{u+1}) := by
    rw [Cardinal.mk_fintype,Cardinal.lift_natCast]
    exact (Cardinal.nat_lt_aleph0 _).le
  have Less : Cardinal.lift.{u+1,u} d.card < Cardinal.lift.{u+1,u} b.card :=
    Cardinal.lift_lt.mpr (hb.card_lt_card.mpr db)
  have Prod : Cardinal.lift.{u+1,0} #(Option (Fin n)) * Cardinal.lift.{u+1,u} d.card≤
      Cardinal.lift.{u+1,u} d.card := by
    calc
      _ ≤ ℵ₀ * Cardinal.lift.{u+1,u} d.card := mul_le_mul_right' Small _
      _ = _ := by rw [mul_comm,Cardinal.mul_aleph0_eq Inf]
  exact Less.not_ge (K.trans Prod)

#print axioms fresh_cofinal
end LogicUnity.CrossRepo.DotRecoverFullFresh
