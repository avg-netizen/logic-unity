import LogicUnity.CrossRepo.RoadCrossRootMainPlainMix
import LogicUnity.CrossRepo.RoadCrossRootMainPlainDisProof
import LogicUnity.CrossRepo.RoadCrossRootMainCoitMixKap

/-!
# The statements of `RoadCrossRootMainPlainMix` are theorems

`disagree_at`, `disagree_with_measure`, `disagree_mixed`, `disagree_infinite`, `disagree_over_list`, `disagree_plus_many`.
-/

namespace LogicUnity.CrossRepo.PlainMeas
open Set Ordinal Cardinal
open MainCoitPart (place place_onto)
open MainCoitPart.Rel (Lev)
open MainCoitPart.Sam (SmL fam)
open MainCoitPart.Mix (Bad row mem_row)

set_option autoImplicit false

universe u

theorem type_below {A : Type u} [LinearOrder A] [WellFoundedLT A] (c : A) : typeLT (Iio c) = place c := rfl

theorem place_below {A : Type u} [LinearOrder A] [WellFoundedLT A] {c : A} (x : Iio c) : place x = place x.1 := (MainCoitPart.Sam.place_iso (OrderIso.refl (Iio c)) x).symm

theorem fam_measure {A : Type u} [LinearOrder A] [WellFoundedLT A] {c : A} {V : Set ZFSet.{u}} (h : NormalAll V (place c)) : fam h.measure = V := by
  refine Eq.trans ?_ (ofZ_measure h)
  ext y
  have : {x : Iio c | (place x).toZFSet ∈ y} = {x : Iio c | (place x.1).toZFSet ∈ y} := by ext x; simp only [mem_setOf_eq, place_below]
  constructor
  · rintro ⟨h1, h2⟩; exact ⟨h1, this ▸ h2⟩
  · rintro ⟨h1, h2⟩; exact ⟨h1, this.symm ▸ h2⟩

theorem differ_of {A : Type u} [LinearOrder A] [WellFoundedLT A] {c : A} {V : Set ZFSet.{u}} (h : NormalAll V (place c)) {W : Set ZFSet.{u}} {d : Ordinal.{u}} {y : ZFSet.{u}} (b : Bad h.measure W d y) : Differ (place c) W d y V := by
  have e := fam_measure h
  exact ⟨small_at b.small, by rw [L_eq]; exact b.mem, by rw [L_eq, ← e]; exact b.memV, b.big, by rw [← e]; exact b.not⟩

theorem disagree_at : DisagreeAt.{u} := by
  rintro κ ⟨V, h⟩
  obtain ⟨A, _, _, c, rfl⟩ := exists_place κ
  obtain ⟨W, d, W', d', s, s', y, k⟩ := MainCoitPart.Mix.disagree_kap h.measure
  exact disagree_of s s' k

theorem disagree_with_measure : DisagreeWithMeasure.{u} := by
  intro κ V h
  obtain ⟨A, _, _, c, rfl⟩ := exists_place κ
  obtain ⟨W, d, y, b⟩ := MainCoitPart.Mix.disagree_measure h.measure
  exact ⟨W, d, y, differ_of h b⟩

theorem disagree_mixed : DisagreeMixed.{u} := by
  intro κ d' V V₀ h l h'
  obtain ⟨W, d, y, k⟩ := disagree_with_measure κ V₀ h
  have ld : d < (Order.succ κ.card).ord := lt_ord.mpr (Order.lt_succ_iff.mpr k.small.card)
  have p := one_measure_plus κ V₀ V (all_levels κ V₀ h _) (h'.anti l) d
  have m : y ∈ L V d := p.1 ▸ k.mem'
  exact ⟨W, d, y, ⟨k.small, k.mem, m, k.large, fun q => k.not ((p.2 y k.mem').mpr q)⟩, ld.trans_le l, L_mono (ld.le.trans l) m⟩

theorem disagree_infinite : DisagreeInfinite.{u} := by
  intro κ V h
  obtain ⟨A, _, _, c, rfl⟩ := exists_place κ
  obtain ⟨W, d, y, h1, h2⟩ := MainCoitPart.Mix.disagree_infinite h.measure
  exact ⟨W, d, y, fun n => differ_of h (h1 n), fun m n l => ⟨by rw [L_eq]; exact (h2 m n l).2.1, (h2 m n l).2.2.2⟩⟩

theorem cut_row {S : ZFSet.{u}} {κ a : Ordinal.{u}} : cut κ (fun ξ => ZFSet.pair a.toZFSet ξ.toZFSet ∈ S) = row S κ a := by
  ext z
  rw [mem_row, mem_cut]
  constructor
  · rintro ⟨ξ, l, rfl, h⟩; exact ⟨Ordinal.toZFSet_mem_toZFSet_iff.mpr l, h⟩
  · rintro ⟨h1, h2⟩
    obtain ⟨ξ, l, rfl⟩ := Ordinal.mem_toZFSet_iff.mp h1
    exact ⟨ξ, l, rfl, h2⟩

theorem disagree_over_list : DisagreeOverList.{u} := by
  intro κ e V h S hS sub rows
  obtain ⟨A, _, _, c, rfl⟩ := exists_place κ
  have L : Order.IsSuccLimit (place c) := by
    obtain ⟨θ, -, hθ, eθ⟩ := MainCoitPart.Dis.fam_card h.measure
    have := isSuccLimit_ord hθ.le
    rw [eθ] at this; exact this
  obtain ⟨W, d, y, b, R⟩ := MainCoitPart.Mix.disagree_list h.measure (S := S) (fun s hs => by
    obtain ⟨x, h1, z, h2, rfl⟩ := ZFSet.mem_prod.mp (sub hs)
    exact MainCoitPart.Dis.pair_rank L (MainCoitPart.Mix.rank_mem_ord h1) (MainCoitPart.Mix.rank_mem_ord h2)) (E := e) (by rw [fam_measure h, ← L_eq]; exact hS)
    (fun a ha => by rw [fam_measure h]; exact cut_row (κ := place c) ▸ rows a ha)
  refine ⟨W, d, y, differ_of h b, fun a ha => ?_⟩
  rw [cut_row, L_eq]; exact R a ha

theorem disagree_plus_many : DisagreePlusMany.{u} := by
  classical
  intro κ V h H
  obtain ⟨A, _, _, c, rfl⟩ := exists_place κ
  obtain ⟨W, d, y, h1, h2⟩ := MainCoitPart.Mix.disagree_succ h.measure (fun S hS => by
    obtain ⟨e, he⟩ := H S hS
    exact ⟨e, by rw [fam_measure h, ← L_eq]; exact he⟩)
  have e : (Order.succ (place c).card).ord = typeLT (Order.succ #(Iio c)).ord.ToType := by rw [type_toType, MainCoitPart.Stg.card_place]
  have ex (i : Ordinal.{u}) : ∃ k : Set ZFSet.{u} × Ordinal.{u} × ZFSet.{u}, ∀ q : (Order.succ #(Iio c)).ord.ToType, place q = i → k = ⟨W q, d q, y q⟩ := by
    by_cases l : i < typeLT (Order.succ #(Iio c)).ord.ToType
    · obtain ⟨q, rfl⟩ := place_onto l
      exact ⟨_, fun q' hq => by rw [typein_injective (· < ·) hq]⟩
    · exact ⟨⟨∅, 0, ∅⟩, fun q hq => absurd (hq ▸ typein_lt_type _ q) l⟩
  choose k hk using ex
  refine ⟨fun i => (k i).1, fun i => (k i).2.1, fun i => (k i).2.2, fun i hi => ?_, fun i j l hj => ?_⟩
  · obtain ⟨q, rfl⟩ := place_onto (hi.trans_eq e)
    simp only [hk _ q rfl]
    exact differ_of h (h1 q)
  · obtain ⟨q', rfl⟩ := place_onto (hj.trans_eq e)
    obtain ⟨q, rfl⟩ := place_onto ((l.trans hj).trans_eq e)
    simp only [hk _ q rfl, hk _ q' rfl]
    have := h2 q q' (MainCoitPart.place_lt.mp l)
    exact ⟨by rw [L_eq]; exact this.2.1, this.2.2.2⟩

end LogicUnity.CrossRepo.PlainMeas
