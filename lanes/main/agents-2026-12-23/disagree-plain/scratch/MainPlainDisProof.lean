import LogicUnity.CrossRepo.RoadCrossRootMainPlainDis
import LogicUnity.CrossRepo.RoadCrossRootMainPlainMoreProof
import LogicUnity.CrossRepo.RoadCrossRootMainCoitDisCtb

/-!
# The statements of `RoadCrossRootMainPlainDis` are theorems

`agree_from_plus`, `disagree_almost_all`, `disagree_somewhere`, `disagree_countable`.
-/

namespace LogicUnity.CrossRepo.PlainMeas
open Set Ordinal Cardinal
open MainCoitPart (place place_onto kapL NormalAt Ample ample_iff ofZ)
open MainCoitPart.Rel (Lev)
open MainCoitPart.Sam (SmL)

set_option autoImplicit false

universe u

theorem agree_from_plus : AgreeFromPlus.{u} := fun _ _ _ _ _ l l' h h' y hy _ => (same_of_plus one_measure_plus l l' h h').2.1 y hy

theorem small_at {V : Set ZFSet.{u}} {κ d : Ordinal.{u}} (s : SmL V κ d) : SmallAt V κ d := by
  refine ⟨s.lt, s.card, (ample_iff (pos_of_gt s.lt)).mp s.ample, (normal_iff V κ d).mpr s.normal, fun K hK W _ _ N j hN => ?_⟩
  have t : typeLT d.ToType = d := type_toType _
  obtain ⟨c, hc⟩ := place_onto (A := d.ToType) (s.lt.trans_eq t.symm)
  have hE : Ample (typeLT d.ToType) := by rw [t]; exact s.ample
  have H : NormalAt V (place c) (typeLT d.ToType) := by rw [hc, t]; exact s.normal
  have key : ∀ X, X = Lev V (typeLT d.ToType) → ∀ K : (on X V).M, K.1 = κ.toZFSet → ∀ j : (on X V).M → N.M, IsIterate (S₀ := on X V) K W N j → WellFounded N.E := by
    rintro _ rfl K hK j hN
    obtain rfl := kapL_eq hE hc K hK
    obtain ⟨i, -⟩ := iterate_siter hE H W hN
    exact MainCoitPart.Str.Iso.wf i.symm (s.wf d.ToType c hE H t hc W)
  exact key (L V d) (by rw [L_eq, t]) K hK j hN

theorem disagree_of {κ d d' : Ordinal.{u}} {V V' : Set ZFSet.{u}} (s : SmL V κ d) (s' : SmL V' κ d') {y : ZFSet.{u}} (h : MainCoitPart.Dis.Dgr V d V' d' y) : Disagree κ :=
  ⟨V, V', d, d', y, small_at s, small_at s', by rw [L_eq]; exact h.1, by rw [L_eq]; exact h.2.1, h.2.2⟩

theorem exists_place (κ : Ordinal.{u}) : ∃ (A : Type u) (_ : LinearOrder A) (_ : WellFoundedLT A) (c : A), place c = κ := by
  have t : typeLT (Order.succ κ).ToType = Order.succ κ := type_toType _
  obtain ⟨c, hc⟩ := place_onto (A := (Order.succ κ).ToType) ((Order.lt_succ κ).trans_eq t.symm)
  exact ⟨_, _, inferInstance, c, hc⟩

theorem disagree_almost_all : DisagreeAlmostAll.{u} := by
  intro κ₀ V₀ h
  obtain ⟨A, _, _, c, rfl⟩ := exists_place κ₀
  have k := MainCoitPart.Dis.levels_disagree_ae h.measure
  have k := (mem_measure h _).mp k
  refine h.mono (h.and k (h.tail ω h.omega_lt)) ?_
  rintro ξ l ⟨⟨x, hx, e⟩, hω⟩
  obtain ⟨W, d, W', d', s, s', -, -, y, k⟩ := hx
  rw [show place x = ξ from (MainCoitPart.Sam.place_iso (OrderIso.refl (Iio c)) x).symm.trans e] at s s'
  exact ⟨hω.le, disagree_of s s' k⟩

theorem disagree_somewhere : DisagreeSomewhere.{u} := fun κ₀ V₀ h => h.exists (disagree_almost_all κ₀ V₀ h)

theorem disagree_countable : DisagreeCountable.{u} := by
  rintro ⟨κ₀, V₀, h⟩
  obtain ⟨A, _, _, c, rfl⟩ := exists_place κ₀
  obtain ⟨ξ, h1, h2, W, d, W', d', s, s', -, -, y, k⟩ := MainCoitPart.Dis.levels_disagree_countable h.measure
  exact ⟨ξ, h1.le, h2, disagree_of s s' k⟩

end LogicUnity.CrossRepo.PlainMeas
