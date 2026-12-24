import LogicUnity.CrossRepo.RoadCrossRootMainCoitCldStep

/-!
# Examples: a closed δ that is not a limit of closed ordinals, and a δ that is not closed

`exists_at`: from a normal measure on Ω, for each δ > type(Ω) with ω·δ = δ there is V, normal on κ = type(Ω) for the sets and functions in L_δ[V], such that all iterated ultrapowers of
(L_δ[V], ∈, V) along well-orders are well-founded. `exists_closed`: δ can be closed, larger than a given ordinal and not a limit of closed ordinals. `exists_near`: δ = κ + ω^ω is possible; it is not
closed.
-/

namespace LogicUnity.CrossRepo.MainCoitPart.Dir.Cld
open Set Ordinal FirstOrder Cardinal
open Rel Str Cert

set_option autoImplicit false
set_option linter.unusedSectionVars false

universe u

theorem exists_at {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω] (U : SubtleOmega.NormalMeasure Ω) {δ : Ordinal.{u}} (hδ : Omc δ) (l : typeLT Ω < δ) :
    ∃ (A : Type u) (_ : LinearOrder A) (_ : WellFoundedLT A) (c : A) (V : Set ZFSet.{u}), typeLT A = δ ∧ place c = typeLT Ω ∧ NormalAt V (place c) (typeLT A) ∧
      ∀ (W : Type u) [LinearOrder W] [WellFoundedLT W], ∃ N : Str.{u+1}, IterOf (S₀ := levS A V) (kp V c) W N ∧ WellFounded N.E := by
  let A := δ.ToType
  have eA : typeLT A = δ := type_toType δ
  have hE : Omc (typeLT A) := by rw [eA]; exact hδ
  have hΩ : typeLT Ω < typeLT A := by rw [eA]; exact l
  obtain ⟨c, hc⟩ := place_onto hΩ
  have iso : Nonempty (Ω ≃o Iio c) := by
    have : typeLT Ω = typeLT (Iio c) := hc.symm.trans (by rfl)
    obtain ⟨i⟩ := type_eq.mp this
    exact ⟨OrderIso.ofRelIsoLT i⟩
  obtain ⟨i⟩ := iso
  let U' := mapU U i
  refine ⟨A, inferInstance, inferInstance, c, ofZ U', eA, hc, normalAt_ofZ U' _, fun W _ _ => ?_⟩
  have k := iter_iterOf hE (normalAt_ofZ U' (typeLT A)) W
  exact ⟨_, k, wf_measure hE U' W k⟩

/-- ω^(ω^(b+1)) is closed and not a limit of closed ordinals. -/
theorem closed_succ (b : Ordinal.{u}) : b < ω ^ (ω ^ Order.succ b) ∧ Closed (ω ^ (ω ^ Order.succ b)) ∧ ¬ LimC (ω ^ (ω ^ Order.succ b)) := by
  have w := one_lt_omega0.{u}
  refine ⟨?_, closed_opow.mpr ⟨_, Order.bot_lt_succ b, rfl⟩, fun h => ?_⟩
  · exact (Order.lt_succ b).trans_le ((Ordinal.right_le_opow _ w).trans (Ordinal.right_le_opow _ w))
  · obtain ⟨a, la, e⟩ := limC_iff.mp h
    have e := (Ordinal.opow_right_inj w).mp ((Ordinal.opow_right_inj w).mp e)
    exact absurd (e ▸ la) (Order.not_isSuccLimit_succ b)

/-- **Example with a closed δ that is not a limit of closed ordinals.** -/
theorem exists_closed {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω] (U : SubtleOmega.NormalMeasure Ω) (a : Ordinal.{u}) :
    ∃ (A : Type u) (_ : LinearOrder A) (_ : WellFoundedLT A) (c : A) (V : Set ZFSet.{u}), a < typeLT A ∧ Closed (typeLT A) ∧ ¬ LimC (typeLT A) ∧ Omc (typeLT A) ∧
      place c = typeLT Ω ∧ NormalAt V (place c) (typeLT A) ∧
      ∀ (W : Type u) [LinearOrder W] [WellFoundedLT W], ∃ N : Str.{u+1}, IterOf (S₀ := levS A V) (kp V c) W N ∧ WellFounded N.E := by
  obtain ⟨h1, h2, h3⟩ := closed_succ (max a (typeLT Ω))
  obtain ⟨A, i1, i2, c, V, e, h4, h5, h6⟩ := exists_at U (omc_of_closed h2) ((le_max_right _ _).trans_lt h1)
  exact ⟨A, i1, i2, c, V, by rw [e]; exact (le_max_left _ _).trans_lt h1, by rw [e]; exact h2, by rw [e]; exact h3, by rw [e]; exact omc_of_closed h2, h4, h5, h6⟩

/-- κ + ω^ω has the property. -/
theorem omc_near (κ : Ordinal.{u}) : Omc (κ + ω ^ (ω : Ordinal.{u})) := by
  have p : (0 : Ordinal.{u}) < ω ^ (ω : Ordinal.{u}) := opow_pos _ omega0_pos
  have lt (k : ℕ) : (ω : Ordinal.{u}) ^ k < ω ^ (ω : Ordinal.{u}) := by rw [← opow_natCast]; exact (Ordinal.opow_lt_opow_iff_right one_lt_omega0).mpr (natCast_lt_omega0 k)
  refine omc_iff.mpr ⟨p.trans_le (le_add_left le_rfl), fun x hx k => ?_⟩
  rcases le_total x κ with l | l
  · exact (add_le_add_left l _).trans_lt ((add_lt_add_iff_left κ).mpr (lt k))
  · obtain ⟨r, rfl⟩ := exists_add_of_le l
    rw [add_assoc, add_lt_add_iff_left]
    exact Ordinal.isPrincipal_add_omega0_opow ω ((add_lt_add_iff_left κ).mp hx) (lt k)

/-- **Example with δ = κ + ω^ω.** -/
theorem exists_near {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω] (U : SubtleOmega.NormalMeasure Ω) :
    ∃ (A : Type u) (_ : LinearOrder A) (_ : WellFoundedLT A) (c : A) (V : Set ZFSet.{u}), typeLT A = typeLT Ω + ω ^ (ω : Ordinal.{u}) ∧ place c = typeLT Ω ∧
      NormalAt V (place c) (typeLT A) ∧
      ∀ (W : Type u) [LinearOrder W] [WellFoundedLT W], ∃ N : Str.{u+1}, IterOf (S₀ := levS A V) (kp V c) W N ∧ WellFounded N.E :=
  exists_at U (omc_near _) (lt_add_of_pos_right _ (opow_pos _ omega0_pos))

end LogicUnity.CrossRepo.MainCoitPart.Dir.Cld
