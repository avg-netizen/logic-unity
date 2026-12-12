import LogicUnity.CrossRepo.WideStoreControl
import Mathlib.SetTheory.Ordinal.Principal

/-! A uniform ceiling for the termination potential,
not a bound on the raw ranks at native terminals. -/
namespace LogicUnity.CrossRepo.WideStoreCeiling

open Ordinal Order
open LogicUnity.CrossRepo.WidePacketWord WideArchiveBudget WideStoreControl

noncomputable def cap : Ordinal.{0} := ω^(ω^(ω:Ordinal.{0}))

theorem omega_lt_weight_cap : (ω:Ordinal.{0})<ω^(ω:Ordinal.{0}) := by
  calc
    (ω:Ordinal.{0})=ω^(1:Ordinal.{0}) := (opow_one _).symm
    _<ω^(ω:Ordinal.{0}) := (opow_lt_opow_iff_right one_lt_omega0).mpr one_lt_omega0

theorem word_below : ∀ w : List ℕ,archiveWeight w<ω^(ω:Ordinal.{0})
  | [] => opow_pos _ omega0_pos
  | a::as => by
    change (ω:Ordinal.{0})^a+archiveWeight as<ω^(ω:Ordinal.{0})
    apply isPrincipal_add_omega0_opow
    · rw [←opow_natCast]
      exact (opow_lt_opow_iff_right one_lt_omega0).mpr (natCast_lt_omega0 a)
    · exact word_below as

theorem exponent_below (C : Cell) : C.power<ω^(ω:Ordinal.{0}) := by
  have mult : IsPrincipal (· * ·) ((ω:Ordinal.{0})^(ω:Ordinal.{0})) := by
    simpa only [opow_one] using (isPrincipal_mul_omega0_opow_opow (1:Ordinal.{0}))
  unfold Cell.power
  exact isPrincipal_add_omega0_opow _
    (mult omega_lt_weight_cap (word_below C.word))
    ((natCast_lt_omega0 C.mode.phase).trans omega_lt_weight_cap)

theorem tape_below : ∀ A : List Cell,tape A<cap
  | [] => opow_pos _ omega0_pos
  | C::Cs => by
    change C.charge+tape Cs<ω^(ω^(ω:Ordinal.{0}))
    apply isPrincipal_add_omega0_opow
    · exact (opow_lt_opow_iff_right one_lt_omega0).mpr (exponent_below C)
    · exact tape_below Cs

theorem budget_below {k : ℕ} (S : State k) : S.budget<cap := by
  have small : (ω:Ordinal.{0})<cap :=
    omega_lt_weight_cap.trans ((opow_lt_opow_iff_right one_lt_omega0).mpr omega_lt_weight_cap)
  unfold State.budget
  exact isPrincipal_add_omega0_opow _
    (isPrincipal_mul_omega0_opow_opow _ small (tape_below S.tokens))
    ((natCast_lt_omega0 S.links).trans small)

end LogicUnity.CrossRepo.WideStoreCeiling

#print axioms LogicUnity.CrossRepo.WideStoreCeiling.budget_below
