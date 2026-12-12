import LogicUnity.CrossRepo.OrdinarySpectrum
import Proofs.Dec8.IV6EpsilonDoubleGlobal

/-! Arithmetic of the intervals used to match short epsilon caps. -/
namespace LogicUnity.CrossRepo
open Ordinal Order OriginalProblems.Patterns Proofs.N27 Proofs.N61 Proofs.Dec8
open scoped Ordinal Classical
private abbrev O := Ordinal.{0}

private theorem power_dvd_add (a : O) {d : O} (hd : 0<d) (l : O) :
    (ω:O)^l ∣ a+d ↔ (ω:O)^l ∣ d := by
  let b : O := ω^l
  have h := isPrincipal_add_omega0_opow l
  have m : a%b < b := Ordinal.mod_lt _ (opow_pos _ omega0_pos).ne'
  have e : a+d = b*(a/b)+(a%b+d) := by rw [←add_assoc,Ordinal.div_add_mod]
  change b ∣ a+d ↔ b ∣ d
  rw [e,Ordinal.dvd_add_iff (dvd_mul_right b (a/b))]
  rcases lt_or_ge d b with lt|le
  · have sm : a%b+d < b := h m lt
    exact iff_of_false (fun H=>sm.not_ge (Ordinal.le_of_dvd (hd.trans_le le_add_self).ne' H))
      (fun H=>lt.not_ge (Ordinal.le_of_dvd hd.ne' H))
  rw [h.add_eq_right_of_le m le]

theorem trailing_add_pos (a : O) {d : O} (hd : 0<d) :
    trailingPower (a+d)=trailingPower d := by
  have pos : 0<a+d := hd.trans_le le_add_self
  exact le_antisymm ((powOmega_dvd_trailingPower_iff hd _).mp
    ((power_dvd_add a hd _).mp ((powOmega_dvd_trailingPower_iff pos _).mpr le_rfl)))
    ((powOmega_dvd_trailingPower_iff pos _).mp
    ((power_dvd_add a hd _).mpr ((powOmega_dvd_trailingPower_iff hd _).mpr le_rfl)))

theorem trailing_below {d l : O} (hd : 0<d) (dl : d<(ω:O)^l) : trailingPower d<l :=
  (Ordinal.isNormal_opow one_lt_omega0).strictMono.lt_iff_lt.mp
    ((Ordinal.le_of_dvd hd.ne' ((powOmega_dvd_trailingPower_iff hd _).mpr le_rfl)).trans_lt dl)

theorem add_power_le_of_trailing {s a l : O} (sa : s<a) (hl : trailingPower a=l) :
    s+(ω:O)^l ≤ a := by
  have e := Ordinal.add_sub_cancel_of_le sa.le
  have pos : 0 < a-s := by
    by_contra! h
    rw [nonpos_iff_eq_zero.mp h,add_zero] at e
    exact sa.ne e
  have le : (ω:O)^l ≤ a-s := by
    by_contra! h
    exact (trailing_below pos h).ne ((trailing_add_pos s pos).symm.trans
      ((congrArg trailingPower e).trans hl))
  exact ((isNormal_add_right s).monotone le).trans_eq e

end LogicUnity.CrossRepo
