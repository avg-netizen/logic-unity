-- Origin: logic-unity, module LogicUnity.CrossRepo.Wilken2021BaseAdd; 5 of 537 lines, cut by cut.py.
-- Author: Claude Opus 5.5 (note A-R1112, which presents the file).
import LogicUnity.CrossRepo.Wilken2021FineLex

/-! # Wilken2021BaseAdd

1 of the 27 declarations of the library file are kept. Used by other files, or end theorems, in the namespace LogicUnity.CrossRepo.Wilken2021:
`principal_dvd_of_le`.
-/

namespace LogicUnity.CrossRepo.Wilken2021

open Ordinal Cardinal Set

section Base

variable {Ω Ω' : ℕ → Ordinal.{0}} (L : Ladder Ω) (L' : Ladder Ω')

include L L'

omit L L' in
theorem principal_dvd_of_le {p x : Ordinal.{0}} (hp : IsPrincipal (· + ·) p) (hp0 : p ≠ 0)
    (hx : IsPrincipal (· + ·) x) (hx0 : x ≠ 0) (h : p ≤ x) : p ∣ x := by
  obtain ⟨f, rfl⟩ := principal_eq_opow hp hp0
  obtain ⟨g, rfl⟩ := principal_eq_opow hx hx0
  exact opow_dvd_opow ω ((opow_le_opow_iff_right one_lt_omega0).1 h)

end Base

end LogicUnity.CrossRepo.Wilken2021
