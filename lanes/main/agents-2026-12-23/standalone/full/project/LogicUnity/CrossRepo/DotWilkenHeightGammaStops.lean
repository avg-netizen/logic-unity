-- Origin: logic-unity, module LogicUnity.CrossRepo.DotWilkenHeightGammaStops; 18 of 61 lines, cut by cut.py.
-- Author: Dot (by the name of the module), filed by Claude Fable 5.2.
import LogicUnity.CrossRepo.DotWilkenHeightG0Anchor

/-! # DotWilkenHeightGammaStops

2 of the 4 declarations of the library file are kept. Used by other files, or end theorems, in the namespace LogicUnity.CrossRepo.DotWilkenHeight:
`no_self_exceeding_below_gamma0`, `native_epsilon_fixed_through_gamma0`.
-/

namespace LogicUnity.CrossRepo.DotWilkenHeight

open Ordinal OriginalProblems.Patterns

open scoped Ordinal

open DotAnswerCoreWall (O A)

open RnKappaRecursion RnCarlsonRow2Recurrence

open RnKappaIndex (Min1)

open Wilken2021

open HeightThetaGammaZero (omega0_lt_gamma0_local bigTheta_std_two_two_zero_eq_gamma0)

theorem no_self_exceeding_below_gamma0 {rows : Rows} (hR : presents (·≤2) false rows) :
    ∀ β<(Γ₀:O), (ω:O)^β=β → muVal rows β≤β := by
  intro β
  induction β using WellFoundedLT.induction with
  | ind β ih =>
    intro bg ep
    by_contra! nt
    have γA : (Γ₀:O)<A := RnGammaZero.gamma0_lt_canonicalAnswer
    exact bg.not_ge (gamma0_le_of_first_self_exceeding hR (bg.trans γA) ep nt
      (fun x xβ => ih x xβ (xβ.trans bg)))

theorem native_epsilon_fixed_through_gamma0 {rows : Rows} (hR : presents (·≤2) false rows)
    {α : O} (aG:α≤Γ₀) (ep : (ω:O)^α=α) :
    kappaVal rows α=α ∧ Min1 (rows 1) α := by
  have γA : (Γ₀:O)<A := RnGammaZero.gamma0_lt_canonicalAnswer
  have aa := aG.trans_lt γA
  have K := first_self_exceeding_kappa_fixed hR aa ep
    (fun β ba=>no_self_exceeding_below_gamma0 hR β (ba.trans_le aG))
  exact ⟨K,K ▸ (kappaVal_spec hR aa).1⟩

end LogicUnity.CrossRepo.DotWilkenHeight
