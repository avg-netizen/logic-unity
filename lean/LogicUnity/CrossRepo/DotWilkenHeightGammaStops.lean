import LogicUnity.CrossRepo.DotWilkenHeightGammaMu
import LogicUnity.CrossRepo.HeightWitnessSplit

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

theorem native_stops_gamma0 {rows : Rows} (hR : presents (·≤2) false rows) :
    RoadmapHeight.Stops rows (Γ₀:O) := by
  have epG := RnGammaZero.omega0_opow_gamma0
  have lg := epG ▸ RnCarlsonRecurrence.isSuccLimit_omega0_opow
    (zero_lt_one.trans (one_lt_omega0.trans omega0_lt_gamma0_local))
  have f : veblen 1 (Γ₀:O)=Γ₀ := by
    calc
      veblen 1 (Γ₀:O) = veblen 1 (veblen (Γ₀:O) 0) :=
        congrArg (veblen 1) (veblen_gamma_zero (0:O)).symm
      _ = veblen (Γ₀:O) 0 := veblen_veblen_of_lt (one_lt_omega0.trans omega0_lt_gamma0_local) 0
      _ = Γ₀ := veblen_gamma_zero 0
  apply HeightWitnessSplit.stops_of_cofinal_min1
  intro x xg
  let y := veblen 1 (x+1)
  have yg : y<Γ₀ := ((veblen_lt_veblen_iff_right.2 (lg.add_one_lt xg)) : y<veblen 1 Γ₀).trans_eq f
  have xy := (lt_add_one x).trans_le (right_le_veblen 1 (x+1))
  have pe : (ω:O)^y=y :=
    (veblen_zero_apply y).symm.trans (veblen_veblen_of_lt zero_lt_one (x+1))
  exact ⟨y,xy,yg,(native_epsilon_fixed_through_gamma0 hR yg.le pe).2⟩

theorem native_stops_at_wilken_gamma_collapse {rows : Rows} (hR : presents (·≤2) false rows) :
    RoadmapHeight.Stops rows (bigTheta stdΩ 2 2 0) := by
  rw [bigTheta_std_two_two_zero_eq_gamma0]
  exact native_stops_gamma0 hR

#print axioms no_self_exceeding_below_gamma0
#print axioms native_epsilon_fixed_through_gamma0
#print axioms native_stops_at_wilken_gamma_collapse
end LogicUnity.CrossRepo.DotWilkenHeight
