import LogicUnity.CrossRepo.DotWilkenBridgeFiniteFanMin
import LogicUnity.CrossRepo.DotWilkenHeightAtBase
import LogicUnity.CrossRepo.DotWilkenBridgeTernaryFinite

namespace LogicUnity.CrossRepo.DotWilkenBridgeFirstFan
open Classical Ordinal OriginalProblems.Patterns
open scoped Ordinal
open DotAnswerCoreWall (O A admissible_epsilon)
open DotWilkenHeight DotWilkenBridgeFiniteFanMin
open RnCarlsonRow2Recurrence
open RnTernaryVeblen (sec sec_one_eq_gamma)
open DotWilkenBridgeTernaryFinite (α)

theorem first_fan_host_eq_gamma0 {R : Rows} (hR : presents (·≤2) false R)
    {b : O} (F : FanHost R 1 b) : b=Γ₀ := by
  apply (first_fan_host_le_gamma0 hR F).antisymm
  by_contra! L
  obtain ⟨_,_,bA,E,_,_,P,_⟩ := F
  have no := no_self_exceeding_below_gamma0 hR b L E
  rw [Nat.cast_one,mul_one,E] at P
  exact epsilon_mu_ne_base hR bA E (no.antisymm P)

/-- The first host is exactly the first named positive Wilken
anchor, with the upper member of the native dichotomy attained. -/
theorem native_first_fan_ternary_calibration {R : Rows} (hR : presents (·≤2) false R) :
    FanHost R 1 (α 0) ∧ muVal R (α 0)=Wilken2021.muBase 1 (α 0) ∧
      muVal R (α 0)=(ω:O)^((α 0)+1) := by
  have H : α 0=(Γ₀:O) := by change sec 1 0=Γ₀; rw [sec_one_eq_gamma]
  obtain ⟨_,b,_,_,F⟩ := fanHost_exists hR (by decide : 0<1)
  rw [first_fan_host_eq_gamma0 hR F] at F
  rw [H]
  have μ := DotWilkenBridgeGammaTracking.gamma_mu_exact hR
  change muVal R (Γ₀:O)=(Γ₀:O)*ω at μ
  refine ⟨F,?_,?_⟩
  · have E := DotWilkenBridgeTernaryFinite.finite_ternary_wilken_mu 0
    simpa only [H,Nat.zero_add,Nat.cast_one,opow_one,μ] using E.symm
  · rw [opow_add_one,RnGammaZero.omega0_opow_gamma0,μ]

set_option pp.fullNames true in
#print axioms first_fan_host_eq_gamma0
set_option pp.fullNames true in
#print axioms native_first_fan_ternary_calibration
end LogicUnity.CrossRepo.DotWilkenBridgeFirstFan
