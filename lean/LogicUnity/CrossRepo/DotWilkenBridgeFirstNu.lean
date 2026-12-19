import LogicUnity.CrossRepo.DotWilkenBridgeFirstBandTails
import LogicUnity.CrossRepo.Wilken2021W71UniformFirstBand

namespace LogicUnity.CrossRepo.DotWilkenBridgeFirstNu
open Ordinal OriginalProblems.Patterns
open scoped Ordinal
open DotAnswerCoreWall (O A admissible_epsilon)
open RnKappaRecursion RnCarlsonRow2Recurrence DotWilkenHeight
open DotWilkenBridgeFirstBandTails DotWilkenBridgeFirstVeblenBand DotWilkenBridgeOmegaTerminal
open RnQ2DirectUpper (unit)
open Wilken2021 (muBase)
open Wilken2021W54TrackingEvaluation (coreOps)
open Wilken2021W71UniformFirstBand (F actual_nu_whole_first_band mu_full_band)

theorem native_nu_full_at_mu_omega {R : Rows} (hR : presents (·≤2) false R)
    {a b : O} (aa : a<A) (ep : (ω:O)^a=a) (μ : muVal R a=ω) (hb : b≤ω) :
    nuVal R a b=kappaVal R a*(1+b) := by
  rcases hb.eq_or_lt with rfl|lt
  · rw [native_nu_omega_exact hR aa ep μ,one_add_omega0]
  obtain ⟨n,rfl⟩ := lt_omega0.1 lt
  obtain ⟨a1,ai⟩ := admissible_epsilon ep
  induction n with
  | zero => simp [nuVal_zero hR a1 aa ai]
  | succ n IH =>
    have B : (n:O)<muVal R a := (natCast_lt_omega0 n).trans_eq μ.symm
    have L : lh2 R (nuVal R a (n:O))=nuVal R a (n:O) := by
      cases n with
      | zero => simpa only [Nat.cast_zero,nuVal_zero hR a1 aa ai] using lh2_nuVal_zero hR a1 aa ai
      | succ j =>
        rw [Nat.cast_succ]
        exact lh2_nuVal_succ_eq_self hR a1 aa ai ((lt_add_one _).trans B)
    rw [Nat.cast_succ,nuVal_succ_eq_lh2_add_kappa hR a1 aa ai B,L,IH (natCast_lt_omega0 n).le (natCast_lt_omega0 n),←add_assoc,mul_add_one]

/-- Equality of the actual ν functions throughout their whole
admissible initial band, not just equality of the cutoff μ. -/
theorem native_wilken_nu_full_first_band {R : Rows} (hR : presents (·≤2) false R)
    {i b : O} (hi : i<F) (hb : b≤muBase 1 (ε_ i)) :
    nuVal R (ε_ i) b=coreOps.nu [ε_ i] b := by
  have H := (veblen_right_strictMono 1 hi).trans_eq
    (Wilken2021W68SecondVeblenBand.D_eq_phi20 ▸ Wilken2021W68SecondVeblenBand.D_epsilon_fixed)
  have ea : (ε_ i : O)<A := H.trans first_veblen_lt_answer
  have ep := omega0_opow_epsilon i
  have M := native_mu_eq_omega_below_phi_two hR H ep
  have K := kappa_fixed_below_first_veblen hR H.le ep
  have bω := hb.trans_eq (mu_full_band hi)
  exact ((native_nu_full_at_mu_omega hR ea ep M bω).trans
    (congrArg (·*(1+b)) K)).trans (actual_nu_whole_first_band hi bω).symm

set_option pp.fullNames true in
#print axioms native_nu_full_at_mu_omega
set_option pp.fullNames true in
#print axioms native_wilken_nu_full_first_band
end LogicUnity.CrossRepo.DotWilkenBridgeFirstNu
