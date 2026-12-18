import LogicUnity.CrossRepo.DotBuchholzWilkenTop
import LogicUnity.CrossRepo.HeightThetaTwoLevel
import LogicUnity.CrossRepo.HeightWitnessSplit

namespace LogicUnity.CrossRepo.DotBuchholzWilken
open Ordinal Order Wilken2021
open scoped Ordinal

theorem d_zero_eq_epsilon : d 0 = ε_ (0 : O) := by
  rw [←top_thetaSup_eq stdLadder (v:=0) (c:=0) (by simp)]
  exact HeightWitnessSplit.thetaSup_std_one_zero_eq_eps0

theorem finite_base_agreement : DotBuchholzReference.index (DotBuchholzReference.level 0) =
    thetaSup stdΩ 1 0 := by
  rw [index_level_exact stdLadder stdΩ_zero 0,
    top_psi_plateau stdLadder (v:=0) (c:=0) (by simp)
      (d_lt_next stdLadder (v:=0) (c:=0) (by simp)).le]
  exact (top_thetaSup_eq stdLadder (v:=0) (c:=0) (by simp)).symm

theorem standard_fresh_step :
    psi stdΩ 2 0 (stdΩ 1+1) = ε_ (0 : O) * ω := by
  rw [(fresh_high_step stdLadder (v:=0) (c:=0) (by simp)).2,d_zero_eq_epsilon]

/-- Even in the first nontrivial finite cut the input-preserving
translation is false. The ordinal comparison of the cuts has to move
arguments, not merely swap the names of the collapse operators. -/
theorem no_literal_theta_substitution :
    psi stdΩ 2 0 (stdΩ 1+1) < theta stdΩ 2 0 (stdΩ 1+1) := by
  have one : (1 : O)<ε_ 0 := one_lt_omega0.trans (omega0_lt_epsilon 0)
  have q : theta stdΩ 2 0 (stdΩ 1+1) = ε_ (1 : O) := by
    simpa only [stdΩ_one] using (HeightThetaTwoLevel.theta_std_two_zero_Omega1_add_eq_eps (α:=1) one)
  rw [standard_fresh_step,q,←omega0_opow_epsilon 0,←opow_add_one]
  have H : IsSuccLimit (ε_ (1 : O)) := by
    rw [←omega0_opow_epsilon 1]
    exact isSuccLimit_opow_left isSuccLimit_omega0 (zero_lt_one.trans (one_lt_omega0.trans
      (omega0_lt_epsilon 1))).ne'
  have l : ε_ (0 : O)<ε_ (1 : O) := by rw [epsilon_eq_deriv,epsilon_eq_deriv]; exact (deriv_strictMono (fun a : O => ω^a)) zero_lt_one
  have m : ε_ (0 : O)+1<ε_ (1 : O) := by simpa only [succ_eq_add_one] using H.succ_lt l
  exact ((isNormal_opow one_lt_omega0).strictMono m).trans_eq (omega0_opow_epsilon 1)

#print axioms finite_base_agreement
#print axioms no_literal_theta_substitution
end LogicUnity.CrossRepo.DotBuchholzWilken
