import LogicUnity.CrossRepo.WilkenBridgeNestedForkGapMu
import LogicUnity.CrossRepo.WilkenBridgeHighMuBarrier

namespace LogicUnity.CrossRepo
open Ordinal Order OriginalProblems.Patterns Wilken2021 Proofs.N27 Proofs.N61
open scoped Classical Ordinal
open DotAnswerCoreWall (O)
open RnKappaRecursion RnCarlsonRecurrence RnCarlsonRow2Recurrence RnCarlsonIncompressible
open DotWilkenHeight WilkenBridgeVeblenGapMuWalls
open WilkenBridgeNestedForkGapMu WilkenBridgeHighMuBarrier
open WilkenLocation (ExactWall Agreement)

theorem after_one_checked {R : Rows} (hR : presents (· ≤ 2) false R) :
    let e := ε_ (phi21 + ω)
    muVal R e = ω ∧ lhVal e = e * (ω + 1) + 1 ∧ ExactWall e ∧ Agreement R e := by
  have p : phi21 < veblen 2 2 := veblen_right_strictMono 2 (by norm_num)
  have q : ε_ (veblen 2 2) = veblen 2 2 := veblen_veblen_of_lt (by norm_num : (1 : O) < 2) 2
  have v : IsEps (veblen 2 2) :=
    (veblen_zero_apply _).symm.trans (veblen_veblen_of_lt (by norm_num : (0 : O) < 2) 2)
  have g : (ω : O) < veblen 2 2 := (omega0_le_of_opow_self phi21_isEps).trans_lt p
  have b : ε_ (phi21 + ω) < veblen 2 2 :=
    (veblen_right_strictMono 1 (principal_of_eps v p g)).trans_eq q
  have a : phi21 < ε_ (phi21 + ω) :=
    phi21_epsilon_fixed.symm.trans_lt (veblen_right_strictMono 1 (lt_add_of_pos_right _ omega0_pos))
  have h : IsEps (ε_ (phi21 + ω)) :=
    (veblen_zero_apply _).symm.trans (veblen_veblen_of_lt zero_lt_one (phi21 + ω))
  have e := native_mu_lt_power_between_nat_succ hR 1 le_rfl 1
    (a:=ε_ (phi21 + ω)) (by norm_num; exact a) (by norm_num; exact b) h
  norm_num at e
  exact (phi_two_one_plus_omega_dichotomy hR).resolve_right (fun z => e.ne z.1)

#print axioms after_one_checked
end LogicUnity.CrossRepo
