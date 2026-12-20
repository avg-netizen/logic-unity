import LogicUnity.CrossRepo.DotWilkenBridgePostDiagonalRealize

namespace LogicUnity.CrossRepo.DotWilkenBridgePostDiagonalComparison
open Ordinal Order OriginalProblems.Patterns Wilken2021
open scoped Ordinal Classical
open DotAnswerCoreWall (O)
open FiniteArityVeblen (V)
open DotWilkenHeight RnKappaRecursion RnCarlsonRow2Recurrence
open DotWilkenBridgeRankedCapRaw DotWilkenBridgeDiagonalCapRaw
open DotWilkenBridgePostDiagonalGeometry DotWilkenBridgePostDiagonalRealize
open WilkenBridgeSecondTowerMuExact (secOmegaSucc_lt_svo secOmegaSucc_eps secOmegaSucc_finite_wilken_mu)
open WilkenBridgeBHODonorFanTower (muBase_le_muVal_of_lt_BHO)
open HeightThetaSvo hiding O
open Wilken2021W22Witness
open AnswerCoreFirstChainThreshold
open private omega_lt_svo from LogicUnity.CrossRepo.WilkenBridgeSecondTowerMuExact
noncomputable section
set_option maxHeartbeats 3200000

def postLandmark (n : ℕ) : O := V (ω ^ ·) [ω+1,(n:O)] 0

theorem post_power_equation {a : O} (E : IsEps a) (n : ℕ) :
    postPower a n=a^(ω+1)*(ω:O)^((n+1:ℕ):O) := by
  have Q : (ω:O)^diagonalExp a=a^(ω+1) := diagonal_power_eq E
  rw [postPower,postExp,Nat.cast_succ,add_assoc,opow_add,Q]

theorem first_native_post_mode_no_later_than_arithmetic {R : Rows} (hR : presents (·≤2) false R)
    {n : ℕ} (NP : 0<n) :
    ∃ a,IsLeast {b : O | b≤nativeChainIndex 1 ∧ IsEps b ∧ postPower b n≤muVal R b} a ∧
      a≤postLandmark n ∧ muVal R a=postPower a n ∧ lhVal a=postCrest R a n ∧
      (a=postLandmark n → muVal R a=muBase 1 a) := by
  let w := postLandmark n
  have WS := secOmegaSucc_lt_svo ((natCast_lt_omega0 n).trans omega_lt_svo)
  have WH : w<nativeChainIndex 1 := by
    rw [HeightChainUpper.host,towerID_eq_thetaSup]
    exact WS.trans (svo_lt_bigTheta_std_two_three_zero.trans bigTheta_std_two_three_zero_lt_thetaSup)
  have E : IsEps w := secOmegaSucc_eps (n:O)
  have W0 : muBase 1 w=postPower w n := (secOmegaSucc_finite_wilken_mu n).trans (post_power_equation E n).symm
  have WL := muBase_le_muVal_of_lt_BHO hR (WH.trans_eq HeightChainUpper.host) E
  obtain ⟨a,L,_,U,V⟩ := every_post_diagonal_finite_mode_has_exact_first_host hR NP
  refine ⟨a,L,L.2 ⟨WH.le,E,W0.symm.trans_le WL⟩,U,V,?_⟩
  intro Eq
  rw [Eq] at U ⊢
  exact U.trans W0.symm

#print axioms post_power_equation
#print axioms first_native_post_mode_no_later_than_arithmetic
end
end LogicUnity.CrossRepo.DotWilkenBridgePostDiagonalComparison
