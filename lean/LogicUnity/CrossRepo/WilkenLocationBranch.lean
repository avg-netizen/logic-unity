import LogicUnity.CrossRepo.WilkenLocationPolynomial
import LogicUnity.CrossRepo.DotWilkenBridgePostDiagonalComparison
import LogicUnity.CrossRepo.DotWilkenBridgePostDiagonalTransfinite

/-!
# Argument and degree across the next Veblen section
-/

namespace LogicUnity.CrossRepo.WilkenLocation
open Ordinal Order Wilken2021 OriginalProblems.Patterns
open scoped Classical Ordinal
open DotAnswerCoreWall (O admissible_epsilon)
open HeightThetaSvo hiding O
open FiniteArityVeblen (Sec V LexLt V_pad base_fixes V_lt_svo)
open LogicUnity.Lanes.AstraA6 (smallVeblenOrdinal)
open DotWilkenBridgeSecondTowerTheta (Ω)
open Wilken2021W22Witness
open RnTernaryVeblen
open DotWilkenHeight RnKappaRecursion RnCarlsonRow2Recurrence
open DotWilkenBridgeRankedCapRaw DotWilkenBridgeDiagonalCapRaw
open DotWilkenBridgePostDiagonalGeometry DotWilkenBridgePostDiagonalTransfinite
open DotWilkenBridgePostDiagonalComparison
open WilkenBridgeBHODonorFanTower (muBase_le_muVal_of_lt_BHO)
open WilkenBridgeSecondTowerMuExact (IT_add_lt_base secOmegaSucc_lt_svo)
open private IT_Omega_mul_omega_add_Omega mod_add_of_omega_dvd limPart_add_of_omega_dvd
  omega_dvd_Omega omega_lt_epsilon omega_lt_svo from LogicUnity.CrossRepo.WilkenBridgeSecondTowerMuExact
open AnswerCoreFirstChainThreshold
noncomputable section
set_option maxHeartbeats 5200000

def postBranch (δ i : O) : O := veblenWith nextG δ i

theorem post_normal (δ : O) : IsNormal (postBranch δ) :=
  isNormal_veblenWith nextG_normal δ

theorem post_eq_V (δ i : O) : postBranch δ i = V (ω^·) [ω+1,δ] i := by
  simp [postBranch,nextG,V,FiniteArityVeblen.sec_zero_len]

theorem post_eps (δ i : O) : IsEps (postBranch δ i) := by
  rw [post_eq_V]
  exact base_fixes (isNormal_opow one_lt_omega0) (by simp) (omega0_pos.trans (lt_add_one ω)) [δ] i

def postArg (δ : O) : O := Ω * (Ω * ω + Ω + δ)

theorem post_poly (δ i : O) : postArg δ+i = poly [ω+1,δ] i := by
  simp [postArg,poly_cons,poly_allzero,opow_one,mul_assoc,mul_add,add_assoc]

def postBlock (δ : O) (D : δ<Ω) : Block where
  coeffs := [ω+1,δ]
  arg := postArg δ
  f := postBranch δ
  bound := by
    simp only [List.mem_cons,List.not_mem_nil,or_false]
    rintro c (rfl|rfl)
    · exact stdLadder.add_one_lt omega0_lt_Ω₁
    · exact D
  nonzero := ⟨ω+1,by simp,(lt_add_one ω).bot_lt.ne'⟩
  dvd := dvd_mul_right _ _
  eq_poly := post_poly δ
  eq_V := post_eq_V δ
  normal := post_normal δ
  eps := post_eps δ

theorem post_coeff {δ i : O} (D : δ<postBranch δ i) :
    ∀ c∈([ω+1,δ] : List O),c<postBranch δ i := by
  simp only [List.mem_cons,List.not_mem_nil,or_false]
  rintro c (rfl|rfl)
  · exact (principal_of_eps (post_eps _ _)) (omega_lt_epsilon (post_eps _ _))
      (one_lt_of_eps (post_eps _ _))
  · exact D

theorem post_argument {δ i : O} (B : postBranch δ i<Ω) (D : δ<postBranch δ i)
    (I : i<postBranch δ i) : argD stdΩ (postBranch δ i)=postArg δ :=
  (postBlock δ (D.trans B)).argument B (post_coeff D) I

theorem post_zeta {δ i : O} (B : postBranch δ i<Ω) (D : δ<postBranch δ 0)
    (I : i<postBranch δ i) : zetaDeg stdΩ (postBranch δ i)=logend i :=
  ((postBlock δ (D.trans ((post_normal δ).monotone zero_le |>.trans_lt B))).zeta_and_arg
    B (post_coeff D) I).2

#print axioms post_normal
#print axioms post_eq_V
#print axioms post_eps
#print axioms post_poly
#print axioms post_coeff
#print axioms post_argument
#print axioms post_zeta
end
end LogicUnity.CrossRepo.WilkenLocation
