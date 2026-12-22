import LogicUnity.CrossRepo.DotWilkenQuartExactRepairedLocal

namespace LogicUnity.CrossRepo.DotWilkenQuartExactComparison
open Ordinal Order OriginalProblems.Patterns Wilken2021
open scoped Ordinal Classical
open DotAnswerCoreWall (O A)
open DotWilkenHeight RnKappaRecursion RnCarlsonRow2Recurrence
open AnswerCoreFirstChainThreshold
open DotWilkenLeadOrderArithmetic DotWilkenQuartExactProper DotWilkenQuartExactRepairedLocal
open DotWilkenLeadingInnerMode DotWilkenMixedLeadingGeometry
open DotWilkenAckermannEndpointRaw (ackExp)
open DotWilkenBridgeEpsilonGridIdentity (eps_first_sector_bho_inf)
open WilkenBridgeFiniteArityVeblenMu (polyAt lastNonzero)
open WilkenInterval (finite_parameters)
open WilkenLocation (Agreement ExactWall grid_of_cap wall_of_local)
open Wilken2021W98RecursiveEmptyScopeKappa
open Wilken2021W22Witness hiding A
noncomputable section
set_option maxHeartbeats 9000000

theorem quart_lambda {k c δ i : O} (KP : 0 < k) (H : quartPhase k c δ i < towerID 1)
    (K : k < quartPhase k c δ i) (C : c < quartPhase k c δ i) (D : δ < quartPhase k c δ i) (I : i < quartPhase k c δ i) :
    let a := quartPhase k c δ i
    muBase 1 a=leadingMode a k c δ ∧ lambdaOp stdΩ (baseΩ a) a=a*(mixExp a k c+δ)+logend i := by
  let a := quartPhase k c δ i
  have E := quart_phase_eps KP c δ i
  have AH : a < oneInf stdΩ := by simpa only [infOp,baseΩ_one] using eps_first_sector_bho_inf H.le
  have B : ∀ z∈([k,c]:List O),z < a := by
    intro z Z
    simp only [List.mem_cons,List.not_mem_nil,or_false] at Z
    rcases Z with rfl|rfl
    · exact K
    · exact C
  obtain ⟨⟨d,DP,M⟩,L⟩ := finite_parameters KP [c] δ i AH B D I
  have X : d=(if c=0 then k else c) := Option.some.inj (DP.symm.trans (quart_last_nonzero KP))
  subst d
  refine ⟨?_,?_⟩
  · change muBase 1 a=(ω:O)^(polyAt a [k,c] (limPart δ)+
      ((if δ < ω∧¬IsSuccLimit (if c=0 then k else c) then (1:ℕ) else 0):O)+δ%ω) at M
    have Z : ((if δ < ω∧¬IsSuccLimit (if c=0 then k else c) then (1:ℕ) else 0):O)=
        (if δ < ω∧¬IsSuccLimit (if c=0 then k else c) then (1:O) else 0) := by
      split <;> simp [*]
    rw [Z,quart_exp_formula a k c δ KP] at M
    exact M
  · change lambdaOp stdΩ (baseΩ a) a=polyAt a [k,c,δ] 0+logend i at L
    have T : polyAt a [k,c,δ] 0=a*(mixExp a k c+δ) := by
      simp [polyAt,mixExp,headExp,ackExp,show (2:O)=1+1 by norm_num,opow_add,opow_one,mul_assoc,mul_add,add_assoc]
    rwa [T] at L

theorem quart_repaired_wall {k c δ i : O} (KP : 0 < k) (H : quartPhase k c δ i < towerID 1)
    (K : k < quartPhase k c δ i) (C : c < quartPhase k c δ i) (D : δ < quartPhase k c δ i) (I : i < quartPhase k c δ i) :
    let a := quartPhase k c δ i
    muBase 1 a=leadingMode a k c δ ∧
    (trackingPair [] a).total=fixedOps.nu [a] (muBase 1 a)+leadingGrid a k c δ+
      (trackingPair [] (leadingResid k c δ)).total+(trackingPair [] (logend i)).total := by
  let a := quartPhase k c δ i
  have E := quart_phase_eps KP c δ i
  obtain ⟨M,L⟩ := quart_lambda KP H K C D I
  have P : 1 < muBase 1 a := by
    rw [M,leadingMode,leadingModeExp]
    exact one_lt_opow.2 ⟨one_lt_omega0,
      ((show 0 < headExp a k from mul_pos (mul_pos (one_lt_of_eps E).pos (one_lt_of_eps E).pos) KP).trans_le
      (le_self_add.trans le_self_add)).ne'⟩
  refine ⟨M,?_⟩
  change (trackingPair [] a).total=fixedOps.nu [a] (muBase 1 a)+leadingGrid a k c δ+
    (trackingPair [] (leadingResid k c δ)).total+(trackingPair [] (logend i)).total
  rw [add_assoc,add_assoc]
  apply wall_of_local E H P
  intro s S X
  simpa only [add_assoc] using quart_local E H.le KP K C D ((logend_le_self _).trans_lt I) s S (X.trans L)

theorem quart_agreement_iff_residuals {R : Rows} (hR : presents (· ≤ 2) false R)
    {k c δ i : O} (K2 : (2:O) ≤ k) (B : quartPhase k c δ i < nativeChainIndex 1)
    (K : k < quartPhase k c δ i) (C : c < quartPhase k c δ i) (D : δ < quartPhase k c δ i) (I : i < quartPhase k c δ i) :
    Agreement R (quartPhase k c δ i) ↔
      lhVal (leadingResid k c δ)+lhVal (logend i)=
      (trackingPair [] (leadingResid k c δ)).total+(trackingPair [] (logend i)).total := by
  let a := quartPhase k c δ i
  have KP : 0 < k := (by norm_num : (0:O) < 2).trans_le K2
  obtain ⟨Q,U⟩ := quart_native_exact hR K2 B.le K C D I
  obtain ⟨M,T⟩ := quart_repaired_wall KP (B.trans_eq HeightChainUpper.host) K C D I
  have G := grid_of_cap hR B (quart_phase_eps KP c δ i) (Q.trans M.symm)
  have V := G.2.2 (leadingMode a k c δ) Q.ge
  constructor
  · intro H
    have W := H.2.2.2
    rw [U,T,leadingCrest,V,M,add_assoc _ (lhVal _),add_assoc _ (trackingPair [] _).total] at W
    exact add_left_cancel W
  · intro W
    refine ⟨G.1,G.2.1,G.2.2,?_⟩
    rw [U,T,leadingCrest,V,M,add_assoc _ (lhVal _),add_assoc _ (trackingPair [] _).total,W]

theorem quart_agreement_of_earlier {R : Rows} (hR : presents (· ≤ 2) false R)
    {k c δ i : O} (K2 : (2:O) ≤ k) (B : quartPhase k c δ i < nativeChainIndex 1)
    (K : k < quartPhase k c δ i) (C : c < quartPhase k c δ i) (D : δ < quartPhase k c δ i) (I : i < quartPhase k c δ i)
    (Earlier : ∀ b < quartPhase k c δ i,ExactWall b) : Agreement R (quartPhase k c δ i) :=
  (quart_agreement_iff_residuals hR K2 B K C D I).2
    (congrArg₂ (·+·) (Earlier _ (leadingResid_lt (quart_phase_eps
      ((by norm_num : (0:O) < 2).trans_le K2) c δ i) K C D))
      (Earlier _ ((logend_le_self _).trans_lt I)))

#print axioms quart_repaired_wall
#print axioms quart_agreement_iff_residuals
end
end LogicUnity.CrossRepo.DotWilkenQuartExactComparison
