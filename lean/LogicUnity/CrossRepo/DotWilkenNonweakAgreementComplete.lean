import LogicUnity.CrossRepo.DotWilkenNonweakAgreementArithmetic
import LogicUnity.CrossRepo.DotWilkenAckermannWeakComplete
import LogicUnity.CrossRepo.WilkenIntervalBeforeGammaFixed

/-! Closed bridge through the first Ackermann point: every wall and κ, and μ/full ν at every epsilon. -/
namespace LogicUnity.CrossRepo.DotWilkenNonweakAgreementComplete
open Ordinal Order OriginalProblems.Patterns Wilken2021
open scoped Ordinal Classical
open DotAnswerCoreWall (O A)
open DotWilkenHeight RnCarlsonRow2Recurrence RnKappaRecursion
open RnTernaryVeblen (tveb)
open DotWilkenNonweakAgreementArithmetic
open DotWilkenFiniteOuterReadbackNative DotWilkenFiniteOuterReadbackCoverage
open DotWilkenAckermannFirstLocation (ackVertex ackVertex_lt ackVertex_eps)
open DotWilkenAckermannEndpointRepaired (ack_endpoint_agreement)
open DotWilkenAckermannWeak (weak_order_to_ackermann)
open DotWilkenAckermannWeakComplete (all_weak_agreement_of_earlier)
open DotWilkenBridgeWeakCycleOrder (WeakCycle)
open DotWilkenBridgeNativeSecondTower (G)
open WilkenLocation (ExactWall Agreement grid_of_cap)
open WilkenInterval (CompleteBelow assemble)
open DotWilkenNonweakPhaseGrid (lowCrest lowGrid lowMode)
open DotWilkenBinaryPhaseGrid (binCrest binGrid binMode)
open DotWilkenBinaryPhaseComplete (binary exact_binary_shape binary_epsilon)
open Wilken2021W98RecursiveEmptyScopeKappa (fixedOps trackingPair)
open AnswerCoreFirstChainThreshold
noncomputable section
set_option maxHeartbeats 5000000

theorem finite_agreement {R : Rows} (hR : presents (·≤2) false R)
    (n : ℕ) {δ i : O} (H : tveb (n+1) δ i<nativeChainIndex 1)
    (D : δ<tveb (n+1) δ i) (I : i<tveb (n+1) δ i)
    (Earlier : ∀ b<tveb (n+1) δ i,ExactWall b) :
    Agreement R (tveb (n+1) δ i) := by
  let a := tveb (n+1) δ i
  have E := RnTernaryVeblen.omega0_opow_tveb (n+1) (Or.inl (Nat.succ_pos n)) (α:=δ) i
  obtain ⟨M,W⟩ := finite_proper_exact hR n D I H.le
  obtain ⟨T,L⟩ := finite_repaired n (H.trans_eq HeightChainUpper.host) D I
  have K := grid_of_cap hR H E (M.trans T.symm)
  have N := K.2.2 (lowMode n a δ) M.ge
  have U := Earlier _ ((logend_le_self δ).trans_lt D)
  have V := Earlier _ ((logend_le_self i).trans_lt I)
  refine ⟨K.1,K.2.1,K.2.2,?_⟩
  unfold ExactWall at U V
  rw [W,L,lowCrest,N,T,U,V]

theorem binary_agreement' {R : Rows} (hR : presents (·≤2) false R)
    {δ i : O} (H : binary δ i<nativeChainIndex 1)
    (D : δ<binary δ i) (I : i<binary δ i)
    (Earlier : ∀ b<binary δ i,ExactWall b) :
    Agreement R (binary δ i) := by
  let a := binary δ i
  obtain ⟨M,W⟩ := exact_binary_shape hR 0 D I H.le
  obtain ⟨T,L⟩ := binary_repaired' (H.trans_eq HeightChainUpper.host) D I
  have K := grid_of_cap hR H (binary_epsilon δ i) (M.trans T.symm)
  have N := K.2.2 (binMode 0 a δ) M.ge
  have U := Earlier _ ((logend_le_self δ).trans_lt D)
  have V := Earlier _ ((logend_le_self i).trans_lt I)
  refine ⟨K.1,K.2.1,K.2.2,?_⟩
  unfold ExactWall at U V
  rw [W,L,binCrest,N,T,U,V]

theorem nonweak_agreement_of_earlier {R : Rows} (hR : presents (·≤2) false R)
    {a : O} (H : a<nativeChainIndex 1) (E : IsEps a)
    (N : a∉Set.range G) (Earlier : ∀ b<a,ExactWall b) :
    Agreement R a := by
  by_cases M : a∈Set.range Ordinal.gamma
  · obtain ⟨n,δ,D,i,I,rfl⟩ := finite_ternary_coordinates M N
    exact finite_agreement hR n H D I Earlier
  · obtain ⟨δ,D,i,I,rfl⟩ := binary_coordinates' E M
    exact binary_agreement' hR H D I Earlier

theorem below_ackermann {R : Rows} (hR : presents (·≤2) false R) :
    CompleteBelow R ackVertex := by
  refine assemble hR ackVertex_lt.le ?_
  intro a B E Earlier
  by_cases W : WeakCycle R a
  · exact all_weak_agreement_of_earlier hR B.le W Earlier
  exact nonweak_agreement_of_earlier hR (B.trans ackVertex_lt) E
    (fun N=>W ((weak_order_to_ackermann hR a B.le).2 N)) Earlier

theorem through_ackermann {R : Rows} (hR : presents (·≤2) false R) :
    ∀ a≤ackVertex,kappaVal R a=fixedOps.kappa [] a ∧ ExactWall a ∧
      (IsEps a→Agreement R a) := by
  intro a H
  rcases H.lt_or_eq with L|rfl
  · exact below_ackermann hR a L
  have X := ack_endpoint_agreement hR
  exact ⟨X.1,X.2.2.2,fun _=>X⟩

/-- At every bound up to the native host, only the weak family needs a new wall comparison. -/
theorem complete_below_iff_weak {R : Rows} (hR : presents (·≤2) false R)
    {B : O} (BH : B≤nativeChainIndex 1) :
    CompleteBelow R B ↔
      ∀ a<B,a∈Set.range G→(∀ b<a,ExactWall b)→Agreement R a := by
  refine ⟨fun F a H M _=>?_,fun F=>?_⟩
  · obtain ⟨i,rfl⟩ := M
    exact (F _ H).2.2 (DotWilkenBridgeNativeSecondTower.G_eps i)
  · refine assemble hR BH ?_
    intro a H E Earlier
    by_cases M : a∈Set.range G
    · exact F a H M Earlier
    · exact nonweak_agreement_of_earlier hR (H.trans_le BH) E M Earlier

#print axioms complete_below_iff_weak
#print axioms nonweak_agreement_of_earlier
#print axioms below_ackermann
#print axioms through_ackermann
end
end LogicUnity.CrossRepo.DotWilkenNonweakAgreementComplete

