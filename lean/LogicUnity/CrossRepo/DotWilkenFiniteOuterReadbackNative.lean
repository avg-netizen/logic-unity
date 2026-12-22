import LogicUnity.CrossRepo.DotWilkenNonweakPhaseProper
import LogicUnity.CrossRepo.DotWilkenBinaryPhaseComplete
import LogicUnity.CrossRepo.WilkenIntervalCoordinates

/-! The finite outer induction: actual native cap growth determines the ternary section. -/
namespace LogicUnity.CrossRepo.DotWilkenFiniteOuterReadbackNative
open Ordinal Order OriginalProblems.Patterns Wilken2021
open scoped Ordinal Classical
open DotAnswerCoreWall (O A)
open RnKappaRecursion RnCarlsonRow2Recurrence DotWilkenHeight
open RnTernaryVeblen AnswerCoreFirstChainThreshold
open DotWilkenNonweakPhaseGrid DotWilkenNonweakPhaseForward DotWilkenNonweakPhaseProper
open DotWilkenBinaryPhaseComplete (native_gamma_iff)
open DotWilkenBridgePolyPhase (phase phase_power scale)
open DotWilkenBridgePolyDerivative (native_mu_admits_finite_section_degree)
open DotWilkenPostLimitVertexForward (veblen_mode_next)
open WilkenLocation (modeExp_lt)
noncomputable section
set_option maxHeartbeats 4200000

theorem scale_as_power {a : O} (E : IsEps a) (m : ℕ) :
    scale a m=(ω:O)^(a*(m:O)) := by
  have T := phase_power E m 0
  simpa only [phase,opow_zero,mul_one,add_zero] using T

theorem native_outer_range {R : Rows} (hR : presents (·≤2) false R) :
    ∀ n : ℕ,∀ a : O,a≤nativeChainIndex 1→IsEps a →
    scale a (n+1)≤muVal R a→a∈Set.range (sec (n+1)) := by
  intro n
  induction n with
  | zero =>
    intro a H E M
    rw [sec_one_eq_gamma]
    apply (native_gamma_iff hR H E).1
    simpa [scale] using M
  | succ n IH =>
    intro a H E M
    have Fm (δ : O) (D : δ<a) : LowHost n R δ a := by
      refine ⟨D,H,E,?_⟩
      have T : lowGridExp n a δ<a*((n+1+1:ℕ):O) := by
        rw [lowGridExp,lowExp,show ((n+1+1:ℕ):O)=((n+1:ℕ):O)+1 from Nat.cast_succ (n+1),mul_add_one]
        exact (add_lt_add_iff_left _).2 (modeExp_lt E D)
      rw [lowMode,scale_as_power E _] at *
      exact ((isNormal_opow one_lt_omega0).monotone T.le).trans M
    have AP (δ : O) (D : δ<a) : a∈Set.range (tveb (n+1) δ) := by
      apply low_arithmetic_forward hR (nativeChainIndex_lt_A 1) n (sec_normal (n+1)) ?_ δ a H (Fm δ D)
      intro b B J
      have N : scale b (n+1)≤lowMode n b 0 := by
        rw [scale_as_power J.2.2.1 _,lowMode,lowGridExp,lowExp]
        exact (isNormal_opow one_lt_omega0).monotone le_self_add
      exact IH b B J.2.2.1 (N.trans J.2.2.2)
    have Fixed : tveb (n+1) a 0=a := by
      have P : a∈Set.range (tveb (n+1) a) := by
        apply (mem_range_veblenWith (sec_normal (n+1)) (one_lt_of_eps E).pos.ne').2
        intro δ D
        have K := (NativeMuFirstLevel.eps_limit E (one_lt_of_eps E).pos).add_one_lt D
        exact (veblen_mode_next (sec_normal (n+1)) δ a).1 (AP (δ+1) K)
      obtain ⟨i,I⟩ := P
      have N := veblenWith_zero_strictMono (sec_normal (n+1)) (sec_pos (n+1))
      exact (((isNormal_veblenWith (sec_normal (n+1)) a).monotone zero_le).trans_eq I).antisymm
        (N.id_le a)
    rw [sec_succ_eq (n+1)]
    exact (mem_range_deriv (isNormal_veblenWith_zero (sec_normal (n+1)) (sec_pos (n+1)))).2 Fixed

theorem finite_outer_iff {R : Rows} (hR : presents (·≤2) false R)
    (n : ℕ) {a : O} (H : a≤nativeChainIndex 1) (E : IsEps a) :
    scale a (n+1)≤muVal R a ↔ a∈Set.range (sec (n+1)) := by
  refine ⟨native_outer_range hR n a H E,?_⟩
  rintro ⟨i,rfl⟩
  exact native_mu_admits_finite_section_degree hR n i H

theorem finite_phase_forward {R : Rows} (hR : presents (·≤2) false R)
    {n : ℕ} {a δ : O} (H : LowHost n R δ a) :
    a∈Set.range (tveb (n+1) δ) := by
  apply low_arithmetic_forward hR (nativeChainIndex_lt_A 1) n (sec_normal (n+1)) ?_ δ a H.2.1 H
  intro b B J
  apply native_outer_range hR n b B J.2.2.1
  have N : scale b (n+1)≤lowMode n b 0 := by
    rw [scale_as_power J.2.2.1 _,lowMode,lowGridExp,lowExp]
    exact (isNormal_opow one_lt_omega0).monotone le_self_add
  exact N.trans J.2.2.2

theorem finite_phase_iff {R : Rows} (hR : presents (·≤2) false R)
    {n : ℕ} {a δ : O} (H : a≤nativeChainIndex 1) (D : δ<a) :
    LowHost n R δ a ↔ a∈Set.range (tveb (n+1) δ) := by
  refine ⟨finite_phase_forward hR,?_⟩
  rintro ⟨i,rfl⟩
  exact finite_ternary_admits_low_mode hR n D H

theorem finite_proper_exact {R : Rows} (hR : presents (·≤2) false R)
    (n : ℕ) {δ i : O} (D : δ<tveb (n+1) δ i) (I : i<tveb (n+1) δ i)
    (H : tveb (n+1) δ i≤nativeChainIndex 1) :
    let a := tveb (n+1) δ i
    muVal R a=lowMode n a δ ∧ lhVal a=lowCrest n R a δ+lhVal (logend δ)+lhVal (logend i) :=
  exact_finite_ternary_shape_of_earlier_readback hR n D I H (fun _ _ X => finite_phase_forward hR X)

#print axioms native_outer_range
#print axioms finite_outer_iff
#print axioms finite_phase_iff
#print axioms finite_proper_exact
end
end LogicUnity.CrossRepo.DotWilkenFiniteOuterReadbackNative

