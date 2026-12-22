import LogicUnity.CrossRepo.DotWilkenBinaryPhaseExact
import LogicUnity.CrossRepo.DotWilkenBinaryPhaseDerivative
import LogicUnity.CrossRepo.Gain2TransfiniteBarkCollapse
import LogicUnity.CrossRepo.RnTernaryVeblen
import LogicUnity.CrossRepo.DotWilkenBridgeGammaRooms

/-! All binary Veblen phases, and the exact transition to the gamma family. -/
namespace LogicUnity.CrossRepo.DotWilkenBinaryPhaseComplete
open Ordinal Order Wilken2021 OriginalProblems.Patterns
open scoped Ordinal Classical
open DotAnswerCoreWall (O A admissible_epsilon)
open RnKappaRecursion RnCarlsonRow2Recurrence DotWilkenHeight
open DotWilkenBinaryPhaseGrid DotWilkenBinaryPhasePrefix DotWilkenBinaryPhaseRoomAll
open DotWilkenBinaryPhaseForward DotWilkenBinaryPhaseExact DotWilkenBinaryPhaseBadge
open DotWilkenThirdDiagonalRoom (modeExp_pos)
open WilkenLocation (modeExp modeExp_lt)
open DotWilkenBridgePolyDerivative (veblen_family_epsilon)
open DotWilkenBridgePolyPhase (phase_power)
open DotWilkenBridgeGammaRooms
open Gain2TransfiniteBarkCollapse (veblenWith_epsilon_eq_veblen)
open AnswerCoreFirstChainThreshold

noncomputable section
set_option maxHeartbeats 4800000

private theorem eps_normal : IsNormal (Ordinal.epsilon : O→O) := isNormal_veblen 1

def binary (δ : O) : O→O := veblenWith Ordinal.epsilon δ

theorem binary_eq (δ : O) : binary δ=veblen (1+δ) :=
  veblenWith_epsilon_eq_veblen δ

theorem binary_normal (δ : O) : IsNormal (binary δ) := isNormal_veblenWith eps_normal δ

theorem binary_epsilon (δ i : O) : IsEps (binary δ i) :=
  veblen_family_epsilon _ eps_normal omega0_opow_epsilon δ i

theorem mode_exp_ge (δ : O) : δ≤modeExp δ := by
  unfold modeExp
  split
  · exact (lt_add_one _).le
  · exact le_rfl

theorem binary_forward {R : Rows} (hR : presents (·≤2) false R)
    {a δ : O} {n : ℕ} (H : BinHost n R δ a) : a∈Set.range (binary δ) := by
  apply bin_arithmetic_forward hR (nativeChainIndex_lt_A 1) n eps_normal ?_ δ a H.2.1 H
  intro b _ J
  change b∈Set.range (veblen 1)
  apply (mem_range_veblen one_ne_zero).2
  intro γ G
  rw [Order.lt_one_iff.1 G,veblen_zero_apply]
  exact J.2.2.1

theorem binary_admitted {R : Rows} (hR : presents (·≤2) false R) (n : ℕ) :
    ∀ δ i : O, δ<binary δ i → binary δ i≤nativeChainIndex 1 →
      BinHost n R δ (binary δ i) := by
  intro δ
  induction δ using Ordinal.lt_wf.induction with
  | h δ IH =>
    intro i D H
    let a := binary δ i
    have E := binary_epsilon δ i
    refine ⟨D,H,E,?_⟩
    rcases Ordinal.zero_or_succ_or_isSuccLimit δ with rfl|⟨γ,rfl⟩|L
    · exact bin_base_mu hR (H.trans_lt (nativeChainIndex_lt_A 1)) E n
    · have S := Order.lt_succ γ
      have F : binary γ a=a := veblenWith_veblenWith_of_lt eps_normal S i
      have Delay (j : O) (J : modeExp γ<binary γ j) (B : binary γ j≤nativeChainIndex 1) :
          DotWilkenBridgePolyPhase.phase (binary γ j) 0 (modeExp γ)≤muVal R (binary γ j) :=
        (bin_mode_phase (binary_epsilon γ j) n γ).symm.trans_le
          (IH γ S j ((mode_exp_ge γ).trans_lt J) B).2.2.2
      have Q := DotWilkenBinaryPhaseDerivative.strict_phase_at_normal_fixed hR
        (modeExp_pos γ) (modeExp_lt E (S.trans D)) (binary γ) (binary_normal γ)
        (binary_epsilon γ) Delay F H
      rw [Order.succ_eq_add_one]
      exact (binMode_next hR H E n).2 ((bin_mode_phase E n γ).trans_lt Q)
    · have Q : modeExp δ=δ := by rw [modeExp,if_neg (omega0_le_of_isSuccLimit L).not_gt]
      change (ω:O)^modeExp δ≤muVal R a
      rw [Q,(isNormal_opow one_lt_omega0).apply_of_isSuccLimit L]
      apply Ordinal.iSup_le
      intro j
      have F : binary j.1 a=a := veblenWith_veblenWith_of_lt eps_normal j.2 i
      have V := (IH j.1 j.2 a ((j.2.trans D).trans_eq F.symm) (F.trans_le H)).2.2.2
      rw [F] at V
      exact ((isNormal_opow one_lt_omega0).monotone (mode_exp_ge j.1)).trans V

theorem exact_binary_shape {R : Rows} (hR : presents (·≤2) false R) (n : ℕ)
    {δ i : O} (D : δ<binary δ i) (I : i<binary δ i)
    (H : binary δ i≤nativeChainIndex 1) :
    let a := binary δ i
    muVal R a=binMode n a δ ∧ lhVal a=binCrest n R a δ+lhVal (logend δ)+lhVal (logend i) := by
  have P := binary_admitted hR n δ i D H
  obtain ⟨M⟩ := all_bin_markers hR n (D.trans_le H |>.trans (nativeChainIndex_lt_A 1))
  exact exact_bin_phase_at_proper_index hR M (binary_normal _) rfl I P
    (fun b _ Q=>binary_forward hR Q)
    (fun j J B=>binary_admitted hR n δ j J (B.trans H))

theorem native_gamma_iff {R : Rows} (hR : presents (·≤2) false R)
    {a : O} (H : a≤nativeChainIndex 1) (E : IsEps a) :
    a≤muVal R a ↔ a∈Set.range Ordinal.gamma := by
  refine ⟨?_,fun G=>?_⟩
  · intro M
    have P : ∀ β<a,veblen β a=a := by
      intro β B
      have D := (NativeMuFirstLevel.eps_limit E (one_lt_of_eps E).pos).add_one_lt B
      have J : binMode 0 a (β+1)≤muVal R a :=
        ((isNormal_opow one_lt_omega0).monotone (modeExp_lt E D).le).trans (E.trans_le M)
      obtain ⟨i,I⟩ := binary_forward hR (show BinHost 0 R (β+1) a from ⟨D,H,E,J⟩)
      rw [binary_eq] at I
      have Q : β<1+(β+1) := (lt_add_one β).trans_le le_add_self
      simpa only [I] using veblen_veblen_of_lt Q i
    have V : a∈Set.range (veblen a) := (mem_range_veblen (one_lt_of_eps E).pos.ne').2 P
    obtain ⟨i,I⟩ := V
    have NA : IsNormal (fun δ : O=>veblen δ 0) :=
      isNormal_veblenWith_zero (isNormal_opow one_lt_omega0) (by simp)
    exact mem_range_gamma.2 ((((isNormal_veblen a).monotone zero_le).trans_eq I).antisymm (NA.strictMono.id_le a))
  · obtain ⟨i,rfl⟩ := G
    have L := gamma_admits_first_omega_phase hR (i:=i) (H.trans_lt (nativeChainIndex_lt_A 1))
    simpa only [mul_one] using (mul_le_mul_right one_lt_omega0.le (Ordinal.gamma i)).trans L

#print axioms binary_forward
#print axioms binary_admitted
#print axioms exact_binary_shape
#print axioms native_gamma_iff
end
end LogicUnity.CrossRepo.DotWilkenBinaryPhaseComplete

