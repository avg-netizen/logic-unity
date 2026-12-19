import LogicUnity.CrossRepo.DotWilkenBridgeTernaryLimit
import LogicUnity.CrossRepo.DotWilkenBridgeCarryNormalForm

namespace LogicUnity.CrossRepo.DotWilkenBridgeTernaryFinite
open Classical Ordinal OriginalProblems.Patterns Wilken2021
open scoped Ordinal
open DotAnswerCoreWall (O A)
open RnTernaryVeblen (sec sec_eq_V F F_normal F_pos sec_lt_phiOmega00)
open HeightStopsTernaryVeblen
open HeightThetaSvo (omega0_lt_Ω₁ bigTheta_std_two_three_one)
open RnCarlsonRow2Recurrence (muVal)
open Wilken2021W22Witness

noncomputable abbrev Ω : O := stdΩ 1
noncomputable abbrev α (n : ℕ) : O := sec (n+1) 0
noncomputable abbrev arg (n : ℕ) : O := Ω*(Ω*((n+1:ℕ):O))

theorem finite_ternary_fixed (n : ℕ) : (ω:O)^α n=α n := by
  rw [α,sec_eq_V]
  exact FiniteArityVeblen.base_fixes F_normal F_pos
    (by exact_mod_cast (Nat.succ_pos n)) [0] 0

theorem finite_ternary_gamma_fixed (n : ℕ) : veblen (α n) 0=α n := by
  have H : α n ∈ Set.range (FiniteArityVeblen.Sec 1 F ((n+1:ℕ):O)) := ⟨0,rfl⟩
  have T := (LogicUnity.Lanes.AstraA6.mem_range_finiteVeblen_leading 0 F_normal F_pos
    (by exact_mod_cast (Nat.succ_ne_zero n))).1 H 0 (by exact_mod_cast (Nat.succ_pos n))
  have F' : RnTernaryVeblen.tveb 0 (α n) 0=α n := by
    simpa [RnTernaryVeblen.tveb,RnTernaryVeblen.sec,FiniteArityVeblen.Sec,
      FiniteArityVeblen.V,LogicUnity.Lanes.AstraA6.leadingCoordinates,
      LogicUnity.Lanes.AstraA6.finiteVeblen] using T
  simpa only [RnTernaryVeblen.tveb_zero_eq_veblen] using F'

theorem finite_ternary_arg (n : ℕ) :
    argD stdΩ (α n)=arg n ∧ α n<oneInf stdΩ := by
  let L := stdLadder
  have E : arg n=Ω^((2:O))*((n+1:ℕ):O) := by
    change Ω*(Ω*((n+1:ℕ):O))=Ω^((2:O))*((n+1:ℕ):O)
    rw [show (2:O)=1+1 by norm_num,opow_add,opow_one,mul_assoc]
  have dB : arg n<Ω^Ω := by
    rw [E]
    have h : (2:O)+1<Ω := (natCast_lt_omega0 3).trans omega0_lt_Ω₁
    have B : Ω^(2:O)*((n+1:ℕ):O)<Ω^((2:O)+1) := by
      rw [opow_add_one]
      exact (Ordinal.isNormal_mul_right (opow_pos _ (L.pos 1))).strictMono
        ((natCast_lt_omega0 (n+1)).trans omega0_lt_Ω₁)
    exact B.trans ((opow_lt_opow_iff_right (L.one_lt 0)).2 h)
  have A2 : arg n<thetaSup stdΩ 2 1 :=
    dB.trans (bigTheta_std_two_three_one ▸ lt_thetaSup (n:=2) (j:=1) L (by decide) 3)
  have dom : arg n<thetaLimSup stdΩ 1 := A2.trans_le
    (Ordinal.le_iSup (fun n=>thetaSup stdΩ (n+2) 1) 0)
  have V : thetaLim stdΩ 0 (arg n)=α n := by
    rw [thetaLim_eq L (by decide) A2,E]
    exact theta_std_two_zero_opow_two_mul_nat n
  have H := theta0_argD L (d:=arg n) (s:=0) (by simpa only [add_zero] using dom)
    (dvd_mul_right _ _) (L.pos 1)
  have C : TLim stdΩ 0 (Ω*Ω) := by
    have B : Ω<Wilken2021.dom stdΩ 2 1 := by
      rw [Wilken2021.dom,if_neg (by decide : ¬ 1+1<(2:ℕ))]
      exact L.lt_succ 1
    have K := (thetaLim_eq_of_lt_dom L (by decide : (1:ℕ)<2) B).trans
      HeightThetaGammaZero.theta_std_two_one_Omega1
    rw [←K]
    exact .high (by decide) ((L.lt_succ 1).trans (L.lt_succ 2))
      ((UpperClosed.omega L (m:=0) (k:=1) (by decide)).tlimZero L)
  have mult (m : ℕ) : TLim stdΩ 0 ((Ω*Ω)*(m:O)) := by
    induction m with
    | zero => simpa only [Nat.cast_zero,mul_zero] using TLim.lowΩ (L.pos 0)
    | succ m IH => simpa only [Nat.cast_succ,mul_add_one] using TLim.add IH C
  have T : TLim stdΩ 0 (arg n) := by
    simpa only [arg,mul_assoc] using mult (n+1)
  exact ⟨by simpa only [add_zero,V] using H,V ▸ (theta0_data L dom T).2⟩

theorem finite_ternary_wilken_mu (n : ℕ) : muBase 1 (α n)=(α n)^((n+1:ℕ):O)*ω := by
  let a := α n
  let L := stdLadder
  have ep : IsEps a := finite_ternary_fixed n
  let M := baseLadder (.inr ep)
  obtain ⟨H,aI⟩ := finite_ternary_arg n
  have eq : arg n/Ω=Ω*((n+1:ℕ):O) := Ordinal.mul_div_cancel _ (L.pos 1).ne'
  have ITbase : ∃ j, IT stdΩ (baseΩ a) j Ω a := by
    exact ⟨1,by simpa only [baseΩ_zero] using IT_Omega_shift L M 0⟩
  have ITmult (m : ℕ) : ∃ j, IT stdΩ (baseΩ a) j (Ω*((m+1:ℕ):O)) (a*((m+1:ℕ):O)) := by
    induction m with
    | zero => simpa only [Nat.zero_add,Nat.cast_one,mul_one] using ITbase
    | succ m IH =>
      obtain ⟨j,T⟩ := IH
      obtain ⟨k,U⟩ := ITbase
      have p : (0:O)<((m+1:ℕ):O) := by exact_mod_cast (Nat.succ_pos m)
      have am : (baseΩ a) 0≤Ω*((m+1:ℕ):O)+Ω := by
        rw [baseΩ_zero]
        exact ((oneInf_lt L : oneInf stdΩ<Ω).le.trans' aI.le).trans le_add_self
      refine ⟨j+k+1,?_⟩
      simpa only [Nat.cast_succ,mul_add_one] using
        IT.add am (L.principal 1) (L.pos 1).ne' (dvd_mul_right _ _)
          (mul_pos (L.pos 1) p).ne' T U (dvd_mul_right _ _)
  obtain ⟨j,W⟩ := ITmult n
  have iota := iotaT_eq L M aI W
  have ch : chi (baseΩ a) (a*((n+1:ℕ):O))=1 := by
    rw [Nat.cast_succ,mul_add_one,chi_add M _ (zero_lt_one.trans (one_lt_of_eps ep)).ne']
    exact (baseΩ_zero a) ▸ (chi_Omega0 (Ω:=baseΩ a))
  have DV : (ω:O)∣Ω*((n+1:ℕ):O) :=
    dvd_mul_of_dvd_left
      (principal_dvd_of_le isPrincipal_add_omega0 omega0_pos.ne' (L.principal 1)
        (L.pos 1).ne' omega0_lt_Ω₁.le) _
  have md := (Ordinal.dvd_iff_mod_eq_zero).1 DV
  have lp : limPart (Ω*((n+1:ℕ):O))=Ω*((n+1:ℕ):O) := by
    simpa only [md,add_zero] using limPart_add_mod (Ω*((n+1:ℕ):O))
  unfold muBase
  rw [baseΩ_one,muOp,H,eq]
  change ω^(iotaT stdΩ (baseΩ a) (limPart (Ω*((n+1:ℕ):O)))+
    ↑(chi (baseΩ a) (iotaT stdΩ (baseΩ a) (limPart (Ω*((n+1:ℕ):O)))))+
    (Ω*((n+1:ℕ):O))%ω)=_
  rw [lp,iota,ch,Nat.cast_one,md,add_zero,opow_add_one,opow_mul,ep]

/-- The checked native comparison at the entire finite ternary
sequence: the first marked carry always exists. Higher carries
are still needed for equality when n>0. -/
theorem native_finite_ternary_bracket {R : Rows} (hR : presents (·≤2) false R) (n : ℕ) :
    (α n)*ω≤muVal R (α n) ∧ muVal R (α n)<HeightStopsTerminalCaps.nextEps (α n) := by
  have lt := (sec_lt_phiOmega00 (n+1)).trans_le RnTernaryVeblen.phiOmega00_le_valueIndex_chain2
  have aa : α n<DotAnswerCoreWall.A := lt.trans (DotWilkenHeight.nativeChainIndex_lt_A 1)
  have ep := finite_ternary_fixed n
  have p := zero_lt_one.trans (one_lt_of_eps ep)
  have h := DotWilkenBridgeVeblenLower.self_exceeding_mu_at_every_gamma hR aa p
    (finite_ternary_gamma_fixed n)
  exact ⟨DotWilkenHeight.mu_self_exceeds_to_mul_omega hR aa ep h,
    muVal_lt_nextEps_of_eps_lt_nativeChainIndex_one hR lt ep⟩

set_option pp.fullNames true in
#print axioms finite_ternary_wilken_mu
set_option pp.fullNames true in
#print axioms native_finite_ternary_bracket
/-- Wilken predicts precisely n+1 finite carry thresholds at
the nth positive ternary anchor (counting from zero).
A native equality proof has to reproduce this count at minimum. -/
theorem finite_ternary_wilken_carry_count (n m : ℕ) :
    (ω:O)^((α n)*(m:O))≤muBase 1 (α n) ↔ m≤n+1 := by
  let a := α n
  have F := finite_ternary_fixed n
  have E : (ω:O)^(a*((n+1:ℕ):O)+1)=a^((n+1:ℕ):O)*ω := by
    rw [opow_add_one,opow_mul,F]
  have P := zero_lt_one.trans (one_lt_of_eps F)
  rw [finite_ternary_wilken_mu n,←E,opow_le_opow_iff_right one_lt_omega0]
  constructor
  · intro H
    by_contra! ne
    have C : a*((n+1:ℕ):O)+1<a*((n+1+1:ℕ):O) := by
      rw [show a*((n+1+1:ℕ):O)=a*((n+1:ℕ):O)+a by rw [Nat.cast_succ,mul_add_one]]
      exact (add_lt_add_iff_left _).2 (one_lt_of_eps F)
    have B : a*((n+1+1:ℕ):O)≤a*(m:O) := (Ordinal.isNormal_mul_right P).monotone
      (by exact_mod_cast Nat.succ_le_of_lt ne)
    exact ((C.trans_le B).not_ge H)
  · intro h
    exact ((Ordinal.isNormal_mul_right P).monotone (by exact_mod_cast h)).trans le_self_add

set_option pp.fullNames true in
#print axioms finite_ternary_wilken_carry_count
end LogicUnity.CrossRepo.DotWilkenBridgeTernaryFinite
