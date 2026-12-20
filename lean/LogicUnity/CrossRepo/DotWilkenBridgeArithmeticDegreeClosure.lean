import LogicUnity.CrossRepo.WilkenBridgeFullBelowBHO
import LogicUnity.CrossRepo.DotWilkenBridgeDisjointPacketExact
import LogicUnity.CrossRepo.DotWilkenBridgeEarlyRestartHasExtraHosts

namespace LogicUnity.CrossRepo.DotWilkenBridgeArithmeticDegreeClosure
open Ordinal Order OriginalProblems.Patterns Wilken2021
open scoped Ordinal Classical
open DotAnswerCoreWall (O)
open DotWilkenHeight (nativeChainIndex towerID towerID_lt_W)
open WilkenBridgeFullBelowBHO
open DotWilkenBridgePolyPhase (phase phase_power)
open DotWilkenBridgeDisjointPacketExact (cycle_size_iff_cofinal_exact_finite_degrees)
open RnCarlsonRow2Recurrence (muVal)
noncomputable section
set_option maxHeartbeats 2900000

abbrev card1 : O := stdΩ 1
def coeff (a : O) : O := argD stdΩ a / card1

theorem coeff_mul (a : O) : card1 * coeff a=argD stdΩ a := by
  -- The divisibility theorem applies at the uncollapsed argument.
  obtain ⟨k,K⟩ := (show card1∣argD stdΩ a from lvl_dvd 0 _)
  unfold coeff
  rw [K,Ordinal.mul_div_cancel _ (stdLadder.pos 1).ne']

theorem coeff_restricted {a : O} (E : IsEps a) (W : a<oneInf stdΩ) :
    TRestr stdΩ a (coeff a) := by
  have M := baseLadder (.inr E : IsE1 a)
  have a0 : baseΩ a 0<oneInf stdΩ := by simpa only [baseΩ_zero] using W
  have lo : stdΩ 0≤baseΩ a 0 := by simpa only [baseΩ_zero,stdΩ_zero] using (one_lt_of_eps E).le
  have Te := isTheta0_of_eps_lt_oneInf E W
  obtain ⟨_,_,u⟩ := IT.total stdLadder M a0 lo (argD_mem_TRestr stdLadder Te)
  have E0 : (ω:O)^baseΩ a 0=baseΩ a 0 := by rw [baseΩ_zero]; exact E
  obtain ⟨_,d,_,v,hd,_⟩ := IT.divideOmega stdLadder M a0 lo E0 u (lvl_dvd 0 _)
  have Eq : coeff a=d := by
    unfold coeff
    simp only [baseΩ_zero] at hd
    rw [hd,Ordinal.mul_div_cancel _ (stdLadder.pos 1).ne']
  rw [Eq]
  simpa only [baseΩ_zero] using v.tsub stdLadder M a0

theorem card_multiple_iota {a s : O} (E : IsEps a) (W : a<oneInf stdΩ) (S : s<a) :
    TRestr stdΩ a (card1*s) ∧ iotaT stdΩ (baseΩ a) (card1*s)=a*s := by
  have M := baseLadder (.inr E : IsE1 a)
  have a0 : baseΩ a 0<oneInf stdΩ := by simpa only [baseΩ_zero] using W
  have I : IT stdΩ (baseΩ a) 0 s s := IT.par (by simpa only [baseΩ_zero] using S)
  obtain ⟨n,T⟩ := IT_mulOmega E W I
  exact ⟨by simpa only [baseΩ_zero] using T.tsub stdLadder M a0,iotaT_eq stdLadder M a0 T⟩

/-- A repaired shifted finite degree cannot occur before the
corresponding finite multiple in the uncollapsed coefficient. -/
theorem arithmetic_shifted_degree_forces_coefficient {b : O}
    (E : IsEps b) (W : b<oneInf stdΩ) (n : Nat) (N : 0<n)
    (H : phase b n 1≤muBase 1 b) : card1*(n:O)≤coeff b := by
  by_contra! C
  let q := coeff b
  have b1 := one_lt_of_eps E
  have wb : (ω:O)<b := by
    have J := (isNormal_opow one_lt_omega0).strictMono b1
    rwa [opow_one,E] at J
  have M := baseLadder (.inr E : IsE1 b)
  have b0 : baseΩ b 0<oneInf stdΩ := by simpa only [baseΩ_zero] using W
  have lo : stdΩ 0≤baseΩ b 0 := by simpa only [stdΩ_zero,baseΩ_zero] using b1.le
  have TR := TRestr_limPart_of_TRestr (coeff_restricted E W)
  obtain ⟨TR',Eval⟩ := card_multiple_iota E W ((natCast_lt_omega0 n).trans wb)
  have ll : limPart q<card1*(n:O) := by
    have L : limPart q≤q := le_self_add.trans_eq (Ordinal.div_add_mod q ω)
    exact L.trans_lt C
  have J := (iotaT_lt_iff stdLadder M b0 lo
      (by simpa only [baseΩ_zero] using TR)
      (by simpa only [baseΩ_zero] using TR')).2 ll
  rw [Eval] at J
  have L : IsSuccLimit (b*(n:O)) :=
    Ordinal.isSuccLimit_mul_left (NativeMuFirstLevel.eps_limit E b1.pos)
      (by exact_mod_cast N)
  obtain ⟨j,JJ⟩ := Ordinal.lt_omega0.1 (Ordinal.mod_lt q omega0_pos.ne')
  have A := L.add_natCast_lt (L.add_natCast_lt J (chi (baseΩ b)
      (iotaT stdΩ (baseΩ b) (limPart q)))) j
  rw [muBase_eq_muTarget,phase_power E] at H
  unfold muTarget at H
  change (ω:O)^(b*(n:O)+1)≤(ω:O)^(
    iotaT stdΩ (baseΩ b) (limPart q)+((chi (baseΩ b) (iotaT stdΩ (baseΩ b) (limPart q)) : Nat):O)+q%ω) at H
  rw [JJ] at H
  exact (A.trans (lt_add_one _)).not_ge ((opow_le_opow_iff_right one_lt_omega0).1 H)

/-- The arithmetic limit test: cofinally many shifted finite degrees
of each width force the actual cycle-size arithmetic μ. -/
theorem arithmetic_cofinal_degrees_force_cycle {a : O}
    (E : IsEps a) (AB : a<towerID 1) (AH : a≤nativeChainIndex 1)
    (C : ∀ n : Nat, 0<n → ∀ z<a, ∃ b, z<b ∧ b<a ∧ IsEps b ∧ phase b n 1≤muBase 1 b) :
    a^ω≤muBase 1 a := by
  have W := AB.trans (towerID_lt_W 1)
  have pos := (one_lt_of_eps E).pos
  have ca (n : Nat) : card1*(n:O)≤coeff a := by
    rcases Nat.eq_zero_or_pos n with rfl|N
    · simp
    · have lc (z : O) (Z : z<a) :
        ∃ b∈S_trunc (card1*(n:O)) 0 a,z<b ∧ b<a := by
        obtain ⟨b,ZB,BA,EB,H⟩ := C n N z Z
        have BW := BA.trans W
        have L := arithmetic_shifted_degree_forces_coefficient EB BW n N H
        have arg := (mul_le_mul_right L card1).trans_eq (coeff_mul b)
        exact ⟨b,⟨zero_le.trans_lt ZB,EB,Or.inl ⟨BA.le,fun _=>arg⟩⟩,ZB,BA⟩
      obtain ⟨b,bS,_,BA⟩ := lc 0 pos
      obtain ⟨_,_,Q⟩ := S_trunc_closed AH lc ⟨b,bS,BA⟩
      have arg : card1*(card1*(n:O))≤argD stdΩ a := by
        rcases Q with ⟨_,H⟩|J
        · exact H AB
        · exact (J.not_ge AH).elim
      rw [←coeff_mul a] at arg
      exact (mul_le_mul_iff_right₀ (stdLadder.pos 1)).1 arg
  have Cω : card1*ω≤coeff a := by
    rw [(isNormal_mul_right (stdLadder.pos 1)).apply_of_isSuccLimit isSuccLimit_omega0]
    refine Ordinal.iSup_le fun j=>?_ 
    obtain ⟨n,N⟩ := Ordinal.lt_omega0.1 j.2
    exact N.symm ▸ ca n
  have aw : (ω:O)<a := by
    have J := (isNormal_opow one_lt_omega0).strictMono (one_lt_of_eps E)
    rwa [opow_one,E] at J
  obtain ⟨Rω,Fω⟩ := card_multiple_iota E W aw
  have Lim := Ordinal.isSuccLimit_mul_right (stdLadder.pos 1) isSuccLimit_omega0
  have Lω := limPart_eq_self_of_isSuccLimit Lim
  have TT : TRestr stdΩ a (limPart (card1*ω)) := Lω.symm ▸ Rω
  have Q := muTarget_mono_of_le E W TT (TRestr_limPart_of_TRestr (coeff_restricted E W)) Cω
  have J : a^ω≤muTarget a (card1*ω) := by
    rw [←show (ω:O)^(a*ω)=a^ω by rw [opow_mul,E]]
    unfold muTarget
    rw [Lω,Fω]
    exact (isNormal_opow one_lt_omega0).monotone (le_self_add.trans le_self_add)
  exact J.trans (Q.trans_eq (muBase_eq_muTarget a).symm)

/-- A native cycle with arithmetic width below cycle size has a
fixed finite degree absent on a whole final arithmetic interval,
although native exact donors of that degree remain cofinal there. -/
theorem native_unmatched_cycle_forces_cofinal_exact_degree_gaps {R : Rows}
    (hR : presents (·≤2) false R) {a : O} (E : IsEps a) (AB : a<towerID 1)
    (AH : a≤nativeChainIndex 1) (N : a^ω≤muVal R a) (W : muBase 1 a<a^ω) :
    ∃ n : Nat, 0<n ∧ ∃ z<a,
      (∀ b, z<b → b<a → IsEps b → muBase 1 b<phase b n 1) ∧
      ∀ c<a, ∃ b, c<b ∧ z<b ∧ b<a ∧ IsEps b ∧
        muBase 1 b<muVal R b ∧ muVal R b=phase b n 1 := by
  have fail : ¬(∀ n : Nat, 0<n → ∀ z<a, ∃ b, z<b ∧ b<a ∧ IsEps b ∧ phase b n 1≤muBase 1 b) :=
    fun C=>W.not_ge (arithmetic_cofinal_degrees_force_cycle E AB AH C)
  push Not at fail
  obtain ⟨n,NP,z,ZA,B⟩ := fail
  refine ⟨n,NP,z,ZA,B,?_⟩
  intro c CA
  obtain ⟨b,MB,BA,EB,H⟩ := (cycle_size_iff_cofinal_exact_finite_degrees hR AH E).1 N
    n NP (max c z) (max_lt CA ZA)
  have CB := (le_max_left c z).trans_lt MB
  have ZB := (le_max_right c z).trans_lt MB
  exact ⟨b,CB,ZB,BA,EB,(B b ZB BA EB).trans_eq H.symm,H⟩

open private lt_thetaLim_add sub_le_self_of_lt_Omega1 TRestr_add from
  LogicUnity.CrossRepo.WilkenBridgeFullBelowBHO
open DotWilkenBridgePolyPhase (exponent_lt_corridor)

/-- The repaired arithmetic also has the converse: above a whole
cycle coefficient, explicit lower θ arguments yield cofinally many
actual finite shifted-degree donors. -/
theorem arithmetic_cycle_iff_cofinal_exact_degrees {a : O}
    (E : IsEps a) (AB : a<towerID 1) (AH : a≤nativeChainIndex 1) :
    a^ω≤muBase 1 a ↔ ∀ n : Nat, 0<n → ∀ z<a,
      ∃ b, z<b ∧ b<a ∧ IsEps b ∧ muBase 1 b=phase b n 1 := by
  refine ⟨?_,?_⟩
  · intro H n NP z Z
    have W := AB.trans (towerID_lt_W 1)
    have a1 := one_lt_of_eps E
    have O1 := stdLadder.pos 1
    have aΩ := W.trans (oneInf_lt stdLadder)
    let q : O := card1*(n:O)
    let Δ : O := card1*q
    let b := thetaLim stdΩ 0 (Δ+z)
    have C (m : Nat) (M : 0<m) : card1*(m:O)≤coeff a := by
      have P : phase a m 1<a^ω := by
        rw [phase_power E m 1,←show (ω:O)^(a*ω)=a^ω by rw [opow_mul,E]]
        exact (isNormal_opow one_lt_omega0).strictMono (exponent_lt_corridor E m a1)
      exact arithmetic_shifted_degree_forces_coefficient E W m M (P.le.trans H)
    have wΩ : (ω:O)<card1 := omega0_lt_Omega_succ stdLadder
    have qA : q+1≤coeff a := by
      change card1*(n:O)+1≤coeff a
      have F : card1*(n:O)+1<card1*((n+1:Nat):O) := by
        rw [Nat.cast_succ,mul_add_one]
        exact add_lt_add_right (one_lt_omega0.trans wΩ) _
      exact F.le.trans (C (n+1) (Nat.succ_pos n))
    have q0 : 0<q := mul_pos O1 (by exact_mod_cast NP)
    have arg : card1*(q+1)≤arg0 stdΩ a :=
      ((mul_le_mul_right qA card1).trans_eq (coeff_mul a)).trans (Ordinal.mul_div_le _ _)
    have wa : (ω:O)<a := by
      have Q := (isNormal_opow one_lt_omega0).strictMono a1
      rwa [opow_one,E] at Q
    obtain ⟨R0,_⟩ := card_multiple_iota E W ((natCast_lt_omega0 n).trans wa)
    have TR := TRestr_mul_Omega1_of_TRestr E W R0
    have zΩ := Z.trans aΩ
    have HzT0 : TLim stdΩ 0 z := (TLim_zero_iff_lt_oneInf stdLadder zΩ).2 (Z.trans W)
    have HzT1 := TLim_mono stdLadder HzT0 1 (by decide)
    have ΔT := TLim_mono stdLadder TR.1 1 (by decide)
    have U : starLim stdΩ 0 z≤z := by
      rcases starLim_mem stdLadder HzT1 with L|L
      · rw [L]; exact zero_le
      · exact sub_le_self_of_lt_Omega1 L.1 zΩ
    have star : starLim stdΩ 0 (Δ+z)<a :=
      (starLim_add_le stdLadder ΔT HzT1).trans_lt (max_lt TR.2 (U.trans_lt Z))
    have At := isTheta0_of_eps_lt_oneInf E W
    obtain ⟨dom,_,Aeq⟩ := At.spec stdLadder
    have Arg : Δ+z<arg0 stdΩ a := by
      change card1*q+z<arg0 stdΩ a
      exact (add_lt_add_right zΩ _).trans_le ((mul_add_one card1 q).symm.trans_le arg)
    have Dm := Arg.trans dom
    have ba : b<a := by
      rw [←Aeq]
      exact (thetaLim_lt_thetaLim_iff stdLadder Dm dom).2
        (Or.inl ⟨Arg,by rw [Aeq]; exact star⟩)
    have zb : z<b := lt_thetaLim_add zΩ Dm
    have EB : IsEps b :=
      ((thetaLim_epsilon_iff stdLadder Dm).2 ((Ordinal.le_mul_left card1 q0).trans le_self_add)).1
    have BW := ba.trans W
    have qB : coeff b=q := by
      obtain ⟨Bdom,_,Beq⟩ := (isTheta0_of_eps_lt_oneInf EB BW).spec stdLadder
      have B0 : arg0 stdΩ b=Δ+z := (thetaLim_inj stdLadder Bdom Dm Beq).2
      have ArgD : argD stdΩ b=Δ := by
        change card1*((arg0 stdΩ b)/card1)=Δ
        rw [B0,show Δ=card1*q from rfl,Ordinal.mul_add_div _ O1.ne',
          Ordinal.div_eq_zero_of_lt zΩ,add_zero]
      unfold coeff
      rw [ArgD,show Δ=card1*q from rfl,Ordinal.mul_div_cancel _ O1.ne']
    have limitD : IsSuccLimit (card1*(n:O)) :=
      Ordinal.isSuccLimit_mul_left (Wilken2021.isSuccLimit_of_eps (mu_eps_succ stdLadder 0))
        (by exact_mod_cast NP)
    have Lq : limPart q=q := limPart_eq_self_of_isSuccLimit limitD
    have Mq : q%ω=0 := mod_omega0_eq_zero_of_isSuccLimit limitD
    have wb : (ω:O)<b := by
      have G := (isNormal_opow one_lt_omega0).strictMono (one_lt_of_eps EB)
      rwa [opow_one,EB] at G
    obtain ⟨_,EV⟩ := card_multiple_iota EB BW ((natCast_lt_omega0 n).trans wb)
    have chi1 : chi (baseΩ b) (b*(n:O))=1 := by
      obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero NP.ne'
      rw [Nat.cast_succ,mul_add_one,chi_add (baseLadder (.inr EB : IsE1 b)) _ (one_lt_of_eps EB).pos.ne']
      simpa only [baseΩ_zero] using (chi_Omega0 (Ω:=baseΩ b))
    refine ⟨b,zb,ba,EB,?_⟩
    rw [phase_power EB,muBase_eq_muTarget]
    change muTarget b (coeff b)=(ω:O)^(b*(n:O)+1)
    rw [qB,muTarget,Lq,Mq,show q=card1*(n:O) from rfl,EV,chi1]
    simp only [Nat.cast_one,add_zero]
  · intro X
    apply arithmetic_cofinal_degrees_force_cycle E AB AH
    intro n N z Z
    obtain ⟨b,Zb,Bb,Eb,Mb⟩ := X n N z Z
    exact ⟨b,Zb,Bb,Eb,Mb.ge⟩

theorem arithmetic_cycle_iff_cofinal_degrees {a : O}
    (E : IsEps a) (AB : a<towerID 1) (AH : a≤nativeChainIndex 1) :
    a^ω≤muBase 1 a ↔ ∀ n : Nat, 0<n → ∀ z<a,
      ∃ b, z<b ∧ b<a ∧ IsEps b ∧ phase b n 1≤muBase 1 b := by
  refine ⟨?_,arithmetic_cofinal_degrees_force_cycle E AB AH⟩
  intro C n N z Z
  obtain ⟨b,Zb,Bb,Eb,Mb⟩ := (arithmetic_cycle_iff_cofinal_exact_degrees E AB AH).1 C n N z Z
  exact ⟨b,Zb,Bb,Eb,Mb.ge⟩

/-- Sharp repaired arithmetic classification of finite shifted widths.
One ordinal coefficient, with no native comparison assumption,
decides whether the phase is below, on, or above the exact wall. -/
theorem arithmetic_exact_degree_by_coefficient {a : O}
    (E : IsEps a) (W : a<oneInf stdΩ) (n : Nat) (N : 0<n) :
    (phase a n 1≤muBase 1 a ↔ card1*(n:O)≤coeff a) ∧
    (muBase 1 a=phase a n 1 ↔ coeff a=card1*(n:O)) := by
  let q := card1*(n:O)
  have a1 := one_lt_of_eps E
  have aw : (ω:O)<a := by
    have J := (isNormal_opow one_lt_omega0).strictMono a1
    rwa [opow_one,E] at J
  obtain ⟨T,V⟩ := card_multiple_iota E W ((natCast_lt_omega0 n).trans aw)
  have QL : IsSuccLimit q := Ordinal.isSuccLimit_mul_left
    (Wilken2021.isSuccLimit_of_eps (mu_eps_succ stdLadder 0)) (by exact_mod_cast N)
  have L := limPart_eq_self_of_isSuccLimit QL
  have Mod := mod_omega0_eq_zero_of_isSuccLimit QL
  have Chi : chi (baseΩ a) (a*(n:O))=1 := by
    obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero N.ne'
    rw [Nat.cast_succ,mul_add_one,chi_add (baseLadder (.inr E : IsE1 a)) _ a1.pos.ne']
    simpa only [baseΩ_zero] using (chi_Omega0 (Ω:=baseΩ a))
  have Qexact : muTarget a q=phase a n 1 := by
    unfold muTarget
    rw [L,Mod,V,Chi,phase_power E]
    simp only [Nat.cast_one,add_zero]
  have TR := TRestr_limPart_of_TRestr (coeff_restricted E W)
  have TL : TRestr stdΩ a (limPart q) := L.symm ▸ T
  have Q1 : muTarget a (q+1)=(ω:O)^(a*(n:O)+2) := by
    unfold muTarget
    rw [limPart_add_one,L,V,Chi,mod_omega0_add_one,Mod,zero_add,Nat.cast_one,add_assoc,
      one_add_one_eq_two]
  have TL1 : TRestr stdΩ a (limPart (q+1)) := (limPart_add_one q).symm ▸ TL
  refine ⟨⟨arithmetic_shifted_degree_forces_coefficient E W n N,?_⟩,⟨?_,?_⟩⟩
  · intro H
    exact Qexact.symm.trans_le ((muTarget_mono_of_le E W TL TR H).trans_eq
      (muBase_eq_muTarget a).symm)
  · intro H
    have Lo : q≤coeff a := arithmetic_shifted_degree_forces_coefficient E W n N H.ge
    refine Lo.antisymm' (le_of_not_gt fun U=>?_ )
    have M := muTarget_mono_of_le E W TL1 TR (Order.add_one_le_of_lt U)
    have S : phase a n 1<muTarget a (q+1) := by
      rw [Q1,phase_power E]
      apply (isNormal_opow one_lt_omega0).strictMono
      exact (add_lt_add_iff_left _).2 (by norm_num)
    exact S.not_ge (M.trans_eq ((muBase_eq_muTarget a).symm.trans H))
  · intro H
    rw [muBase_eq_muTarget]
    change muTarget a (coeff a)=_
    rw [H]
    exact Qexact

open DotWilkenBridgeEarlyRestartHasExtraHosts (early_restart_forces_cofinal_off_G_mu_gap)
open DotWilkenBridgeSecondTowerTheta (point point_lt_BHO)
open DotWilkenHeight (FirstChartBeyondCycle)
open AnswerCoreFirstChainThreshold (firstChartBeyondCycle_lt_nativeChainIndex_one)
open DotWilkenBridgeFirstRestartUpper (first_native_restart_le_point)

/-- An early restart gives cofinal witnesses of a *finite-degree*
coefficient gap, not just extra native cycle bases. Every witness is
an actual exact native shifted degree with strictly insufficient
uncollapsed Wilken coefficient. -/
theorem early_restart_forces_cofinal_finite_coefficient_gaps {R : Rows}
    (hR : presents (·≤2) false R) (H : FirstChartBeyondCycle R<point) :
    ∀ z<FirstChartBeyondCycle R,
      ∃ b, z<b ∧ b<FirstChartBeyondCycle R ∧ IsEps b ∧
        ∃ n : Nat, 0<n ∧ muVal R b=phase b n 1 ∧ coeff b<card1*(n:O) := by
  intro z Z
  have B0 : (0:O)<FirstChartBeyondCycle R := zero_le.trans_lt Z
  obtain ⟨k,ZA,AB,E,M,_,W,_⟩ := early_restart_forces_cofinal_off_G_mu_gap hR H z 0 Z B0
  have AH := AB.trans (firstChartBeyondCycle_lt_nativeChainIndex_one hR)
  have aB := AB.trans (H.trans point_lt_BHO)
  obtain ⟨n,NP,c,CA,_,D⟩ :=
    native_unmatched_cycle_forces_cofinal_exact_degree_gaps hR E aB AH.le M.ge (W.trans_eq M)
  obtain ⟨b,ZB,CB,BA,EB,BG,Mb⟩ := D z ZA
  have WB := BA.trans (aB.trans (towerID_lt_W 1))
  have Q : coeff b<card1*(n:O) := lt_of_not_ge fun L=>
    BG.not_ge (Mb.trans_le ((arithmetic_exact_degree_by_coefficient EB WB n NP).1.2 L))
  exact ⟨b,ZB,BA.trans AB,EB,n,NP,Mb,Q⟩

#print axioms arithmetic_shifted_degree_forces_coefficient
#print axioms arithmetic_cofinal_degrees_force_cycle
#print axioms native_unmatched_cycle_forces_cofinal_exact_degree_gaps
#print axioms arithmetic_cycle_iff_cofinal_exact_degrees
#print axioms arithmetic_cycle_iff_cofinal_degrees
#print axioms arithmetic_exact_degree_by_coefficient
#print axioms early_restart_forces_cofinal_finite_coefficient_gaps
end
end LogicUnity.CrossRepo.DotWilkenBridgeArithmeticDegreeClosure
