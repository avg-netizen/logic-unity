import LogicUnity.CrossRepo.DotWilkenBridgeLimitCarryGate
import LogicUnity.CrossRepo.DotWilkenBridgeVeblenLower
import LogicUnity.CrossRepo.HeightStopsTernaryVeblen
import LogicUnity.CrossRepo.DotWilkenBridgeMarkedNativeCut
import LogicUnity.CrossRepo.Wilken2021W22Witness

namespace LogicUnity.CrossRepo.DotWilkenBridgeTernaryLimit
open Classical Ordinal OriginalProblems.Patterns Wilken2021
open scoped Ordinal
open DotAnswerCoreWall (O)
open NativeMuFirstLevel (nativeChainIndex_one_data nextEps_spec)
open DotWilkenHeight (nativeChainIndex)
open HeightStopsTerminalCaps (nextEps)
open HeightStopsTernaryVeblen
open HeightThetaSvo (omega0_lt_Ω₁ theta_std_two_one_mul_add bigTheta_std_two_three_one)
open RnTernaryVeblen (phiOmega00 omega0_opow_phiOmega00)
open RnCarlsonRow2Recurrence (muVal nuVal)
open DotWilkenBridgeMarkedNativeCut (cutGrid)
open Wilken2021W22Witness

noncomputable abbrev τ : O := phiOmega00
noncomputable abbrev Ω : O := stdΩ 1
noncomputable abbrev d : O := Ω*(Ω*ω)

theorem ternary_limit_wilken_mu : muBase 1 τ=τ^ω := by
  let L := stdLadder
  have E : IsEps τ := omega0_opow_phiOmega00
  let M := baseLadder (.inr E)
  have T1 : d=Ω^((2:O))*ω := by
    change Ω*(Ω*ω)=Ω^((2:O))*ω
    rw [show (2:O)=1+1 by norm_num,opow_add,opow_one,←mul_assoc]
  have hlt : d<Ω^Ω := by
    rw [T1]
    have h : (2:O)+1<Ω := (natCast_lt_omega0 3).trans omega0_lt_Ω₁
    have u : Ω^(2:O)*ω<Ω^((2:O)+1) := by
      rw [opow_add_one]
      exact (Ordinal.isNormal_mul_right (opow_pos _ (L.pos 1))).strictMono omega0_lt_Ω₁
    exact u.trans ((opow_lt_opow_iff_right (L.one_lt 0)).2 h)
  have A2 : d<thetaSup stdΩ 2 1 :=
    hlt.trans (bigTheta_std_two_three_one ▸ lt_thetaSup (n:=2) (j:=1) L (by decide) 3)
  have dD : d<thetaLimSup stdΩ 1 := A2.trans_le (Ordinal.le_iSup (fun n=>thetaSup stdΩ (n+2) 1) 0)
  have eval : thetaLim stdΩ 0 d=τ := by
    rw [thetaLim_eq L (by decide) A2,T1]
    exact theta_std_two_zero_opow_two_mul_omega
  have arg : argD stdΩ τ=d := by
    rw [←eval]
    have U := theta0_argD L (s:=0) (d:=d) (by simpa only [add_zero] using dD)
      (dvd_mul_right _ _) (L.pos 1)
    simpa only [add_zero] using U
  have e0 : thetaLim stdΩ 1 (Ω+1)=d := by
    have A : Ω+1<dom stdΩ 2 1 := by
      rw [dom,if_neg (by decide : ¬ 1+1<(2:ℕ))]
      exact L.add_one_lt (L.lt_succ 1)
    rw [thetaLim_eq_of_lt_dom L (by decide : (1:ℕ)<2) A]
    have U := theta_std_two_one_mul_add (L.one_lt 0) (L.one_lt 0)
    rw [T1]; simpa only [mul_one,opow_one,one_add_one_eq_two] using U
  have t0 : TLim stdΩ 0 (Ω+1) :=
    .add ((UpperClosed.omega L (m:=0) (k:=1) (by decide)).tlimZero L)
      ((UpperClosed.small (Ω:=stdΩ) (m:=0) (x:=1) le_rfl).tlimZero L)
  have td : TLim stdΩ 0 d := e0 ▸ .high (by decide)
    ((L.add_one_lt (L.lt_succ 1)).trans (L.lt_succ 2)) t0
  have τI : τ<oneInf stdΩ := eval ▸ (theta0_data L dD td).2
  have a1 := one_lt_of_eps E
  have P : ∃ n, IT stdΩ (baseΩ τ) n (Ω*ω) (τ*ω) := by
    refine ⟨1,?_⟩
    have x := IT.theta (n:=0) (k:=0) (Ω:=stdΩ) (Ωα:=baseΩ τ)
      ((L.one_lt 0).trans ((L.lt_succ 1).trans (Omega_lt_thetaLimSup L 1)))
      (IT.par (by simpa only [baseΩ_zero] using a1))
    rw [thetaLim_one_general L,thetaLim_one_general M,baseΩ_zero] at x
    exact x
  obtain ⟨n,H⟩ := P
  have iota := iotaT_eq L M τI H
  have ch : chi (baseΩ τ) (τ*ω)=0 := by
    have aL : τ+1<(baseΩ τ) 1 := M.add_one_lt (by simpa only [baseΩ_zero] using M.lt_succ 0)
    have C : ω^(τ+1)=τ*ω := by rw [opow_add_one,E]
    rw [←C,chi_opow M E aL,chi_add M _ one_ne_zero]
    exact chi_of_lt (by simpa only [baseΩ_zero] using a1)
  have div : d/Ω=Ω*ω := Ordinal.mul_div_cancel _ (L.pos 1).ne'
  have DV : (ω:O)∣Ω*ω := by
    exact dvd_mul_of_dvd_left
      (principal_dvd_of_le isPrincipal_add_omega0 omega0_pos.ne' (L.principal 1)
        (L.pos 1).ne' omega0_lt_Ω₁.le) _
  unfold muBase
  rw [baseΩ_one,muOp,arg,div]
  change ω^(iotaT stdΩ (baseΩ τ) (limPart (Ω*ω)) +
    ↑(chi (baseΩ τ) (iotaT stdΩ (baseΩ τ) (limPart (Ω*ω)))) + (Ω*ω)%ω)=_
  have mod := (Ordinal.dvd_iff_mod_eq_zero).1 DV
  have lp : limPart (Ω*ω)=Ω*ω := by
    simpa only [mod,add_zero] using limPart_add_mod (Ω*ω)
  rw [lp,iota,ch,Nat.cast_zero,mod,add_zero,add_zero]
  exact (opow_mul _ _ _).trans (congrArg (·^ω) E)

/-- The arithmetic comparison at this limit becomes a concrete
diagnostic against equality with the first native three-chain host. -/
theorem strict_mismatch_if_ternary_limit_is_first_native_host {R : Rows}
    (hR : presents (·≤2) false R) (H : τ=nativeChainIndex 1) :
    muBase 1 τ<muVal R τ := by
  rw [ternary_limit_wilken_mu,H]
  have Y := (nativeChainIndex_one_data hR).2.1
  rw [Y]
  have N := (nextEps_spec (nativeChainIndex 1))
  have ep := N.2.1
  have np := zero_lt_one.trans (one_lt_of_eps ep)
  have J : (ω:O)<nextEps (nativeChainIndex 1) := by
    have a1 := one_lt_of_eps ep
    exact ((opow_one (ω:O)).symm.trans_lt ((opow_lt_opow_iff_right one_lt_omega0).2 a1)).trans_eq ep
  have C : IsPrincipal (·*·) (nextEps (nativeChainIndex 1)) := (epsMult₁₉ ep).1
  have Eτ : (ω:O)^nativeChainIndex 1=nativeChainIndex 1 := H ▸ omega0_opow_phiOmega00
  calc
    nativeChainIndex 1 ^ ω = ω^(nativeChainIndex 1*ω) := by rw [opow_mul,Eτ]
    _ < nextEps (nativeChainIndex 1) := ((opow_lt_opow_iff_right one_lt_omega0).2 (C N.1 J)).trans_eq ep

set_option pp.fullNames true in
#print axioms ternary_limit_wilken_mu
set_option pp.fullNames true in
#print axioms strict_mismatch_if_ternary_limit_is_first_native_host
/-- The native calculation reaches the first marked carry here, but
its current unconditional upper bound is the next ordinary epsilon. -/
theorem native_ternary_limit_bounds {R : Rows} (hR : presents (·≤2) false R) :
    τ*ω≤muVal R τ ∧ muVal R τ≤nextEps τ := by
  have E : (ω:O)^τ=τ := omega0_opow_phiOmega00
  have pp := (RnTernaryVeblen.isSuccLimit_of_opow_eq E).bot_lt
  have aA := RnTernaryVeblen.phiOmega00_lt_canonicalAnswer
  have hmem : τ ∈ Set.range (FiniteArityVeblen.Sec 1 RnTernaryVeblen.F ω) := by
    refine ⟨0, ?_⟩
    simp [τ,phiOmega00,FiniteArityVeblen.V,FiniteArityVeblen.sec_zero_len,veblenWith_zero]
  have hf : RnTernaryVeblen.tveb 0 τ 0=τ := by
    have h := (LogicUnity.Lanes.AstraA6.mem_range_finiteVeblen_leading 0 RnTernaryVeblen.F_normal
      RnTernaryVeblen.F_pos omega0_ne_zero).1 hmem 0 omega0_pos
    simpa [RnTernaryVeblen.tveb,RnTernaryVeblen.sec,FiniteArityVeblen.Sec,
      FiniteArityVeblen.V,LogicUnity.Lanes.AstraA6.leadingCoordinates,
      LogicUnity.Lanes.AstraA6.finiteVeblen] using h
  rw [RnTernaryVeblen.tveb_zero_eq_veblen] at hf
  have C := DotWilkenBridgeVeblenLower.self_exceeding_mu_at_every_gamma hR aA pp hf
  refine ⟨DotWilkenHeight.mu_self_exceeds_to_mul_omega hR aA E C,?_⟩
  have bound : τ≤nativeChainIndex 1 := RnTernaryVeblen.phiOmega00_le_valueIndex_chain2
  rcases bound.lt_or_eq with lt|eq
  · exact (muVal_lt_nextEps_of_eps_lt_nativeChainIndex_one hR lt E).le
  · exact (eq.symm ▸ (nativeChainIndex_one_data hR).2.1).le

set_option pp.fullNames true in
#print axioms native_ternary_limit_bounds
/-- At the actual Wilken ternary limit, the missing lower direction
is precisely a marked native row-two reach, not a claim about a
coordinate in the arithmetic model. -/
theorem ternary_limit_lower_bridge_iff_native_carry {R : Rows}
    (hR : presents (·≤2) false R) :
    muBase 1 τ≤muVal R τ ↔
      ∃ ξ≤muVal R τ,
        R 2 (nuVal R τ ξ) (cutGrid R τ ξ (τ*ω)) ∧
        R 2 (nuVal R τ ξ) (cutGrid R τ ξ (τ*ω+1)) ∧
        R 1 (cutGrid R τ ξ (τ*ω)) (cutGrid R τ ξ (τ*ω+1)) ∧
        ¬R 2 (cutGrid R τ ξ (τ*ω)) (cutGrid R τ ξ (τ*ω+1)) := by
  have E : (ω:O)^(τ*ω)=τ^ω := (opow_mul _ _ _).trans (congrArg (·^ω) omega0_opow_phiOmega00)
  rw [ternary_limit_wilken_mu,←E]
  exact DotWilkenBridgeLimitCarryGate.first_cycle_limit_carry_gate hR
    RnTernaryVeblen.phiOmega00_lt_canonicalAnswer omega0_opow_phiOmega00

set_option pp.fullNames true in
#print axioms ternary_limit_lower_bridge_iff_native_carry
end LogicUnity.CrossRepo.DotWilkenBridgeTernaryLimit
