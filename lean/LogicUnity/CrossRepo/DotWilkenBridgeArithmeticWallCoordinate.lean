import LogicUnity.CrossRepo.DotWilkenBridgeExactWidthBeforeNext
import LogicUnity.CrossRepo.DotWilkenBridgeGlobalWall

namespace LogicUnity.CrossRepo.DotWilkenBridgeArithmeticWallCoordinate
open Ordinal Order OriginalProblems.Patterns Wilken2021
open scoped Classical Ordinal
open DotAnswerCoreWall (O A)
open RnKappaRecursion RnCarlsonRow2Recurrence
open DotWilkenHeight RelativeBelowEpsilon RelativeBelowEpsilonCaps NativeMuFirstLevel
open DotWilkenBridgeWidthBeforeNextEps DotWilkenBridgeRelativeWallAdd
open DotWilkenBridgeGridCoordinates DotWilkenBridgeRelativeGridAgreement
open DotWilkenBridgeGlobalWall DotWilkenBridgeNextEpsilonCone
open DotWilkenBridgeEpsilonGridIdentity DotWilkenBridgeLowKappaLinear
open DotWilkenBridgePaperEnumeration (lambda_lt_nextEps_of_mu_lt_nextEps)
open Wilken2021W82CountableBlockKappaDepth
open Wilken2021W98RecursiveEmptyScopeKappa
open Wilken2021W177CriticalKappaEvaluation (tracking_pair_from_state)
open Wilken2021W43CanonicalLambda (epsilon_delta_ne_zero lambda_in_segment)
open HeightStopsTerminalCaps (nextEps nextEps_isEps lt_nextEps)
noncomputable section
set_option maxHeartbeats 1200000

theorem repaired_wall_coordinate_below_next {a : O} (E : IsEps a) (H : a≤towerID 1)
    (M1 : 1<muBase 1 a) (M : muBase 1 a<nextEps a) :
    (trackingPair [] a).total/a=
      muBase 1 a+relativeWallIndex a (rhoOp (baseΩ a) (muBase 1 a))/a := by
  let m := muBase 1 a
  let r := rhoOp (baseΩ a) m
  let v := lambdaOp stdΩ (baseΩ a) a
  have p := (one_lt_of_eps E).pos
  have I := eps_first_sector_bho_inf H
  have J : a < oneInf stdΩ := by simpa [infOp_one] using I
  have L := lambda_lt_nextEps_of_mu_lt_nextEps E J M
  have θ := evalTheta (.inl rfl : IsE1 (1:O)) (epsP₁₉ E) (one_lt_of_eps E).le I
  rw [baseΩ_one] at θ
  have d := epsilon_delta_ne_zero (.inl rfl : IsE1 (1:O)) E (one_lt_of_eps E)
    (by simpa only [baseΩ_one] using θ)
  have Δ := (lemma_3_14a stdLadder (baseLadder (.inr E)) (baseΩ_zero a) θ
    (by simpa only [baseΩ_one] using d)).2
  have N : muOp stdΩ (baseΩ a) a=m := by simp only [m,muBase,baseΩ_one]
  rw [N] at Δ
  change v=r+zetaDeg stdΩ a at Δ
  change v<nextEps a at L
  have z := (zetaDeg_le_argE a).trans_lt (argE_lt_self stdLadder θ)
  have R : r<nextEps a := (le_self_add.trans_eq Δ.symm).trans_lt L
  let S := singletonScope a E I
  have Cap : S.stack.cap=v := by
    change lambdaOp (baseΩ primaryBlock.floor) (baseΩ a) a=v
    rw [primary_floor,baseΩ_one]
  let s : State primaryBlock := ⟨S.stack,v,S.legal,Cap.ge,by
    change lambdaOp stdΩ (baseΩ a) a < infOp a
    simpa only [baseΩ_one] using lambda_in_segment (.inl rfl) E (one_lt_of_eps E) I⟩
  have P := tracking_pair_from_state s (by change [a]≠[]; simp)
  change trackingPair [a] v=localCountableFix s at P
  have G := (relativeWall_repaired_same_grid rfl rfl E H s rfl L).1
  change (localCountableFix s).total/a=relativeWallIndex a v/a at G
  have Rw := relativeWall_add_subbase E R z
  have D : (trackingPair [a] v).total/a=relativeWallIndex a r/a := by
    rw [P,G,Δ,Rw,(grid_add_small E z).1]
  have V := repaired_principal_nu_next_epsilon E H (muBase_principal 1 a)
    M1 le_rfl M.le S (singleton_scope_mu E I)
  have abs : a+a*m=a*m := by
    have T : IsAddPrincipal (a*m) := eval_mul_principal (epsP₁₉ E) (muBase_principal 1 a)
    exact T.1.add_eq_right (by simpa only [mul_one] using mul_lt_mul_of_pos_left M1 p)
  rw [global_epsilon_wall_formula E I M1,first_sector_epsilon_grid_identity E H,V,←add_assoc,abs]
  change (a*m+(trackingPair [a] v).total)/a=m+relativeWallIndex a r/a
  rw [Ordinal.mul_add_div _ p.ne',D]

theorem rho_at_limit_power {a η : O} (L : IsSuccLimit η) :
    rhoOp (baseΩ a) ((ω:O)^η)=a*η := by
  obtain ⟨n,F⟩ := exists_lim_nat η
  cases n with
  | zero =>
    simp only [Nat.cast_zero,add_zero] at F
    have log : logend ((ω:O)^η)=η := by
      have G := opow_logend_of_principal (isPrincipal_add_omega0_opow η)
        (opow_pos η omega0_pos).ne'
      exact (Ordinal.isNormal_opow one_lt_omega0).strictMono.injective G
    rw [rhoOp_eq (k:=0) (omega0_dvd_limPart η) (log.trans (by simpa using F)),
      Nat.zero_sub,Nat.cast_zero,add_zero,baseΩ_zero,←F]
  | succ n =>
    rw [Nat.cast_succ,←add_assoc] at F
    exact ((L.add_one_lt ((lt_add_one (limPart η+n)).trans_eq F.symm)).ne F.symm).elim

/-- At a successor terminal exponent, the arithmetic ρ query has
relative wall exactly the preceding native power cap, assuming
that the preceding power is actually nonterminal on the native
side. No agreement of κ factors is required. -/
theorem rho_terminal_successor_relative_cap {R : Rows} (hR : presents (·≤2) false R)
    {a η : O} (aA : a<A) (E : IsEps a) (I : a < infOp 1)
    (N : (ω:O)^η<muVal R a) (B : (ω:O)^(η+1)<nextEps a) :
    relativeWallIndex a (rhoOp (baseΩ a) ((ω:O)^(η+1)))=powerCap R a η := by
  let l := limPart η
  let χ := chi (baseΩ a) l
  have CE := nextEps_isEps a
  have ac := lt_nextEps a
  have eta := ((lt_add_one η).le.trans (right_le_opow _ one_lt_omega0)).trans_lt B
  obtain ⟨n,F⟩ := exists_lim_nat η
  change η=l+(n:O) at F
  have lc : l<nextEps a := (le_self_add.trans_eq F.symm).trans_lt eta
  have lN := (opow_le_opow_right omega0_pos (le_self_add.trans_eq F.symm)).trans_lt N
  have ΩL : l=0 ∨ IsSuccLimit l := by
    obtain ⟨q,hq⟩ := omega0_dvd_limPart η
    rcases eq_zero_or_pos q with rfl|q0
    · exact .inl (hq.trans (mul_zero _))
    · have Q : l=ω*q := hq
      exact .inr (Q.symm ▸ isSuccLimit_mul_left isSuccLimit_omega0 q0)
  have χle : χ≤1 := chi_le_one l
  have log : logend ((ω:O)^(η+1))=η+1 := by
    have G := opow_logend_of_principal (isPrincipal_add_omega0_opow (η+1))
      (opow_pos _ omega0_pos).ne'
    exact (isNormal_opow one_lt_omega0).strictMono.injective G
  have Lg : logend ((ω:O)^(η+1))=l+((n+1:ℕ):O) := by
    rw [log,F,Nat.cast_succ,add_assoc]
  have ρ : rhoOp (baseΩ a) ((ω:O)^(η+1))=a*(l+((n+1-χ:ℕ):O)) := by
    rw [rhoOp_eq (omega0_dvd_limPart η) Lg,baseΩ_zero]
  have base : powerCap R a l =
      if χ=1 then relativeWallIndex a (a*l) else relativeWallIndex a (a*l)+a := by
    rcases ΩL with z|lim
    · have Cz : χ=0 := by
        change chi (baseΩ a) l=0
        rw [z]
        exact chi_of_lt (by simpa only [baseΩ_zero] using (one_lt_of_eps E).pos)
      rw [Cz,if_neg (by decide : ¬(0:ℕ)=1),z,mul_zero,
        relativeWall_lt_base E (one_lt_of_eps E).pos,zero_add]
      rw [z] at lN
      simpa using powerCap_below_base hR aA E (one_lt_of_eps E).pos lN
    · exact native_powerCap_at_limit_before_next hR aA E I lim lc lN
  have P : powerCap R a η=powerCap R a l+a*(n:O) := F.symm ▸ width_power_add_nat hR aA E n (F ▸ N)
  have G (j : ℕ) (H : j≤n+1) :
      relativeWallIndex a (a*(l+(j:O)))=relativeWallIndex a (a*l)+a*(j:O) := by
    apply relativeWall_at_grid_nat E
    have S : l+(j:O)≤η+1 := by
      rw [F,add_assoc,←Nat.cast_succ]
      exact (add_le_add_iff_left _).2 (by exact_mod_cast H)
    exact eps_mul_lt CE ac (S.trans_lt ((right_le_opow _ one_lt_omega0).trans_lt B))
  rw [ρ,P,base]
  by_cases χ1 : χ=1
  · rw [χ1,Nat.add_sub_cancel,if_pos rfl,G n (Nat.le_succ _)]
  · have χ0 : χ=0 := by omega
    rw [χ0,Nat.sub_zero,if_neg (by decide : ¬(0:ℕ)=1),G (n+1) le_rfl,Nat.cast_succ,mul_add_one]
    simp only [add_assoc]
    congr 1
    calc
      a*(n:O)+a = a*((n:O)+1) := (mul_add_one _ _).symm
      _ = a*(1+(n:O)) := congrArg (a*·) (by exact_mod_cast Nat.add_comm n 1)
      _ = a+a*(n:O) := by rw [mul_add,mul_one]

#print axioms repaired_wall_coordinate_below_next
#print axioms rho_at_limit_power
#print axioms rho_terminal_successor_relative_cap
end
end LogicUnity.CrossRepo.DotWilkenBridgeArithmeticWallCoordinate
