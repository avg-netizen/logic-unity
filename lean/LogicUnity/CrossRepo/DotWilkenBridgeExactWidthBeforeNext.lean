import LogicUnity.CrossRepo.DotWilkenBridgeWidthBeforeNextEps

namespace LogicUnity.CrossRepo.DotWilkenBridgeExactWidthBeforeNext
open Ordinal Order OriginalProblems.Patterns Wilken2021
open scoped Classical Ordinal
open DotAnswerCoreWall (O A admissible_epsilon)
open RnKappaRecursion RnCarlsonRecurrence RnCarlsonRow2Recurrence
open DotWilkenHeight RelativeBelowEpsilon RelativeBelowEpsilonCaps NativeMuFirstLevel RelativeKappaWallRecurrence
open DotWilkenBridgeRelativeWallAdd DotWilkenBridgeGridCoordinates
open DotWilkenBridgeNativeRelativeChi DotWilkenBridgeRelativeGridAgreement
open DotWilkenBridgeArithmetic DotWilkenBridgeEpsilonGridIdentity DotWilkenBridgeLowKappaLinear
open DotWilkenBridgeWidthBeforeNextEps DotWilkenBridgeNextEpsilonCone
open HeightStopsTerminalCaps (nextEps nextEps_isEps lt_nextEps)
open Wilken2021W82CountableBlockKappaDepth
open Wilken2021W98RecursiveEmptyScopeKappa
open Wilken2021W177CriticalKappaEvaluation (tracking_pair_from_state)
open Wilken2021W85ReferenceStackRealization (nu_query_scope)
open Wilken2021W37FullLocalNu (queried depthOffset dualAt)
open DotWilkenBridgeNuRayReduction (fixedOffset)
noncomputable section
set_option maxHeartbeats 1600000

theorem chi_logend_below_next {a g : O} (E : IsEps a) (I : a < infOp 1)
    (G : g<nextEps a) : chi (baseΩ a) g=chi (baseΩ a) (logend g) := by
  by_cases z : g=0
  · subst g; simp [logend]
  let L := baseLadder (.inr E)
  have A : (ω:O)^a=a := E
  have E0 : (ω:O)^(baseΩ a 0)=baseΩ a 0 := by simpa only [baseΩ_zero] using A
  have C := nextEps_inside_relative_ladder E I
  have lG := ((right_le_opow (logend g) one_lt_omega0).trans_eq (opow_logend z)).trans (tEnd_le z)
  have Eq : (ω:O)^logend g=tEnd g := opow_logend z
  rw [chi_tEnd L z]
  change chi (baseΩ a) (tEnd g)=_
  rw [←Eq,chi_opow L E0 (lG.trans_lt (G.trans C))]

theorem fixedOffset_sameGrid_relative {a g : O} (E : IsEps a) (H : a≤towerID 1)
    (G : g<muBase 1 a) (X : queried a g<nextEps a) :
    SameGrid a (fixedOffset a g) (relativeWallIndex a (queried a g)) := by
  have I := eps_first_sector_bho_inf H
  let S := singletonScope a E I
  obtain ⟨C,B⟩ := nu_query_scope S.legal ((singleton_scope_mu E I).symm ▸ G)
  let s : State primaryBlock := ⟨S.stack,queried a g,S.legal,C,B⟩
  have P := tracking_pair_from_state s (by change [a]≠[]; simp)
  change trackingPair [a] (queried a g)=localCountableFix s at P
  have W := relativeWall_repaired_same_grid (C:=primaryBlock) rfl rfl E H s rfl X
  change SameGrid a ((trackingPair [a] (queried a g)).total) (relativeWallIndex a (queried a g))
  rwa [P]

private theorem grid_eq_on_succ {a v w : O} (E : IsEps a)
    (H : SameGrid a v w) (W : SuccGrid a w) : v=w := by
  have Z := ((succGrid_iff_coords (one_lt_of_eps E).pos).1 W).1
  have Y := H.2.2 Z
  have V0 := Ordinal.div_add_mod v a
  have W0 := Ordinal.div_add_mod w a
  rw [Y,add_zero,H.1] at V0
  rw [Z,add_zero] at W0
  exact V0.symm.trans W0

private theorem grid_same_after_add_base {a v w : O} (E : IsEps a)
    (H : SameGrid a v w) : v+a=w+a := by
  have F (x : O) : x+a=a*(x/a+1) := by
    calc
      x+a = (a*(x/a)+x%a)+a := congrArg (·+a) (Ordinal.div_add_mod x a).symm
      _ = _ := by
        rw [add_assoc,(principal_of_eps E).add_eq_right (Ordinal.mod_lt x (one_lt_of_eps E).pos.ne'),mul_add_one]
  rw [F v,F w,H.1]

theorem native_powerCap_matches_repaired_offset {R : Rows} (hR : presents (·≤2) false R)
    {a g : O} (aA : a<A) (E : IsEps a) (H : a≤towerID 1)
    (N : g<muVal R a) (M : g<muBase 1 a) :
    powerCap R a (logend g)=fixedOffset a g+(dualAt a g:O)*a := by
  let c := nextEps a
  let η := logend g
  let l := limPart η
  let χ := chi (baseΩ a) l
  have ac : a<c := lt_nextEps a
  have ce : IsEps c := nextEps_isEps a
  have I := eps_first_sector_bho_inf H
  have gC : g<c := M.trans_le (mu_le_next_epsilon_through_BHO E H)
  have ηN : (ω:O)^η<muVal R a := by
    by_cases z : g=0
    · subst g
      simpa [η,logend] using one_lt_omega0.trans_le (omega0_le_muVal hR aA E)
    · exact ((opow_logend z).trans_le (tEnd_le z)).trans_lt N
  have ηC : η<c := by
    by_cases z : g=0
    · subst g; simpa [η,logend] using ac.bot_lt
    · exact ((right_le_opow η one_lt_omega0).trans_eq (opow_logend z)).trans_lt
        ((tEnd_le z).trans_lt gC)
  obtain ⟨n,F⟩ := exists_lim_nat η
  change η=l+(n:O) at F
  have lc : l<c := (le_self_add.trans_eq F.symm).trans_lt ηC
  have lN : (ω:O)^l<muVal R a :=
    (opow_le_opow_right omega0_pos (le_self_add.trans_eq F.symm)).trans_lt ηN
  have ΩL : l=0 ∨ IsSuccLimit l := by
    obtain ⟨q,hq⟩ := omega0_dvd_limPart η
    rcases eq_zero_or_pos q with rfl|q0
    · exact .inl (hq.trans (mul_zero _))
    · have Q : l=ω*q := hq
      exact .inr (Q.symm ▸ isSuccLimit_mul_left isSuccLimit_omega0 q0)
  have hχ₁ : χ≤1 := chi_le_one l
  have gI : g<oneInf (baseΩ a) :=
    M.trans ((evalMuBounds (.inl rfl : IsE1 (1:O)) E (one_lt_of_eps E) I).2)
  have D : dualAt a g=1-chi (baseΩ a) η := by
    rw [dualAt,chiExt_of_ne gI.ne,chi_logend_below_next E I gC]
  have Q : queried a g=a*(l+((n-χ:ℕ):O)) := by
    rw [queried,rhoExt_of_ne gI.ne,rhoOp_eq (omega0_dvd_limPart η) F,baseΩ_zero]
  have qc : queried a g<c := by
    rw [Q]
    have P : l+((n-χ:ℕ):O) ≤ η := by
      rw [F]
      exact (add_le_add_iff_left _).2 (by exact_mod_cast Nat.sub_le n χ)
    exact eps_mul_lt ce ac (P.trans_lt ηC)
  have W := fixedOffset_sameGrid_relative E H M qc
  have base : powerCap R a l =
      if χ=1 then relativeWallIndex a (a*l) else relativeWallIndex a (a*l)+a := by
    rcases ΩL with z|lim
    · have c0 : chi (baseΩ a) 0=0 := chi_of_lt (by simpa only [baseΩ_zero] using (one_lt_of_eps E).pos)
      have Cz : χ=0 := by change chi (baseΩ a) l=0; rw [z,c0]
      rw [Cz,if_neg (by decide : ¬(0:ℕ)=1),z,mul_zero,
        relativeWall_lt_base E (one_lt_of_eps E).pos,zero_add]
      rw [z] at lN
      simpa using powerCap_below_base hR aA E (one_lt_of_eps E).pos lN
    · exact native_powerCap_at_limit_before_next hR aA E I lim lc lN
  have pow : powerCap R a η=powerCap R a l+a*(n:O) := by
    have P := width_power_add_nat hR aA E n (F ▸ ηN)
    exact F.symm ▸ P
  have Agrid (m : ℕ) (h : m≤n) :
      relativeWallIndex a (a*(l+(m:O)))=relativeWallIndex a (a*l)+a*(m:O) := by
    apply relativeWall_at_grid_nat E
    exact eps_mul_lt ce ac (((add_le_add_iff_left _).2 (by exact_mod_cast h : (m:O)≤n)).trans_lt
      (F ▸ ηC))
  change powerCap R a η=_
  rcases n with _|n
  · have J : η=l := by simpa only [Nat.cast_zero,add_zero] using F
    have Q0 : queried a g=a*l := by simpa only [Nat.zero_sub,Nat.cast_zero,add_zero] using Q
    rw [Q0] at W
    rw [J] at D ⊢
    rw [base,D]
    by_cases χ1 : χ=1
    · have al : SuccGrid a (relativeWallIndex a (a*l)) := by
        rcases ΩL with zero|lim
        · have no : chi (baseΩ a) l=0 :=
            chi_of_lt (by rw [zero,baseΩ_zero]; exact (one_lt_of_eps E).pos)
          exact ((by decide : (0:ℕ)≠1) (no.symm.trans χ1)).elim
        · apply (relativeWall_succGrid_iff_chi E I (eps_mul_lt ce ac lc)).2
          exact (chi_mul_at_limit_below_next E I lim lc).trans χ1
      rw [if_pos χ1]
      change relativeWallIndex a (a*l)=fixedOffset a g+((1-χ:ℕ):O)*a
      rw [χ1,Nat.sub_self,Nat.cast_zero,zero_mul,add_zero,grid_eq_on_succ E W al]
    · have χ0 : χ=0 := by omega
      rw [if_neg χ1]
      change relativeWallIndex a (a*l)+a=fixedOffset a g+((1-χ:ℕ):O)*a
      rw [χ0,Nat.sub_zero,Nat.cast_one,one_mul,grid_same_after_add_base E W]
  · have χη : chi (baseΩ a) η=0 := by
      rw [F,chi_add (baseLadder (.inr E)) _ (by simp)]
      exact chi_of_lt (by rw [baseΩ_zero]; exact (natCast_lt_omega0 _).trans_le (omega0_le_of_opow_self E))
    rw [D,χη,Nat.sub_zero,Nat.cast_one,one_mul,pow,base]
    by_cases bit : χ=1
    · rw [if_pos bit]
      have Q' : queried a g=a*(l+(n:O)) := by rw [Q,bit,Nat.succ_sub_one]
      rw [Q'] at W
      rw [grid_same_after_add_base E W,Agrid n (Nat.le_succ _),Nat.cast_succ,mul_add_one,add_assoc]
    · have zero : χ=0 := by omega
      rw [if_neg bit]
      have Q' : queried a g=a*(l+(n.succ:O)) := by rw [Q,zero,Nat.sub_zero]
      rw [Q'] at W
      rw [grid_same_after_add_base E W,Agrid n.succ le_rfl,add_assoc,add_assoc]
      congr 1
      change a+a*(n.succ:O)=a*(n.succ:O)+a
      calc
        _ = a*(1+(n.succ:O)) := by rw [mul_add,mul_one]
        _ = a*((n.succ:O)+1) := congrArg (a*·) (by exact_mod_cast Nat.add_comm 1 n.succ)
        _ = _ := mul_add_one _ _

#print axioms chi_logend_below_next
#print axioms fixedOffset_sameGrid_relative
#print axioms native_powerCap_matches_repaired_offset
end
end LogicUnity.CrossRepo.DotWilkenBridgeExactWidthBeforeNext
