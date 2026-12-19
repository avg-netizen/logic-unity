import LogicUnity.CrossRepo.DotWilkenBridgeNativeRelativeChi
import LogicUnity.CrossRepo.DotWilkenBridgeRelativeGridAgreement
import LogicUnity.CrossRepo.DotWilkenBridgeRepairedFirstCycles

namespace LogicUnity.CrossRepo.DotWilkenBridgeWidthBeforeNextEps
open Ordinal Order OriginalProblems.Patterns Wilken2021
open scoped Classical Ordinal
open DotAnswerCoreWall (O A admissible_epsilon rel1 rel1_le)
open RnKappaRecursion RnCarlsonRecurrence RnCarlsonRow2Recurrence
open RnKappaIndex (IsLh)
open DotWilkenHeight RelativeBelowEpsilon RelativeBelowEpsilonCaps NativeMuFirstLevel RelativeKappaWallRecurrence
open DotWilkenBridgeRelativeWallAdd DotWilkenBridgeGridCoordinates
open DotWilkenBridgeNativeRelativeChi DotWilkenBridgeRelativeGridAgreement
open DotWilkenBridgeArithmetic DotWilkenBridgeEpsilonGridIdentity DotWilkenBridgeLowKappaLinear
open HeightStopsTerminalCaps (nextEps nextEps_isEps lt_nextEps)
open Wilken2021W82CountableBlockKappaDepth
open Wilken2021W98RecursiveEmptyScopeKappa
open Wilken2021W177CriticalKappaEvaluation (tracking_pair_from_state)
open Wilken2021W85ReferenceStackRealization (nu_query_scope)
open Wilken2021W37FullLocalNu (queried depthOffset dualAt)
open DotWilkenBridgeNuRayReduction (fixedOffset)
noncomputable section
set_option maxHeartbeats 1200000

theorem nextEps_inside_relative_ladder {a : O} (E : IsEps a) (I : a < infOp 1) :
    nextEps a < (baseΩ a) 1 := by
  have F := successorEps_band_arg (by simpa [infOp_one] using I)
  obtain ⟨_,_,_,_,H⟩ := F
  have P : nextEps a < infOp 1 := by simpa [infOp_one] using H
  have G := infOp_eq_of_mem_Ico (.inl rfl) (.inr E) (one_lt_of_eps E).le I
  exact (G ▸ P : nextEps a < infOp a).trans (oneInf_lt (baseLadder (.inr E)))

theorem chi_mul_at_limit_below_next {a l : O} (E : IsEps a) (I : a < infOp 1)
    (L : IsSuccLimit l) (B : l<nextEps a) :
    chi (baseΩ a) (a*l)=chi (baseΩ a) l := by
  let M := baseLadder (.inr E)
  have CE := nextEps_isEps a
  have ac := lt_nextEps a
  have BI := nextEps_inside_relative_ladder E I
  have EA : (ω:O)^a=a := E
  have E0 : (ω:O)^(baseΩ a 0)=baseΩ a 0 := by simpa only [baseΩ_zero] using EA
  obtain ⟨q,b,F,lb⟩ := RnCarlsonRecurrence.exists_add_opow_last l L.bot_lt
  have b0 : 0<b := by
    by_contra! zero
    have z : b=0 := le_antisymm zero zero_le
    rw [z,opow_zero] at F
    exact ((L.add_one_lt (F.symm ▸ lt_add_one q)).ne F.symm).elim
  have bC := ((right_le_opow _ one_lt_omega0).trans lb).trans_lt B
  have abI : a+b < (baseΩ a) 1 := (eps_add_lt CE ac bC).trans BI
  have T : a*(ω:O)^b=(ω:O)^(a+b) := by rw [opow_add,EA]
  have M' : a*(ω:O)^b≠0 := (mul_pos (one_lt_of_eps E).pos (opow_pos _ omega0_pos)).ne'
  rw [F,mul_add,chi_add M _ M',chi_add M _ (opow_pos b omega0_pos).ne',
    T,chi_opow M E0 abI,chi_add M _ b0.ne',chi_opow M E0 (bC.trans BI)]

theorem native_powerCap_at_limit_before_next {R : Rows} (hR : presents (·≤2) false R)
    {a l : O} (aA : a<A) (E : IsEps a) (I : a < infOp 1)
    (L : IsSuccLimit l) (B : l<nextEps a) (U : (ω:O)^l<muVal R a) :
    powerCap R a l =
      if chi (baseΩ a) l=1 then relativeWallIndex a (a*l) else relativeWallIndex a (a*l)+a := by
  let c := limitPowerCut R a l
  have C : a*l<nextEps a := eps_mul_lt (nextEps_isEps a) (lt_nextEps a) B
  have Q := limitPowerCut_index hR aA E L U.le (fun g gl =>
    native_power_root_sandwich hR aA E (((opow_lt_opow_iff_right one_lt_omega0).2 gl).trans U))
  obtain ⟨_,_,K⟩ := limitPowerCut_roots_cofinal hR aA E L U.le
  have I' : relKappa a (a*l)=c :=
    relKappa_eq_of_isKappaIndex ((isKappaIndex_iff_relativeIndex).2 ⟨K,Q⟩)
  have root : relRoot a c=c := by
    refine le_antisymm (rel1_le (relRoot_reaches _ _)) (not_lt.1 ?_)
    exact fun lt => K _ lt (relRoot_reaches _ _)
  obtain ⟨z,_,W,_,G,N⟩ := native_power_limit_cap hR aA E L U
  change IsLh (rel1 a) (relRoot a c) z at W
  rw [root,←I'] at W
  have F : z=relativeWallIndex a (a*l) := (relLh_eq_of_isLh W).symm
  have χ := (relativeWall_succGrid_iff_chi E I C).trans
    (by rw [chi_mul_at_limit_below_next E I L B])
  by_cases bit : chi (baseΩ a) l=1
  · rw [if_pos bit,←F]
    exact G (F.symm ▸ χ.2 bit)
  · rw [if_neg bit,←F]
    exact N (fun P => bit (χ.1 (F ▸ P)))

theorem width_power_add_nat {R : Rows} (hR : presents (·≤2) false R)
    {a l : O} (aA : a<A) (E : IsEps a) (n : ℕ) (U : (ω:O)^(l+n)<muVal R a) :
    powerCap R a (l+n)=powerCap R a l+a*n := by
  induction n with
  | zero => simp
  | succ n ih =>
    simp only [Nat.cast_succ,←add_assoc] at U ⊢
    rw [powerCap_succ hR aA E U,
      ih (((opow_lt_opow_iff_right one_lt_omega0).2 (lt_add_one _)).trans U),mul_add_one,add_assoc]

theorem relativeWall_at_grid_nat {a l : O} (E : IsEps a) (n : ℕ)
    (U : a*(l+n)<nextEps a) :
    relativeWallIndex a (a*(l+n))=relativeWallIndex a (a*l)+a*n := by
  induction n with
  | zero => simp
  | succ n ih =>
    simp only [Nat.cast_succ,←add_assoc] at U ⊢
    rw [mul_add_one,relativeWall_add_base E
      ((lt_add_of_pos_right _ (one_lt_of_eps E).pos).trans
        ((mul_add_one a (l+n)) ▸ U)),ih
      ((lt_add_of_pos_right _ (one_lt_of_eps E).pos).trans
        ((mul_add_one a (l+n)) ▸ U)),mul_add_one,add_assoc]

#print axioms chi_mul_at_limit_below_next
#print axioms native_powerCap_at_limit_before_next
#print axioms width_power_add_nat
#print axioms relativeWall_at_grid_nat
end
end LogicUnity.CrossRepo.DotWilkenBridgeWidthBeforeNextEps
