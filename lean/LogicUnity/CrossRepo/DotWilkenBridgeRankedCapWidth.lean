import LogicUnity.CrossRepo.DotWilkenBridgeRankedCapRaw
import LogicUnity.CrossRepo.DotWilkenBridgeUniformRestartFan

namespace LogicUnity.CrossRepo.DotWilkenBridgeRankedCapWidth
open Ordinal Order OriginalProblems.Patterns Wilken2021
open scoped Ordinal Classical
open DotAnswerCoreWall (O A admissible_epsilon)
open DotWilkenHeight RnKappaRecursion RnCarlsonRecurrence RnCarlsonRow2Recurrence
open RelativeBelowEpsilon RelativeBelowEpsilonCaps RelativeKappaWallRecurrence NativeMuFirstLevel
open HeightStopsTerminalCaps (nextEps nextEps_isEps lt_nextEps)
open DotWilkenBridgeRelativeWallAdd DotWilkenBridgePowerCapBaseChange
open DotWilkenBridgeUniformRestartCore DotWilkenBridgeLimitCapRelative
open DotWilkenBridgeRankedCapRaw DotWilkenBridgeGridCoordinates
open AnswerCoreFirstChainThreshold
noncomputable section
set_option maxHeartbeats 2900000

def rankedIndex (a η : O) : O := (ω:O)^cutExp a ((ω:O)^η)

def rankedCrest (R : Rows) (a η : O) : O :=
  nuVal R a (rankedIndex a η)+cutGrid a ((ω:O)^η)+lhVal η

theorem cutExp_succ (a δ : O) : cutExp a (δ+1)=cutExp a δ+1 := by
  rw [cutExp,cutExp,add_assoc]

theorem cutExp_limit (a : O) {δ : O} (L : IsSuccLimit δ) : IsSuccLimit (cutExp a δ) :=
  isSuccLimit_add _ L

theorem transfinite_tail_powerCap_bound {R : Rows} (hR : presents (·≤2) false R)
    {a : O} (AA : a < A) (E : IsEps a) :
    ∀ δ < a,(ω:O)^cutExp a δ < muVal R a →
      powerCap R a (cutExp a δ) ≤ a*(cutExp a δ+2) := by
  intro δ
  induction δ using Ordinal.lt_wf.induction with
  | h δ IH =>
    intro B Q
    rcases Ordinal.zero_or_succ_or_isSuccLimit δ with rfl|⟨t,rfl⟩|L
    · rw [cutExp,add_zero] at Q ⊢
      exact (powerCap_cycle_limit_exact hR AA E Q).le
    · have H : (ω:O)^cutExp a t < muVal R a :=
        ((isNormal_opow one_lt_omega0).strictMono
          ((lt_add_one (cutExp a t)).trans_eq (cutExp_succ a t).symm)).trans (by
            simpa only [Order.succ_eq_add_one] using Q)
      have J := IH t (Order.lt_succ t) ((Order.lt_succ t).trans B) H
      rw [Order.succ_eq_add_one,cutExp_succ] at Q ⊢
      rw [powerCap_succ hR AA E Q]
      have W : a*(cutExp a t+2)+a=a*(cutExp a t+1+2) := by
        rw [←mul_add_one,add_assoc (cutExp a t),add_assoc (cutExp a t)]
        norm_num
      exact (add_le_add_left J _).trans_eq W
    · obtain ⟨β,BP,BA,BD,K,W,_⟩ := raw_cut_grid_of_limit E B L
      have D := nonterminal_limit_cap_exact hR AA E (cutExp_limit a L) Q
      have No : ¬∃ j,relativeWallIndex a (cutGrid a δ)=a*(j+1) := by
        rw [W]
        rintro ⟨j,J⟩
        have Q : (cutGrid a δ+β)%a=0 := by rw [J,mul_mod]
        rw [cutGrid,mul_add_mod_self,Ordinal.mod_eq_of_lt BA] at Q
        exact BP.ne' Q
      have G := D.2 No
      change powerCap R a (cutExp a δ)=relativeWallIndex a (cutGrid a δ)+a at G
      rw [G,W,add_assoc,(principal_of_eps E).add_eq_right BA,cutGrid,←mul_add_one]
      exact mul_le_mul_right (add_le_add_iff_left _ |>.2 one_lt_two.le) a

theorem ranked_nonterminal_width_exact {R : Rows} (hR : presents (·≤2) false R)
    {a η : O} (AA : a < A) (E : IsEps a) (P : 0 < η) (B : η < a)
    (H : rankedIndex a η < muVal R a) :
    nuWidth R a (rankedIndex a η)=kappaVal R a*(cutExp a ((ω:O)^η)+1) := by
  let δ := (ω:O)^η
  have V := (raw_grid_wall_at_principal_limit E P B).2.1
  have No : ¬∃ j,relativeWallIndex a (cutGrid a δ)=a*(j+1) := by
    rw [V]
    rintro ⟨j,J⟩
    have T : (cutGrid a δ+η)%a=0 := by rw [J,mul_mod]
    rw [cutGrid,mul_add_mod_self,Ordinal.mod_eq_of_lt B] at T
    exact P.ne' T
  have L := cutExp_limit a (RnCarlsonRecurrence.isSuccLimit_omega0_opow P)
  have C := (nonterminal_limit_cap_exact hR AA E L H).2 No
  change powerCap R a (cutExp a δ)=relativeWallIndex a (cutGrid a δ)+a at C
  rw [V,add_assoc,(principal_of_eps E).add_eq_right B,cutGrid,←mul_add_one] at C
  have K : powerWidthIdx R a (cutExp a δ)=cutExp a δ+1 := mul_left_cancel₀ (one_lt_of_eps E).pos.ne' C
  have H' : (ω:O)^cutExp a δ < muVal R a := H
  change nuWidth R a ((ω:O)^cutExp a δ)=_
  rw [←powerWidthIdx_mul hR AA E H',K]

theorem ranked_terminal_relative_lower {R : Rows} (hR : presents (·≤2) false R)
    {a η : O} (AA : a < A) (E : IsEps a) (P : 0 < η) (B : η < a)
    (H : muVal R a=rankedIndex a η) :
    cutGrid a ((ω:O)^η)+η ≤ terminalCap R a (cutExp a ((ω:O)^η)) := by
  obtain ⟨w,W,Low,_⟩ := terminal_limit_root_wall hR AA E
    (cutExp_limit a (RnCarlsonRecurrence.isSuccLimit_omega0_opow P)) H.symm
  change w=relativeWallIndex a (cutGrid a ((ω:O)^η)) at W
  rwa [W,(raw_grid_wall_at_principal_limit E P B).2.1] at Low

theorem tail_terminal_cap_bound {R : Rows} (hR : presents (·≤2) false R)
    {a δ : O} (AA : a < A) (E : IsEps a) (B : δ < a)
    (H : muVal R a=(ω:O)^cutExp a δ) :
    terminalCap R a (cutExp a δ) < a*(cutExp a δ+3) := by
  rcases Ordinal.zero_or_succ_or_isSuccLimit δ with rfl|⟨t,rfl⟩|L
  · have L : IsSuccLimit (cutExp a 0) := by
      simpa only [cutExp,add_zero] using isSuccLimit_mul_right (one_lt_of_eps E).pos isSuccLimit_omega0
    obtain ⟨w,W,_,U⟩ := terminal_limit_root_wall hR AA E L H.symm
    change w=relativeWallIndex a (cutGrid a 0) at W
    have Abs : a+1+a=a+a := by
      rw [add_assoc,(principal_of_eps E).add_eq_right (one_lt_of_eps E)]
    rw [W,zero_cut_wall E,add_assoc (cutGrid a 0) a 1,add_assoc (cutGrid a 0),Abs] at U
    have Eq : cutGrid a 0+(a+a)=a*(cutExp a 0+2) := by
      rw [cutGrid,←Ordinal.mul_two,←mul_add]
    exact (U.trans_eq Eq).trans ((isNormal_mul_right (one_lt_of_eps E).pos).strictMono
      ((add_lt_add_iff_left _).2 (by norm_num)))
  · have LT : (ω:O)^cutExp a t < muVal R a := by
      rw [H,Order.succ_eq_add_one,cutExp_succ]
      exact (isNormal_opow one_lt_omega0).strictMono (lt_add_one _)
    rw [Order.succ_eq_add_one,cutExp_succ] at H ⊢
    obtain ⟨r,RR,V⟩ := terminal_succ_cap hR AA E H.symm
    have T := transfinite_tail_powerCap_bound hR AA E t ((Order.lt_succ t).trans B) LT
    rw [V]
    have U : powerCap R a (cutExp a t)+r < a*(cutExp a t+2)+a :=
      (add_lt_add_iff_left _).2 RR |>.trans_le (add_le_add_left T _)
    have Eq : a*(cutExp a t+2)+a=a*(cutExp a t+3) := by
      rw [←mul_add_one,add_assoc]
      norm_num
    exact (U.trans_eq Eq).trans ((isNormal_mul_right (one_lt_of_eps E).pos).strictMono
      (by rw [add_assoc]; exact (add_lt_add_iff_left _).2 (by norm_num)))
  · obtain ⟨w,W,_,U⟩ := terminal_limit_root_wall hR AA E (cutExp_limit a L) H.symm
    obtain ⟨β,P,BA,BD,K,WL,_⟩ := raw_cut_grid_of_limit E B L
    change w=relativeWallIndex a (cutGrid a δ) at W
    rw [W,WL,add_assoc,(principal_of_eps E).add_eq_right BA,cutGrid,←mul_add_one] at U
    exact U.trans ((isNormal_mul_right (one_lt_of_eps E).pos).strictMono
      ((add_lt_add_iff_left _).2 (by norm_num)))

theorem grid_coefficient_bounds_for_small_ranked_mu {R : Rows} (hR : presents (·≤2) false R)
    {a η p ξ j : O} (AA : a < A) (E : IsEps a) (HP : 0 < η) (HB : η < a)
    (Cut : phaseIndex a 0 ≤ muVal R a) (Small : muVal R a < rankedIndex a η)
    (Q : ξ ≤ muVal R a) (B : p∈blockJBar R a ξ)
    (Grid : p=nuVal R a ξ+kappaVal R a*j) :
    j < cutExp a ((ω:O)^η) := by
  obtain ⟨a1,ai⟩ := admissible_epsilon E
  let v := nuVal R a ξ
  let k := kappaVal R a
  let cap := cutExp a ((ω:O)^η)
  have kp := (DotAnswerCoreWall.native_kappa_gt_one hR AA E).pos
  have Lam : IsSuccLimit cap := cutExp_limit a (RnCarlsonRecurrence.isSuccLimit_omega0_opow HP)
  have Delta : (ω:O)^η < a := ((isNormal_opow one_lt_omega0).strictMono HB).trans_eq E
  obtain ⟨u,_,HU⟩ := muVal_exists_opow hR AA E
  have U : u < cap := (isNormal_opow one_lt_omega0).strictMono.lt_iff_lt.1 (HU.symm.trans_lt Small)
  rcases Q.lt_or_eq with I|I
  · have W : nuWidth R a ξ < k*cap := by
      rcases eq_zero_or_pos ξ with rfl|P
      · have V := nuVal_succ_eq_lh2_add_kappa hR a1 AA ai I
        have E0 := nuWidth_endpoint hR AA E I
        rw [lh2_nuVal_zero hR a1 AA ai] at V
        rw [nuVal_zero hR a1 AA ai] at E0
        have EQ := add_left_cancel (E0.trans V)
        rw [EQ]
        have O1 := Lam.add_one_lt Lam.pos
        rw [zero_add] at O1
        exact (mul_one k).symm.trans_lt ((isNormal_mul_right kp).strictMono O1)
      · obtain ⟨ζ,f,F⟩ := exact_last_power P
        have D : (ω:O)^ζ ≤ ξ := by
          rw [F]
          conv_lhs => rw [←mul_one ((ω:O)^ζ)]
          exact mul_le_mul_right (one_le_iff_pos.2 (lt_add_one f).bot_lt) _
        have N := D.trans_lt I
        have ζU := (isNormal_opow one_lt_omega0).strictMono.lt_iff_lt.1 (N.trans_eq HU)
        have ζB := ζU.trans U
        have W : nuWidth R a ξ=k*powerWidthIdx R a ζ := by
          have H : ξ=(ω:O)^ζ*f+(ω:O)^ζ := F.trans (mul_add_one _ _)
          rw [H,nuWidth_shift hR AA E (opow_pos _ omega0_pos) (H ▸ I),
            ←powerWidthIdx_mul hR AA E N]
        rw [W]
        apply (isNormal_mul_right kp).strictMono
        rcases lt_or_ge ζ (a*ω) with Z|Z
        · have C := powerCap_first_cycles hR AA E Z N
          have J : powerWidthIdx R a ζ=ζ+1 := mul_left_cancel₀ a1.pos.ne' C
          rw [J]
          exact Lam.add_one_lt ζB
        · obtain ⟨r,RR⟩ := exists_add_of_le Z
          have RA : r < a := ((add_lt_add_iff_left _).1 (RR.symm.trans_lt ζB)).trans Delta
          have T := transfinite_tail_powerCap_bound hR AA E r RA (by simpa only [cutExp,←RR] using N)
          have C : powerWidthIdx R a ζ ≤ ζ+2 := by
            have T' : a*powerWidthIdx R a ζ ≤ a*(ζ+2) := by
              change powerCap R a ζ≤a*(ζ+2)
              simpa only [cutExp,←RR] using T
            exact (mul_le_mul_iff_right₀ a1.pos).1 T'
          exact C.trans_lt (by
            rw [←one_add_one_eq_two,←add_assoc]
            exact Lam.add_one_lt (Lam.add_one_lt ζB))
    have PP : p< v+nuWidth R a ξ := by
      unfold blockJBar at B
      rw [if_pos I,←nuWidth_endpoint hR AA E I] at B
      exact B.2
    rw [Grid] at PP
    exact (mul_lt_mul_iff_right₀ kp).1 ((add_lt_add_iff_left v).1
      (PP.trans ((add_lt_add_iff_left v).2 W)))
  · have AP : (a*ω) < u := by
      have C : a*ω < phaseExp a 0 := by
        simpa only [phaseExp,Nat.cast_zero,add_zero] using lt_add_one (a*ω)
      exact (isNormal_opow one_lt_omega0).strictMono.lt_iff_lt.1
        (((isNormal_opow one_lt_omega0).strictMono C).trans_le (Cut.trans_eq HU))
    obtain ⟨r,RR⟩ := exists_add_of_le AP.le
    have RB : r < a := ((add_lt_add_iff_left _).1 (RR.symm.trans_lt U)).trans Delta
    have EQ : muVal R a=(ω:O)^cutExp a r := HU.trans (congrArg ((ω:O)^·) RR)
    have V : liftChart R a v (a*j)=p := by
      rw [←add_zero (a*j),lift_mul_add a1.pos,kappaVal_zero hR,add_zero,Grid]
    have Wall := ((mem_compI_iff_exists_blockJBar hR a1 AA ai).2 ⟨ξ,Q,B⟩).2
    have L := (chart_adjunction hR AA E (nuVal_mem_nuSet hR a1 AA ai Q).1.2).1 (V.trans_le Wall)
    have T : a*j ≤ terminalCap R a (cutExp a r) := by
      rw [terminalCap,←EQ,←I]
      exact L
    have rC : cutExp a r < cap := RR.symm.trans_lt U
    have Y : cutExp a r+3 < cap := by
      have A := Lam.add_one_lt (Lam.add_one_lt (Lam.add_one_lt rC))
      rwa [add_assoc (cutExp a r+1),one_add_one_eq_two,
        add_assoc,show (1:O)+2=3 by norm_num] at A
    exact (mul_lt_mul_iff_right₀ a1.pos).1 (T.trans_lt
      ((tail_terminal_cap_bound hR AA E RB EQ).trans ((isNormal_mul_right a1.pos).strictMono Y)))

#print axioms grid_coefficient_bounds_for_small_ranked_mu
#print axioms transfinite_tail_powerCap_bound
#print axioms ranked_nonterminal_width_exact
#print axioms ranked_terminal_relative_lower
#print axioms tail_terminal_cap_bound
end
end LogicUnity.CrossRepo.DotWilkenBridgeRankedCapWidth
