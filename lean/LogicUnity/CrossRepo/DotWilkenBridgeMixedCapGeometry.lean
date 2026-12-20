import LogicUnity.CrossRepo.DotWilkenBridgeRankedCapRealize
import LogicUnity.CrossRepo.DotWilkenBridgeRankedCapRaw
import LogicUnity.CrossRepo.DotWilkenBridgeUniformRestartFan

namespace LogicUnity.CrossRepo.DotWilkenBridgeMixedCapGeometry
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
open DotWilkenBridgeRankedCapWidth
noncomputable section
set_option maxHeartbeats 2900000

def mixedIndex (a δ : O) : O := (ω:O)^cutExp a δ

theorem mixed_powerCap_exact {R : Rows} (hR : presents (·≤2) false R)
    {a : O} (AA : a<A) (E : IsEps a) :
    ∀ δ : O,ω≤δ → δ<a → mixedIndex a δ<muVal R a →
      powerCap R a (cutExp a δ)=cutGrid a δ+a := by
  intro δ
  induction δ using Ordinal.lt_wf.induction with
  | h δ IH =>
    intro W B Q
    rcases Ordinal.zero_or_succ_or_isSuccLimit δ with rfl|⟨t,rfl⟩|L
    · exact (not_le_of_gt omega0_pos W).elim
    · have T : ω≤t := le_of_not_gt fun L=>W.not_gt
        ((Order.succ_eq_add_one t).trans_lt (isSuccLimit_omega0.add_one_lt L))
      have U : t<a := (Order.lt_succ t).trans B
      have Z : mixedIndex a t<muVal R a :=
        ((isNormal_opow one_lt_omega0).strictMono
          ((lt_add_one (cutExp a t)).trans_eq (cutExp_succ a t).symm)).trans
          (by simpa only [mixedIndex,Order.succ_eq_add_one] using Q)
      have J := IH t (Order.lt_succ t) T U Z
      change (ω:O)^cutExp a (Order.succ t)<muVal R a at Q
      rw [Order.succ_eq_add_one,cutExp_succ] at Q
      rw [Order.succ_eq_add_one,cutGrid,cutExp_succ,powerCap_succ hR AA E Q,J,cutGrid,mul_add_one]
    · obtain ⟨β,BP,BA,BD,_,G,_⟩ := raw_cut_grid_of_limit E B L
      have NT : (ω:O)^cutExp a δ<muVal R a := Q
      have D := nonterminal_limit_cap_exact hR AA E (cutExp_limit a L) NT
      have No : ¬∃ j,relativeWallIndex a (cutGrid a δ)=a*(j+1) := by
        rw [G]
        rintro ⟨j,J⟩
        have Q : (cutGrid a δ+β)%a=0 := by rw [J,mul_mod]
        rw [cutGrid,mul_add_mod_self,Ordinal.mod_eq_of_lt BA] at Q
        exact BP.ne' Q
      have C := D.2 No
      change powerCap R a (cutExp a δ)=relativeWallIndex a (cutGrid a δ)+a at C
      rwa [G,add_assoc,(principal_of_eps E).add_eq_right BA] at C

theorem mixed_nonterminal_width {R : Rows} (hR : presents (·≤2) false R)
    {a δ : O} (AA : a<A) (E : IsEps a) (W : ω≤δ) (B : δ<a)
    (H : mixedIndex a δ<muVal R a) :
    nuWidth R a (mixedIndex a δ)=kappaVal R a*(cutExp a δ+1) := by
  have H' : (ω:O)^cutExp a δ<muVal R a := H
  have V := mixed_powerCap_exact hR AA E δ W B H
  rw [cutGrid,←mul_add_one] at V
  have K : powerWidthIdx R a (cutExp a δ)=cutExp a δ+1 :=
    mul_left_cancel₀ (one_lt_of_eps E).pos.ne' V
  change nuWidth R a ((ω:O)^cutExp a δ)=_
  rw [←powerWidthIdx_mul hR AA E H',K]

theorem mixed_terminal_cap_bound {R : Rows} (hR : presents (·≤2) false R)
    {a δ : O} (AA : a<A) (E : IsEps a) (W : ω≤δ) (B : δ<a)
    (H : muVal R a=mixedIndex a δ) :
    cutGrid a δ≤terminalCap R a (cutExp a δ) ∧
      terminalCap R a (cutExp a δ)<a*(cutExp a δ+1) := by
  rcases Ordinal.zero_or_succ_or_isSuccLimit δ with rfl|⟨t,rfl⟩|L
  · exact (not_le_of_gt omega0_pos W).elim
  · have T : ω≤t := le_of_not_gt fun L=>W.not_gt
      ((Order.succ_eq_add_one t).trans_lt (isSuccLimit_omega0.add_one_lt L))
    have LT : mixedIndex a t<muVal R a := by
      rw [H,mixedIndex,mixedIndex,Order.succ_eq_add_one,cutExp_succ]
      exact (isNormal_opow one_lt_omega0).strictMono (lt_add_one _)
    have Prior := mixed_powerCap_exact hR AA E t T ((Order.lt_succ t).trans B) LT
    have J : (ω:O)^(cutExp a t+1)=muVal R a := by rw [H,mixedIndex,Order.succ_eq_add_one,cutExp_succ]
    obtain ⟨r,R,V⟩ := terminal_succ_cap hR AA E J
    rw [Order.succ_eq_add_one,cutGrid,cutExp_succ,V,Prior,cutGrid,mul_add_one a (cutExp a t)]
    exact ⟨le_self_add,(by rw [mul_add_one a (cutExp a t+1),mul_add_one a (cutExp a t)]; exact (add_lt_add_iff_left _).2 R)⟩
  · obtain ⟨β,BP,BA,BD,_,G,_⟩ := raw_cut_grid_of_limit E B L
    obtain ⟨w,W,Low,U⟩ := terminal_limit_root_wall hR AA E (cutExp_limit a L) H.symm
    change w=relativeWallIndex a (cutGrid a δ) at W
    rw [W,G] at Low U
    rw [add_assoc,(principal_of_eps E).add_eq_right BA] at U
    exact ⟨le_self_add.trans Low,U.trans_eq (mul_add_one _ _).symm⟩
theorem grid_coefficient_bounds_for_small_mixed_mu {R : Rows} (hR : presents (·≤2) false R)
    {a Δ p ξ j : O} (AA : a < A) (E : IsEps a) (HP : ω ≤ Δ) (HB : Δ < a)
    (Cut : phaseIndex a 0 ≤ muVal R a) (Small : muVal R a < mixedIndex a Δ)
    (Q : ξ ≤ muVal R a) (B : p∈blockJBar R a ξ)
    (Grid : p=nuVal R a ξ+kappaVal R a*j) :
    j < cutExp a Δ := by
  obtain ⟨a1,ai⟩ := admissible_epsilon E
  let v := nuVal R a ξ
  let k := kappaVal R a
  let cap := cutExp a Δ
  have kp := (DotAnswerCoreWall.native_kappa_gt_one hR AA E).pos
  let lim := cutExp a ω
  have Lam : IsSuccLimit lim := cutExp_limit a isSuccLimit_omega0
  have LC : lim ≤ cap := (add_le_add_iff_left _).2 HP
  have Delta : Δ<a := HB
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
        exact (mul_one k).symm.trans_lt ((isNormal_mul_right kp).strictMono (O1.trans_le LC))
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
          have W : ζ<lim := Z.trans (lt_add_of_pos_right _ omega0_pos)
          exact (Lam.add_one_lt W).trans_le LC
        · obtain ⟨r,RR⟩ := exists_add_of_le Z
          have RA : r<a := ((add_lt_add_iff_left _).1 (RR.symm.trans_lt ζB)).trans Delta
          have H : mixedIndex a r<muVal R a := by
            change (ω:O)^cutExp a r<muVal R a
            simpa only [cutExp,←RR] using N
          rcases lt_or_ge r ω with R0|R0
          · have T := transfinite_tail_powerCap_bound hR AA E r RA H
            have C : powerWidthIdx R a ζ≤ζ+2 := by
              have T' : a*powerWidthIdx R a ζ≤a*(ζ+2) := by
                change powerCap R a ζ≤a*(ζ+2)
                simpa only [cutExp,←RR] using T
              exact (mul_le_mul_iff_right₀ a1.pos).1 T'
            have ZL : ζ<lim := RR.trans_lt ((add_lt_add_iff_left _).2 R0)
            exact C.trans_lt (by
              rw [←one_add_one_eq_two,←add_assoc]
              exact (Lam.add_one_lt (Lam.add_one_lt ZL)).trans_le LC)
          · have H := mixed_powerCap_exact hR AA E r R0 RA H
            have J : powerWidthIdx R a ζ=ζ+1 := by
              have J : a*powerWidthIdx R a ζ=a*(ζ+1) := by
                change powerCap R a ζ=a*(ζ+1)
                simpa only [cutGrid,cutExp,←RR,mul_add_one] using H
              exact mul_left_cancel₀ a1.pos.ne' J
            rw [J]
            exact (add_one_le_of_lt ζU).trans_lt U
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
    have EQ : muVal R a=mixedIndex a r := HU.trans (congrArg ((ω:O)^·) RR)
    have V : liftChart R a v (a*j)=p := by
      rw [←add_zero (a*j),lift_mul_add a1.pos,kappaVal_zero hR,add_zero,Grid]
    have Wall := ((mem_compI_iff_exists_blockJBar hR a1 AA ai).2 ⟨ξ,Q,B⟩).2
    have L := (chart_adjunction hR AA E (nuVal_mem_nuSet hR a1 AA ai Q).1.2).1 (V.trans_le Wall)
    have T : a*j ≤ terminalCap R a (cutExp a r) := by
      change a*j≤lowerChart R a (nuVal R a (mixedIndex a r)) (lhVal a)
      rw [←EQ,←I]
      
      exact L
    have rC : cutExp a r<cap := RR.symm.trans_lt U
    rcases lt_or_ge r ω with R0|R0
    · have W : cutExp a r<lim := (add_lt_add_iff_left _).2 R0
      have Y : cutExp a r+3<lim := by
        have A := Lam.add_one_lt (Lam.add_one_lt (Lam.add_one_lt W))
        rwa [add_assoc (cutExp a r+1),one_add_one_eq_two,
          add_assoc,show (1:O)+2=3 by norm_num] at A
      exact (mul_lt_mul_iff_right₀ a1.pos).1 (T.trans_lt
        ((tail_terminal_cap_bound hR AA E RB EQ).trans
          ((isNormal_mul_right a1.pos).strictMono (Y.trans_le LC))))
    · exact (mul_lt_mul_iff_right₀ a1.pos).1 (T.trans_lt
        ((mixed_terminal_cap_bound hR AA E R0 RB EQ).2.trans_le
          (mul_le_mul_right (add_one_le_of_lt rC) a)))

#print axioms mixed_powerCap_exact
#print axioms mixed_nonterminal_width
#print axioms mixed_terminal_cap_bound
#print axioms grid_coefficient_bounds_for_small_mixed_mu
end
end LogicUnity.CrossRepo.DotWilkenBridgeMixedCapGeometry
