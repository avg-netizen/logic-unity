import LogicUnity.CrossRepo.DotWilkenBridgeMixedCapNormalize
import LogicUnity.CrossRepo.DotWilkenBridgeRankedCapRealize

namespace LogicUnity.CrossRepo.DotWilkenBridgeMixedCapRealize
open Ordinal Order OriginalProblems.Patterns Wilken2021 Proofs.N27 Proofs.N61
open scoped Ordinal Classical
open DotAnswerCoreWall (O A admissible_epsilon native_kappa_gt_one)
open DotWilkenHeight RnKappaRecursion RnCarlsonRecurrence RnCarlsonRow2Recurrence RnCarlsonIncompressible
open RnKappaIndex (laws)
open RelativeKappaWallRecurrence RnCarlson2016Part1Sec2 DotWilkenBridgeLimitCapRelative DotWilkenBridgePowerCapBaseChange RelativeBelowEpsilonCaps DotWilkenBridgeRelativeWallAdd
open DotWilkenBridgeRankedCapRaw DotWilkenBridgeRankedCapWidth DotWilkenBridgeRankedCapPressure
open DotWilkenBridgeMixedCapGeometry DotWilkenBridgeMixedCapWord DotWilkenBridgeMixedCapNormalize
open DotWilkenBridgeNativeCellFold (bar_bounds in_bar_lower)
open DotWilkenBridgeNativeCycleLimitRoom DotWilkenBridgeSecondStrictNativeWall
open DotWilkenBridgeSeededTailNormalize (SeedMap)
open DotWilkenBridgeStrictRoomDemands (shift_positive_seed_at_grid)
open DotWilkenBridgeUniformRestartCore
open AnswerCoreFirstChainThreshold
open private canonical_positive_seed_rank from LogicUnity.CrossRepo.DotWilkenBridgeRestartResidualSeed
noncomputable section
set_option maxHeartbeats 4400000

def mixedPoint (R : Rows) (a ξ c β : O) : O :=
  nuVal R a ξ+cutGrid a c+lhVal β

theorem mixed_point_bar_and_reach {R : Rows} (hR : presents (·≤2) false R)
    {a Δ c β : O} (AH : a≤nativeChainIndex 1) (E : IsEps a) (W : ω≤Δ) (B : Δ<a)
    (C : c+(ω:O)^β≤Δ) (Q : mixedIndex a Δ≤muVal R a) :
    let q := mixedIndex a Δ
    let p := nuVal R a q+cutGrid a (c+(ω:O)^β)
    let e := mixedPoint R a q (c+(ω:O)^β) β
    e∈blockJBar R a q ∧ R 1 p e ∧ (q<muVal R a → e<lhVal a) := by
  have AA := AH.trans_lt (nativeChainIndex_lt_A 1)
  have K := HeightStopsTernaryVeblen.kappa_fixed_of_eps_le_nativeChainIndex_one hR AH E
  obtain ⟨a1,ai⟩ := admissible_epsilon E
  have ap := a1.pos
  let δ := c+(ω:O)^β
  let q := mixedIndex a Δ
  let v := nuVal R a q
  let p := v+cutGrid a δ
  let g := p+kappaVal R β
  let e := mixedPoint R a q δ β
  change e∈blockJBar R a q ∧ R 1 p e ∧ (q<muVal R a → e<lhVal a)
  have DA : δ<a := C.trans_lt B
  have EA : β<a := ((Ordinal.right_le_opow β one_lt_omega0).trans le_add_self).trans_lt DA
  have VX := nuVal_mem_nuSet hR a1 AA ai Q
  have va : a≤v := K.symm.trans_le VX.1.1
  have Rr := (lhVal_lt_kappaVal_of_lt hR EA AA).trans_eq K
  have pa : a∣p := dvd_add (K ▸ VX.2.1) (dvd_mul_right a (cutExp a δ))
  have GE : g≤e := (add_le_add_iff_left _).2 (kappaVal_le_lhVal hR (EA.trans AA))
  have PE : p≤e := le_self_add
  have RK : kappaVal R β < kappaVal R a := kappaVal_strictMono hR EA AA
  have scale : cutGrid a δ≤cutGrid a Δ := mul_le_mul_right ((add_le_add_iff_left _).2 C) a
  have Next : e<v+a*(cutExp a Δ+1) := by
    have S : e<p+a := (add_lt_add_iff_left _).2 Rr
    have T : p+a=v+a*(cutExp a δ+1) := by rw [show p=v+a*cutExp a δ from rfl,add_assoc,←mul_add_one]
    exact (S.trans_eq T).trans_le ((add_le_add_iff_left _).2 (mul_le_mul_right
      (add_le_add_left ((add_le_add_iff_left _).2 C) 1) a))
  have Nonterm (I : q<muVal R a) : e<nuVal R a (q+1) := by
    have U := nuWidth_endpoint hR AA E I
    rw [mixed_nonterminal_width hR AA E W B I,K] at U
    exact Next.trans_eq U
  have Low : v≤e := le_self_add.trans PE
  have Tail (P : 0<β) := principal_tail_after_cut_grid E P DA (all_cut_grid_wall_bound E c
    ((lt_add_of_pos_right c (opow_pos β omega0_pos)).trans DA))
  have TerminalRel (I : q=muVal R a) : cutGrid a δ+β ≤ lowerChart R a v (lhVal a) := by
    have L := (mixed_terminal_cap_bound hR AA E W B I.symm).1
    change cutGrid a Δ≤lowerChart R a v (lhVal a) at L
    rcases eq_zero_or_pos β with Z|P
    · simpa only [Z,add_zero] using scale.trans L
    rcases C.lt_or_eq with U|U
    · have V : cutGrid a δ+β<cutGrid a (δ+1) := by
        rw [cutGrid,cutGrid,(cutExp_succ a δ),mul_add_one]
        exact (add_lt_add_iff_left _).2 EA
      exact V.le.trans ((mul_le_mul_right ((add_le_add_iff_left _).2 (add_one_le_of_lt U)) a).trans L)
    · have DLim : IsSuccLimit Δ := by
        rw [←U]
        exact Ordinal.isSuccLimit_add _ (RnCarlsonRecurrence.isSuccLimit_omega0_opow P)
      obtain ⟨wall,w,LB,_⟩ := terminal_limit_root_wall hR AA E (cutExp_limit a DLim) I
      change wall=relativeWallIndex a (cutGrid a Δ) at w
      change wall≤lowerChart R a v (lhVal a) at LB
      rw [←U,(Tail P).2.1] at w
      exact w.symm.trans_le LB
  have Terminal_g (I : q=muVal R a) : g≤lhVal a := by
    have LL := (chart_adjunction hR AA E VX.1.2).2 (TerminalRel I)
    rw [cutGrid,lift_mul_add EA,K] at LL
    exact LL
  have Ag : g∈blockJBar R a q := by
    unfold blockJBar
    rcases Q.lt_or_eq with I|I
    · rw [if_pos I]
      exact ⟨le_self_add.trans le_self_add,GE.trans_lt (Nonterm I)⟩
    · rw [if_neg I.not_lt]
      exact ⟨le_self_add.trans le_self_add,Terminal_g I⟩
  have Gr : R 1 g e := by
    rcases eq_zero_or_pos β with Z|HP
    · have Gh : g=p := by simp [g,Z,kappaVal_zero hR]
      have Eh : e=p := by simp [e,mixedPoint,Z,lhVal_zero,p,v]
      rw [Gh,Eh]
      exact (laws hR).refl _
    obtain ⟨j,J⟩ := pa
    have X := (kappaVal_spec hR (EA.trans AA)).2.1.1
    change R 1 (p+kappaVal R β) (p+lhVal β)
    rw [J]
    simpa only [K] using (smallInterval_recurrence hR a1 AA ai j _ _
      (HP.trans_le (le_kappaVal hR (EA.trans AA))) (kappaVal_le_lhVal hR (EA.trans AA))
      (Rr.le.trans_eq K.symm)).1.2 X
  have Pg : R 1 p g := by
    rcases eq_zero_or_pos β with Z|HP
    · have Gh : g=p := by simp [g,Z,kappaVal_zero hR]
      rw [Gh]
      exact (laws hR).refl _
    have G' : v+kappaVal R a*cutExp a δ+kappaVal R β∈blockJBar R a q := by rw [K]; exact Ag
    have T := (native_grid_to_residual hR AA E Q (i:=cutExp a δ)
      (zero_le.trans_lt (lt_add_of_pos_right _ ((opow_pos β omega0_pos).trans_le (le_add_self : (ω:O)^β≤δ)))) RK G').1.2
    rw [kIndex_kappaVal hR (EA.trans AA)] at T
    change R 1 (v+a*cutExp a δ) (v+a*cutExp a δ+kappaVal R β)
    simpa only [K] using T (Tail HP).2.2.1
  refine ⟨?_,(laws hR).trans Pg Gr,fun I=> (Nonterm I).trans_le
    (nuVal_mem_nuSet hR a1 AA ai (add_one_le_of_lt I)).1.2⟩
  unfold blockJBar
  rcases Q.lt_or_eq with I|I
  · rw [if_pos I]
    exact ⟨Low,Nonterm I⟩
  · rw [if_neg I.not_lt]
    have R0 := (kappaVal_spec hR AA).2.1.1
    rw [K] at R0
    have T := (laws hR).between R0 (va.trans (le_self_add.trans le_self_add)) (Terminal_g I)
    exact ⟨Low,(kappaVal_spec hR AA).2.1.2 (K.symm ▸ (laws hR).trans T Gr)⟩

#print axioms mixed_point_bar_and_reach
end
end LogicUnity.CrossRepo.DotWilkenBridgeMixedCapRealize
