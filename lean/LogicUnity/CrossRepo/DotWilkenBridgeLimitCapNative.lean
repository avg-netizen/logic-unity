import LogicUnity.CrossRepo.DotWilkenBridgeLimitCapMarker

namespace LogicUnity.CrossRepo.DotWilkenBridgeLimitCapNative
open Ordinal Order OriginalProblems.Patterns Wilken2021
open scoped Ordinal Classical
open DotAnswerCoreWall (O A admissible_epsilon native_kappa_gt_one on_grid)
open DotWilkenHeight RnKappaRecursion RnCarlsonRecurrence RnCarlsonRow2Recurrence RnCarlsonIncompressible
open DotWilkenBridgeNativeCellFold (bar_bounds in_bar_lower)
open DotWilkenBridgeNativeCycleLimitRoom DotWilkenBridgeSecondStrictNativeWall
open DotWilkenBridgeLimitStrictGrid DotWilkenBridgeGridCoordinates
open DotWilkenBridgeUniformRestartLimit DotWilkenBridgeLimitWeakSolved
open DotWilkenBridgePowerCapBaseChange
open DotWilkenBridgeLimitCapRelative DotWilkenBridgeLimitCapMarker
open AnswerCoreFirstChainThreshold
noncomputable section
set_option maxHeartbeats 2800000

def limitCrest (R : Rows) (a : O) : O := nuVal R a (limitPhaseIndex a)+a*limitExp a+1

theorem actual_limit_marker {R : Rows} (hR : presents (·≤2) false R)
    {a : O} (AH : a ≤ nativeChainIndex 1) (E : IsEps a) (Q : limitPhaseIndex a ≤ muVal R a) :
    let e := limitCrest R a
    (∃ x,0 < x ∧ LimitMark R x e) ∧ e ≤ lhVal a ∧
      (limitPhaseIndex a < muVal R a → e < lhVal a) := by
  have AA := AH.trans_lt (nativeChainIndex_lt_A 1)
  have K := HeightStopsTernaryVeblen.kappa_fixed_of_eps_le_nativeChainIndex_one hR AH E
  obtain ⟨a1,ai⟩ := admissible_epsilon E
  have ap := a1.pos
  let q := limitPhaseIndex a
  let v := nuVal R a q
  let p := v+a*limitExp a
  let e := p+1
  have V := nuVal_mem_nuSet hR a1 AA ai Q
  have vd := V.2.1
  have CA : e∈blockJBar R a q ∧ e ≤ lhVal a ∧ (q < muVal R a→e < lhVal a) := by
    rcases Q.lt_or_eq with I|I
    · have W := nuWidth_endpoint hR AA E I
      rw [limit_nonterminal_width_exact hR AA E I,K,mul_add_one,←add_assoc] at W
      have Ce : e < nuVal R a (q+1) := by
        change p+1 < nuVal R a (q+1)
        exact ((add_lt_add_iff_left p).2 a1).trans_eq W
      have El := Ce.trans_le (nuVal_mem_nuSet hR a1 AA ai (add_one_le_of_lt I)).1.2
      exact ⟨by rw [blockJBar,if_pos I]; exact ⟨le_self_add.trans le_self_add,Ce⟩,El.le,fun _=>El⟩
    · obtain ⟨w,Y,Lo,H⟩ := terminal_limit_root_wall hR AA E (limitExp_is_limit a) I
      rw [Y,(relative_limit_second_carry E).2.1] at Lo
      have LL := (chart_adjunction hR AA E V.1.2).2
        (show a*limitExp a+1 ≤ lowerChart R a v (lhVal a) from Lo)
      rw [lift_mul_add a1,kappaVal_one hR,K] at LL
      exact ⟨by rw [blockJBar,if_neg I.not_lt]; exact ⟨le_self_add.trans le_self_add,LL⟩,
        LL,fun X=>(X.ne I).elim⟩
  let y := v+a*(a*ω)
  let z := v+a*(a*ω+1)
  let s := z+1
  let d := v+a*(a*ω+2)
  have vy : v < y := lt_add_of_pos_right _ (mul_pos ap (mul_pos ap omega0_pos))
  have yz : y < z := (add_lt_add_iff_left v).2 ((isNormal_mul_right ap).strictMono (lt_add_one _))
  have zs : z < s := lt_add_one z
  have sd : s < d := by
    have J : z+a=d := by
      change v+a*(a*ω+1)+a=v+a*(a*ω+2)
      rw [add_assoc,←mul_add_one,add_assoc (a*ω),one_add_one_eq_two]
    exact ((add_lt_add_iff_left z).2 a1).trans_eq J
  have dp : d < p := (add_lt_add_iff_left v).2 ((isNormal_mul_right ap).strictMono
    ((add_lt_add_iff_left (a*ω)).2 (by simpa only [Nat.cast_two] using natCast_lt_omega0 2)))
  have pe : p < e := lt_add_one p
  have Grid (i : O) (Ii : v+a*i ≤ e) : R 2 v (v+a*i) := by
    have B := bar_bounds CA.1 le_self_add Ii
    exact (rowTwo_nuVal_iff_mem_bar_dvd hR a1 AA ai Q).2
      ⟨B,K.symm ▸ dvd_add (K ▸ vd) (dvd_mul_right _ _)⟩
  have RS : R 1 y s := by
    have SB := bar_bounds CA.1 (vy.trans (yz.trans zs)).le (sd.trans (dp.trans pe)).le
    have SS : v+kappaVal R a*(a*ω+1)+1∈blockJBar R a q := by rwa [K]
    have T := (native_grid_to_residual hR AA E Q (i:=a*ω) (mul_pos ap omega0_pos)
      (native_kappa_gt_one hR AA E) SS).1.2
    obtain ⟨_,W,_⟩ := relative_first_cycle_limit_exact_lh E
    simp only [relative_first_cycle_limit_ordinal E] at W
    rw [show kIndex (1:O)=1 from by simpa using kIndex_nat 1,mul_add_one] at T
    simpa only [K] using T W.1
  have RE : R 1 p e := by
    have B : v+kappaVal R a*limitExp a+1∈blockJBar R a q := by rw [K]; exact CA.1
    have T := (native_grid_to_residual hR AA E Q (i:=limitExp a) (limitExp_is_limit a).pos
      (native_kappa_gt_one hR AA E) B).1.2
    rw [show kIndex (1:O)=1 from by simpa using kIndex_nat 1] at T
    simpa only [K] using T (relative_limit_second_carry E).2.2
  have RT := bar_rowone hR a1 AA ai Q CA.1
  have VX : 0 < v := a1.pos.trans_le (K.symm.trans_le V.1.1)
  exact ⟨⟨v,VX,y,z,s,d,p,⟨vy,yz,zs,sd,Grid _ ((yz.trans (zs.trans (sd.trans (dp.trans pe)))).le),
    Grid _ ((zs.trans (sd.trans (dp.trans pe))).le),Grid _ ((dp.trans pe).le),RS⟩,
    dp,pe,Grid _ pe.le,RE,RT⟩,CA.2⟩

theorem first_limit_mu_and_native_wall_exact {R : Rows} (hR : presents (·≤2) false R) :
    let a := limitBranchPoint
    muVal R a=limitPhaseIndex a ∧ lhVal a=limitCrest R a := by
  let a := limitBranchPoint
  have First := (actual_weak_order_through_first_limit hR).1
  obtain ⟨AH,E,Q⟩ := First.1
  obtain ⟨W,WL,WS⟩ := actual_limit_marker hR AH E Q
  have No : ¬limitCrest R a < lhVal a := by
    intro M
    have A := AH.trans_lt (nativeChainIndex_lt_A 1)
    have K := HeightStopsTernaryVeblen.kappa_fixed_of_eps_le_nativeChainIndex_one hR AH E
    have L := (kappaVal_spec hR A).2.1.1
    rw [K] at L
    obtain ⟨e,EA,x,X,F⟩ := reflect_limit_mark hR L M W
    obtain ⟨b,BE,BH,EE,Mu⟩ := normalized_limit_mark_forces_limit hR (EA.trans_le AH) X F
    exact (BE.trans EA).not_ge (First.2 ⟨BH,EE,Mu⟩)
  exact ⟨(le_of_not_gt (fun X=>No (WS X))).antisymm Q,(le_of_not_gt No).antisymm WL⟩

#print axioms actual_limit_marker
#print axioms first_limit_mu_and_native_wall_exact
end
end LogicUnity.CrossRepo.DotWilkenBridgeLimitCapNative
