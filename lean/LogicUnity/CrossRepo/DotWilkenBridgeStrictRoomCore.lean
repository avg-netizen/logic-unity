import LogicUnity.CrossRepo.DotWilkenBridgeLimitStrictSolved

namespace LogicUnity.CrossRepo.DotWilkenBridgeStrictRoomCore
open Ordinal Order OriginalProblems.Patterns Wilken2021
open scoped Ordinal Classical
open DotAnswerCoreWall (O A admissible_epsilon native_kappa_gt_one)
open DotWilkenHeight RnKappaRecursion RnCarlsonRecurrence RnCarlsonRow2Recurrence
open DotWilkenBridgeNativeCycleLimitRoom
open DotWilkenBridgeWeakCycleRoom
open DotWilkenBridgeSecondStrictNativeWall
open HeightStopsTerminalCaps (nextEps nextEps_isEps lt_nextEps)
open AnswerCoreFirstChainThreshold
noncomputable section
set_option maxHeartbeats 2200000

def restartIndex (a : O) : O := (ω:O)^(a*ω+1)

def restartOffset (a r : O) : O := a*(a*ω+2)+r

def restartCrest (R : Rows) (a : O) : O := nuVal R a (restartIndex a)+a*(a*ω+2)

def RestartRoom (R : Rows) (a r : O) : Prop :=
  r<a ∧ restartCrest R a+r≤lhVal a

theorem restart_index_admitted {R : Rows} (hR : presents (·≤2) false R)
    {a : O} (aA : a<A) (E : IsEps a) (S : a^ω<muVal R a) :
    restartIndex a≤muVal R a :=
  (native_actual_grid_pentagon hR aA E ((idx_power E).trans_lt S)).1

theorem restart_room_zero {R : Rows} (hR : presents (·≤2) false R)
    {a : O} (AH : a≤nativeChainIndex 1) (E : IsEps a) (S : a^ω<muVal R a) :
    RestartRoom R a 0 := by
  have aA := AH.trans_lt (nativeChainIndex_lt_A 1)
  have K := HeightStopsTernaryVeblen.kappa_fixed_of_eps_le_nativeChainIndex_one hR AH E
  obtain ⟨a1,ai⟩ := admissible_epsilon E
  obtain ⟨Q,_,L⟩ := native_actual_grid_pentagon hR aA E ((idx_power E).trans_lt S)
  rw [K] at L
  refine ⟨a1.pos,?_⟩
  simpa only [restartCrest,restartIndex,add_zero] using (L.trans (nuVal_le_lh2_le_lhVal hR a1 aA ai Q).2.1)

theorem restart_nonterminal_width {R : Rows} (hR : presents (·≤2) false R)
    {a : O} (aA : a<A) (E : IsEps a) (S : restartIndex a<muVal R a) :
    nuWidth R a (restartIndex a)=kappaVal R a*(a*ω+3) := by
  have Cap0 := powerCap_cycle_limit_exact hR aA E
    (((isNormal_opow one_lt_omega0).strictMono (lt_add_one (a*ω))).trans S)
  have Cap1 : powerCap R a (a*ω+1)=a*(a*ω+3) := by
    rw [powerCap_succ hR aA E S,Cap0,←mul_add_one,add_assoc]
    norm_num
  have J : powerWidthIdx R a (a*ω+1)=a*ω+3 :=
    mul_left_cancel₀ (one_lt_of_eps E).pos.ne' Cap1
  rw [restartIndex,←powerWidthIdx_mul hR aA E S,J]

theorem restart_room_in_bar {R : Rows} (hR : presents (·≤2) false R)
    {a r t : O} (aA : a<A) (E : IsEps a) (K : kappaVal R a=a)
    (Q : restartIndex a≤muVal R a) (M : RestartRoom R a r) (T : t≤restartOffset a r) :
    nuVal R a (restartIndex a)+t∈blockJBar R a (restartIndex a) := by
  unfold blockJBar
  rcases Q.lt_or_eq with L|L
  · rw [if_pos L,←nuWidth_endpoint hR aA E L,restart_nonterminal_width hR aA E L,K]
    have X : restartOffset a r<a*(a*ω+3) := by
      rw [restartOffset,show (3:O)=2+1 by norm_num,←add_assoc,mul_add_one]
      exact (add_lt_add_iff_left _).2 M.1
    exact ⟨le_self_add,(add_lt_add_iff_left _).2 (T.trans_lt X)⟩
  · rw [if_neg L.not_lt]
    exact ⟨le_self_add,((add_le_add_iff_left _).2 T).trans
      (by simpa only [restartOffset,restartCrest,add_assoc] using M.2)⟩

theorem overshoot_has_all_restart_room {R : Rows} (hR : presents (·≤2) false R)
    {a r : O} (AH : a≤nativeChainIndex 1) (E : IsEps a)
    (S : restartIndex a<muVal R a) (RA : r<a) :
    RestartRoom R a r := by
  have aA := AH.trans_lt (nativeChainIndex_lt_A 1)
  have K := HeightStopsTernaryVeblen.kappa_fixed_of_eps_le_nativeChainIndex_one hR AH E
  obtain ⟨a1,ai⟩ := admissible_epsilon E
  have X := (nuWidth_endpoint hR aA E S)
  rw [restart_nonterminal_width hR aA E S,K] at X
  have Y := (nuVal_mem_nuSet hR a1 aA ai (add_one_le_of_lt S)).1.2
  refine ⟨RA,?_⟩
  calc
    restartCrest R a+r ≤ restartCrest R a+a := (add_le_add_iff_left _).2 RA.le
    _ = nuVal R a (restartIndex a)+a*(a*ω+3) := by
      rw [restartCrest,add_assoc,←mul_add_one,add_assoc,show (2:O)+1=3 by norm_num]
    _ ≤ lhVal a := X.trans_le Y

theorem exact_restart_wall_before_next_cell {R : Rows} (hR : presents (·≤2) false R)
    {a : O} (AH : a≤nativeChainIndex 1) (E : IsEps a) (S : muVal R a=restartIndex a) :
    lhVal a<restartCrest R a+a := by
  have aA := AH.trans_lt (nativeChainIndex_lt_A 1)
  have K := HeightStopsTernaryVeblen.kappa_fixed_of_eps_le_nativeChainIndex_one hR AH E
  obtain ⟨a1,ai⟩ := admissible_epsilon E
  have NT := ((isNormal_opow one_lt_omega0).strictMono (lt_add_one (a*ω))).trans_eq S.symm
  obtain ⟨r,RA,W⟩ := terminal_succ_cap hR aA E S.symm
  rw [powerCap_cycle_limit_exact hR aA E NT] at W
  have Y := W.trans_lt ((add_lt_add_iff_left _).2 RA)
  let v := nuVal R a (restartIndex a)
  have V := (nuVal_mem_nuSet hR a1 aA ai S.ge).1.2
  have X : liftChart R a v (a*(a*ω+2)+a)=restartCrest R a+a := by
    change liftChart R a v (a*(a*ω+2)+a)=v+a*(a*ω+2)+a
    rw [←mul_add_one,←add_zero (a*((a*ω+2)+1)),lift_mul_add a1.pos,
      kappaVal_zero hR,add_zero,K,mul_add_one,←add_assoc]
  by_contra! N
  have J := (chart_adjunction hR aA E V).1 (X.trans_le N)
  exact Y.not_ge J

theorem overshoot_iff_all_restart_room {R : Rows} (hR : presents (·≤2) false R)
    {a : O} (AH : a≤nativeChainIndex 1) (E : IsEps a) (S : a^ω<muVal R a) :
    restartIndex a<muVal R a ↔ ∀ r<a,RestartRoom R a r := by
  refine ⟨fun H r R=>overshoot_has_all_restart_room hR AH E H R,?_⟩
  intro F
  have aA := AH.trans_lt (nativeChainIndex_lt_A 1)
  by_contra! J
  have Eq := J.antisymm (restart_index_admitted hR aA E S)
  have L := exact_restart_wall_before_next_cell hR AH E Eq
  have Lim := NativeMuFirstLevel.eps_limit E (one_lt_of_eps E).pos
  have W : restartCrest R a+a≤lhVal a := by
    rw [(Ordinal.isNormal_add_right (restartCrest R a)).apply_of_isSuccLimit Lim]
    exact Ordinal.iSup_le fun r=>(F r.1 r.2).2
  exact L.not_ge W

#print axioms restart_index_admitted
#print axioms restart_room_zero
#print axioms restart_room_in_bar
#print axioms overshoot_iff_all_restart_room
end
end LogicUnity.CrossRepo.DotWilkenBridgeStrictRoomCore
