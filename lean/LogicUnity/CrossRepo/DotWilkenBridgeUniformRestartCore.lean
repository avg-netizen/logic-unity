import LogicUnity.CrossRepo.DotWilkenBridgeStrictRoomDoubleGrid

namespace LogicUnity.CrossRepo.DotWilkenBridgeUniformRestartCore
open Ordinal Order OriginalProblems.Patterns Wilken2021
open scoped Ordinal Classical
open DotAnswerCoreWall (O A admissible_epsilon native_kappa_gt_one on_grid)
open DotWilkenHeight RnKappaRecursion RnCarlsonRecurrence RnCarlsonRow2Recurrence
open DotWilkenBridgeNativeCycleLimitRoom
open DotWilkenBridgeWeakCycleRoom
open DotWilkenBridgeSecondStrictNativeWall
open HeightStopsTerminalCaps (nextEps nextEps_isEps lt_nextEps nextEps_le_of_lt_eps)
open AnswerCoreFirstChainThreshold
noncomputable section
set_option maxHeartbeats 2300000

/-- Phase n is the (n+1)-st positive finite coefficient past the weak cycle. -/
def phaseExp (a : O) (n : ℕ) : O := (a*ω+(n:O))+1
def phaseIndex (a : O) (n : ℕ) : O := (ω:O)^phaseExp a n
def phaseSpan (a : O) (n : ℕ) : O := a*(phaseExp a n+1)
def phaseOffset (a : O) (n : ℕ) (r : O) : O := phaseSpan a n+r
def phaseCrest (R : Rows) (a : O) (n : ℕ) : O := nuVal R a (phaseIndex a n)+phaseSpan a n
def PhaseRoom (R : Rows) (a : O) (n : ℕ) (r : O) : Prop :=
  r<a ∧ phaseCrest R a n+r≤lhVal a

theorem phaseExp_succ (a : O) (n : ℕ) : phaseExp a (n+1)=phaseExp a n+1 := by
  simp only [phaseExp,Nat.cast_add,Nat.cast_one,add_assoc]

theorem phaseExp_before_succ (a : O) (n : ℕ) : a*ω+(n:O)<phaseExp a n :=
  lt_add_one _

theorem phaseExp_lt_next_eps {a : O} (E : IsEps a) (n : ℕ) :
    phaseExp a n<nextEps a := by
  have X := lt_nextEps a
  have F := nextEps_isEps a
  have W : ω<nextEps a := (omega0_le_of_opow_self E).trans_lt X
  exact (principal_of_eps F) ((principal_of_eps F) ((epsMult₁₉ F).1 X W)
    ((natCast_lt_omega0 n).trans W)) (one_lt_of_eps F)

theorem phaseIndex_lt_next_eps {a : O} (E : IsEps a) (n : ℕ) :
    phaseIndex a n<nextEps a :=
  ((isNormal_opow one_lt_omega0).strictMono (phaseExp_lt_next_eps E n)).trans_eq (nextEps_isEps a)

theorem phaseIndex_succ_le_of_lt {R : Rows} (hR : presents (·≤2) false R)
    {a : O} (AA : a<A) (E : IsEps a) {n : ℕ} (H : phaseIndex a n<muVal R a) :
    phaseIndex a (n+1)≤muVal R a := by
  obtain ⟨η,_,M⟩ := muVal_exists_opow hR AA E
  have B := (isNormal_opow one_lt_omega0).strictMono.lt_iff_lt.1 (H.trans_eq M)
  rw [M,phaseIndex,phaseExp_succ]
  exact (isNormal_opow one_lt_omega0).monotone (add_one_le_of_lt B)

theorem finite_phase_power_cap {R : Rows} (hR : presents (·≤2) false R)
    {a : O} (AA : a<A) (E : IsEps a) :
    ∀ n : ℕ,(ω:O)^(a*ω+(n:O))<muVal R a →
      powerCap R a (a*ω+(n:O))=a*(a*ω+(n:O)+2) := by
  intro n
  induction n with
  | zero =>
    simp only [Nat.cast_zero,add_zero]
    exact powerCap_cycle_limit_exact hR AA E
  | succ n IH =>
    rw [Nat.cast_succ,←add_assoc (a*ω)]
    intro H
    rw [powerCap_succ hR AA E H,
      IH (((isNormal_opow one_lt_omega0).strictMono (lt_add_one _)).trans H),
      ←mul_add_one,add_assoc (a*ω+(n:O)) 2 1,add_assoc (a*ω+(n:O)) 1 2]
    norm_num

theorem phase_previous_power_cap {R : Rows} (hR : presents (·≤2) false R)
    {a : O} (AA : a<A) (E : IsEps a) {n : ℕ} (H : phaseIndex a n≤muVal R a) :
    powerCap R a (a*ω+(n:O))=phaseSpan a n := by
  have J := ((isNormal_opow one_lt_omega0).strictMono (phaseExp_before_succ a n)).trans_le H
  rw [finite_phase_power_cap hR AA E n J,phaseSpan,phaseExp,
    show a*ω+(n:O)+1+1=a*ω+(n:O)+2 by rw [add_assoc,one_add_one_eq_two]]

theorem phase_nonterminal_width {R : Rows} (hR : presents (·≤2) false R)
    {a : O} (AA : a<A) (E : IsEps a) {n : ℕ} (H : phaseIndex a n<muVal R a) :
    nuWidth R a (phaseIndex a n)=kappaVal R a*(phaseExp a n+2) := by
  have F : powerCap R a (phaseExp a n)=a*(phaseExp a n+2) := by
    rw [phaseExp,powerCap_succ hR AA E H,phase_previous_power_cap hR AA E H.le,
      phaseSpan,←mul_add_one,add_assoc,one_add_one_eq_two]
    rfl
  have I : powerWidthIdx R a (phaseExp a n)=phaseExp a n+2 :=
    mul_left_cancel₀ (one_lt_of_eps E).pos.ne' F
  rw [phaseIndex,←powerWidthIdx_mul hR AA E H,I]

theorem phase_terminal_relative_cap {R : Rows} (hR : presents (·≤2) false R)
    {a : O} (AA : a<A) (E : IsEps a) {n : ℕ} (H : muVal R a=phaseIndex a n) :
    ∃ r<a,terminalCap R a (phaseExp a n)=phaseSpan a n+r := by
  obtain ⟨r,L,T⟩ := terminal_succ_cap hR AA E H.symm
  exact ⟨r,L,T.trans (congrArg (·+r) (phase_previous_power_cap hR AA E H.ge))⟩

theorem phase_crest_is_rowtwo {R : Rows} (hR : presents (·≤2) false R)
    {a : O} (AA : a<A) (E : IsEps a) {n : ℕ} (H : phaseIndex a n≤muVal R a) :
    let v := nuVal R a (phaseIndex a n)
    let d := v+kappaVal R a*(phaseExp a n+1)
    R 2 v d ∧ d≤lh2 R v := by
  obtain ⟨a1,ai⟩ := admissible_epsilon E
  have kp := (native_kappa_gt_one hR AA E).pos
  let q := phaseIndex a n
  let v := nuVal R a q
  let k := kappaVal R a
  let d := v+k*(phaseExp a n+1)
  have L : d≤lh2 R v := by
    rcases H.lt_or_eq with NT|EQ
    · have W := nuWidth_endpoint hR AA E NT
      have U := nuVal_succ_eq_lh2_add_kappa hR a1 AA ai NT
      rw [phase_nonterminal_width hR AA E NT,U] at W
      change v+k*(phaseExp a n+2)=lh2 R v+k at W
      obtain ⟨j,J⟩ := on_grid kp (nuVal_mem_nuSet hR a1 AA ai H).2.1
        (nuVal_le_lh2_le_lhVal hR a1 AA ai H).2.2 (nuVal_le_lh2_le_lhVal hR a1 AA ai H).1
      have G : lh2 R v=v+k*j := J
      rw [G,add_assoc,←mul_add_one] at W
      have Eq := mul_left_cancel₀ kp.ne' (add_left_cancel W)
      have E1 : (phaseExp a n+1)+1=j+1 := (add_assoc (phaseExp a n) 1 1).trans
        (by simpa only [one_add_one_eq_two] using Eq)
      have T : phaseExp a n+1=j := Order.succ_injective (by
        rw [Order.succ_eq_add_one,Order.succ_eq_add_one]
        exact E1)
      exact (congrArg (fun u : O=>v+k*u) T).trans_le G.ge
    · obtain ⟨r,_,C⟩ := phase_terminal_relative_cap hR AA E EQ.symm
      have A : phaseSpan a n≤terminalCap R a (phaseExp a n) := C ▸ le_self_add
      have DL := (chart_adjunction hR AA E (nuVal_mem_nuSet hR a1 AA ai H).1.2).2
        (show phaseSpan a n≤lowerChart R a v (lhVal a) from A)
      rw [phaseSpan,←add_zero (a*(phaseExp a n+1)),lift_mul_add a1.pos,kappaVal_zero hR,add_zero] at DL
      have Bar : d∈blockJBar R a q := by rw [blockJBar,if_neg EQ.not_lt]; exact ⟨le_self_add,DL⟩
      have R := (rowTwo_nuVal_iff_mem_bar_dvd hR a1 AA ai H).2 ⟨Bar,
        dvd_add (nuVal_mem_nuSet hR a1 AA ai H).2.1 (dvd_mul_right _ _)⟩
      exact ((rowTwo_nuVal_iff_mem_blockJ_dvd hR a1 AA ai H).1 R).1.2
  have B := blockJ_subset_blockJBar hR a1 AA ai H (show d∈blockJ R a q from ⟨le_self_add,L⟩)
  exact ⟨(rowTwo_nuVal_iff_mem_bar_dvd hR a1 AA ai H).2
    ⟨B,dvd_add (nuVal_mem_nuSet hR a1 AA ai H).2.1 (dvd_mul_right _ _)⟩,L⟩

theorem phase_room_zero {R : Rows} (hR : presents (·≤2) false R)
    {a : O} (AH : a≤nativeChainIndex 1) (E : IsEps a) {n : ℕ} (H : phaseIndex a n≤muVal R a) :
    PhaseRoom R a n 0 := by
  have AA := AH.trans_lt (nativeChainIndex_lt_A 1)
  have K := HeightStopsTernaryVeblen.kappa_fixed_of_eps_le_nativeChainIndex_one hR AH E
  obtain ⟨a1,ai⟩ := admissible_epsilon E
  have J := (phase_crest_is_rowtwo hR AA E H).2
  rw [K] at J
  exact ⟨a1.pos,by simpa only [phaseCrest,phaseSpan,add_zero] using
    (J.trans (nuVal_le_lh2_le_lhVal hR a1 AA ai H).2.1)⟩

theorem phase_room_in_bar {R : Rows} (hR : presents (·≤2) false R)
    {a r t : O} (AA : a<A) (E : IsEps a) (K : kappaVal R a=a) {n : ℕ}
    (Q : phaseIndex a n≤muVal R a) (M : PhaseRoom R a n r) (T : t≤phaseOffset a n r) :
    nuVal R a (phaseIndex a n)+t∈blockJBar R a (phaseIndex a n) := by
  unfold blockJBar
  rcases Q.lt_or_eq with L|L
  · rw [if_pos L,←nuWidth_endpoint hR AA E L,phase_nonterminal_width hR AA E L,K]
    have X : phaseOffset a n r<a*(phaseExp a n+2) := by
      have Z : a*(phaseExp a n+2)=phaseSpan a n+a := by
        rw [phaseSpan,show phaseExp a n+2=(phaseExp a n+1)+1 by rw [add_assoc,one_add_one_eq_two]]
        exact mul_add_one a (phaseExp a n+1)
      rw [phaseOffset,Z]
      exact (add_lt_add_iff_left _).2 M.1
    exact ⟨le_self_add,(add_lt_add_iff_left _).2 (T.trans_lt X)⟩
  · rw [if_neg L.not_lt]
    exact ⟨le_self_add,((add_le_add_iff_left _).2 T).trans
      (by simpa only [phaseOffset,phaseCrest,add_assoc] using M.2)⟩

theorem higher_phase_has_all_room {R : Rows} (hR : presents (·≤2) false R)
    {a r : O} (AH : a≤nativeChainIndex 1) (E : IsEps a) {n : ℕ}
    (S : phaseIndex a n<muVal R a) (RA : r<a) : PhaseRoom R a n r := by
  have AA := AH.trans_lt (nativeChainIndex_lt_A 1)
  have K := HeightStopsTernaryVeblen.kappa_fixed_of_eps_le_nativeChainIndex_one hR AH E
  obtain ⟨a1,ai⟩ := admissible_epsilon E
  have X := nuWidth_endpoint hR AA E S
  rw [phase_nonterminal_width hR AA E S,K] at X
  have Y := (nuVal_mem_nuSet hR a1 AA ai (add_one_le_of_lt S)).1.2
  refine ⟨RA,?_⟩
  calc
    phaseCrest R a n+r ≤ phaseCrest R a n+a := (add_le_add_iff_left _).2 RA.le
    _ = nuVal R a (phaseIndex a n)+a*(phaseExp a n+2) := by
      rw [phaseCrest,phaseSpan,add_assoc,←mul_add_one,add_assoc,one_add_one_eq_two]
    _ ≤ lhVal a := X.trans_le Y

theorem phase_wall_before_next_cell {R : Rows} (hR : presents (·≤2) false R)
    {a : O} (AH : a≤nativeChainIndex 1) (E : IsEps a) {n : ℕ} (S : muVal R a=phaseIndex a n) :
    lhVal a<phaseCrest R a n+a := by
  have AA := AH.trans_lt (nativeChainIndex_lt_A 1)
  have K := HeightStopsTernaryVeblen.kappa_fixed_of_eps_le_nativeChainIndex_one hR AH E
  obtain ⟨a1,ai⟩ := admissible_epsilon E
  obtain ⟨r,RA,W⟩ := phase_terminal_relative_cap hR AA E S
  have Y := W.trans_lt ((add_lt_add_iff_left (phaseSpan a n)).2 RA)
  let v := nuVal R a (phaseIndex a n)
  have V := (nuVal_mem_nuSet hR a1 AA ai S.ge).1.2
  have X : liftChart R a v (phaseSpan a n+a)=phaseCrest R a n+a := by
    rw [phaseSpan,←mul_add_one,←add_zero (a*((phaseExp a n+1)+1)),lift_mul_add a1.pos,
      kappaVal_zero hR,add_zero,K,mul_add_one,←add_assoc]
    rfl
  by_contra! N
  have J := (chart_adjunction hR AA E V).1 (X.trans_le N)
  exact Y.not_ge J

theorem higher_phase_iff_all_room {R : Rows} (hR : presents (·≤2) false R)
    {a : O} (AH : a≤nativeChainIndex 1) (E : IsEps a) {n : ℕ}
    (S : phaseIndex a n≤muVal R a) :
    phaseIndex a n<muVal R a ↔ ∀ r<a,PhaseRoom R a n r := by
  refine ⟨fun H _ R=>higher_phase_has_all_room hR AH E H R,?_⟩
  intro F
  by_contra! J
  have L := phase_wall_before_next_cell hR AH E (J.antisymm S)
  have Lim := NativeMuFirstLevel.eps_limit E (one_lt_of_eps E).pos
  have W : phaseCrest R a n+a≤lhVal a := by
    rw [(Ordinal.isNormal_add_right (phaseCrest R a n)).apply_of_isSuccLimit Lim]
    exact Ordinal.iSup_le fun r=>(F r.1 r.2).2
  exact L.not_ge W

#print axioms phase_crest_is_rowtwo
#print axioms phase_wall_before_next_cell
#print axioms higher_phase_iff_all_room
end
end LogicUnity.CrossRepo.DotWilkenBridgeUniformRestartCore
