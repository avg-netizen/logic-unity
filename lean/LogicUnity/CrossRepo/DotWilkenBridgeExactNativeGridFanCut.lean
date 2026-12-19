import LogicUnity.CrossRepo.DotWilkenBridgeExactRelativeGridFan
import LogicUnity.CrossRepo.DotWilkenBridgeNoAlignedTerminalLimit
import LogicUnity.CrossRepo.DotWilkenBridgeAllNonterminalWidths

namespace LogicUnity.CrossRepo.DotWilkenBridgeExactNativeGridFanCut
open Ordinal Order OriginalProblems.Patterns Wilken2021
open scoped Classical Ordinal
open DotAnswerCoreWall (O A admissible_epsilon)
open RnKappaRecursion RnCarlsonRow2Recurrence DotWilkenHeight
open RnCarlsonRecurrence (isSuccLimit_omega0_opow)
open DotWilkenBridgeRelativeWallAdd DotWilkenBridgeEpsilonHullReach
open DotWilkenBridgeRelativeGridChainTowers DotWilkenBridgeExactRelativeGridFan
open DotWilkenBridgePowerCapBaseChange DotWilkenBridgeNoAlignedTerminalLimit DotWilkenBridgeAllNonterminalWidths
open HeightStopsTerminalCaps (nextEps nextEps_isEps lt_nextEps)
noncomputable section
set_option maxHeartbeats 8000000

theorem native_cap_below_principal {R : Rows} (hR : presents (·≤2) false R)
    {a e d : O} (aA : a<A) (A : (ω:O)^a=a) (P : a<(ω:O)^d) (C : (ω:O)^d≤nextEps a)
    (L : a*e<(ω:O)^d) (H : (ω:O)^e<muVal R a) :
    powerCap R a e<(ω:O)^d := by
  induction e using Ordinal.limitRecOn with
  | zero =>
    rw [powerCap_below_base hR aA A (admissible_epsilon A).1.pos H,zero_add,mul_one]
    exact P
  | add_one g IH =>
    have ap := (admissible_epsilon A).1.pos
    have lt := (mul_lt_mul_of_pos_left (lt_add_one g) ap).trans L
    have hh := ((isNormal_opow one_lt_omega0).strictMono (lt_add_one g)).trans H
    rw [powerCap_succ hR aA A H]
    exact isPrincipal_add_omega0_opow _ (IH lt hh) P
  | limit e G _ =>
    have Q := nonterminal_limit_cap_exact hR aA A G H
    have W := wall_below_principal A L C
    by_cases T : ∃ j,relativeWallIndex a (a*e)=a*(j+1)
    · exact (Q.1 T).trans_lt W
    · exact (Q.2 T).trans_lt (isPrincipal_add_omega0_opow _ W P)

theorem native_terminal_offset_lt_principal {R : Rows} (hR : presents (·≤2) false R)
    {a e d : O} (aA : a<A) (A : (ω:O)^a=a) (K : kappaVal R a=a)
    (P : a<(ω:O)^d) (C : (ω:O)^d≤nextEps a) (L : a*e<(ω:O)^d)
    (H : (ω:O)^e=muVal R a) :
    lhVal a<nuVal R a (muVal R a)+(ω:O)^d := by
  obtain ⟨a1,ai⟩ := admissible_epsilon A
  let v := nuVal R a (muVal R a)
  have V := (nuVal_mem_nuSet hR a1 aA ai (le_rfl : muVal R a≤muVal R a)).1.2
  rcases Ordinal.zero_or_succ_or_isSuccLimit e with Z|⟨g,Z⟩|lim
  · rw [Z,opow_zero] at H
    exact False.elim (one_lt_omega0.not_ge ((omega0_le_muVal hR aA A).trans_eq H.symm))
  · subst e
    rw [Order.succ_eq_add_one] at H L
    have B := ((isNormal_opow one_lt_omega0).strictMono (lt_add_one g)).trans_eq H
    have lc := (mul_lt_mul_of_pos_left (lt_add_one g) a1.pos).trans L
    obtain ⟨r,R,Q⟩ := successor_power_terminal_residue hR aA A H
    have W := powerWidthIdx_mul hR aA A B
    rw [K,←powerCap] at W
    rw [H,←W,add_assoc] at Q
    rw [K] at R
    rw [Q]
    exact (add_lt_add_iff_left _).2 ((isPrincipal_add_omega0_opow _)
      (native_cap_below_principal hR aA A P C lc B) (R.trans P))
  · let w := relativeWallIndex a (a*e)
    obtain ⟨u,U,_,B⟩ := terminal_limit_root_wall hR aA A lim H
    rw [U] at B
    have W := wall_below_principal A L C
    have ap := a1.pos
    have J : w+a=a*(w/a+1) := by
      calc
        _ = (a*(w/a)+w%a)+a := congrArg (·+a) (Ordinal.div_add_mod w a).symm
        _ = _ := by rw [add_assoc,(principal_of_eps A).add_eq_right (Ordinal.mod_lt w ap.ne'),mul_add_one]
    have Eq : liftChart R a v (w+a)=v+(w+a) := by
      rw [J,←add_zero (a*(w/a+1)),lift_mul_add ap,kappaVal_zero hR,add_zero,K]
      simp only [add_zero]
    have T : lhVal a<v+(w+a) := by
      rw [←Eq]
      apply lt_of_not_ge
      intro F
      have F' := (chart_adjunction hR aA A V).1 F
      change w+a≤lowerChart R a v (lhVal a) at F'
      rw [show v=nuVal R a ((ω:O)^e) from congrArg (nuVal R a) H.symm] at F'
      exact B.not_ge F'
    exact T.trans ((add_lt_add_iff_left _).2 (isPrincipal_add_omega0_opow _ W P))

theorem leastRack_successor_grid {a : O} (A : (ω:O)^a=a) (n : Nat) :
    ∃ j, leastRack a n=a*(j+1) := by
  induction n with
  | zero => exact ⟨0,by rw [leastRack_zero A,zero_add,mul_one]⟩
  | succ n IH =>
    obtain ⟨j,J⟩ := IH
    refine ⟨(ω:O)^rootPower a n+j,?_⟩
    rw [leastRack_succ A,J,mul_add_one,mul_add_one,mul_add,←add_assoc]
    rfl

def GridFanHere (R : Rows) (a : O) (n : Nat) : Prop :=
  ∃ ξ≤muVal R a, ∃ l : List O,l.length=n+2 ∧ GridChain a l ∧
    ∀ x∈l,nuVal R a ξ+x∈blockJBar R a ξ

/-- Exact native μ threshold for n+2 nested grid targets sharing a ν
source. The cutoff coordinate grows by genuine iterated relative
principal powers. The marked chart is a witness for the actual bar. -/
theorem native_grid_fan_exact_cut {R : Rows} (hR : presents (·≤2) false R)
    {a : O} (aA : a<A) (A : (ω:O)^a=a) (K : kappaVal R a=a) (n : Nat) :
    GridFanHere R a n ↔ (ω:O)^((ω:O)^rootPower a n+1)≤muVal R a := by
  let η : O := (ω:O)^rootPower a n
  let p := rootPower a (n+1)
  let d := a+rootPower a n
  have ep := rootPower_pos A n
  have lim : IsSuccLimit η := isSuccLimit_omega0_opow ep
  have PE : (ω:O)^d=p := by rw [opow_add,A]; rfl
  have ap := (admissible_epsilon A).1.pos
  have apt : a<p := by
    change a<a*η
    have E' := (isNormal_opow one_lt_omega0).strictMono ep
    rw [opow_zero] at E'
    simpa only [mul_one] using mul_lt_mul_of_pos_left E' ap
  have pc := rootPower_below A (n+1)
  have T := leastRack_root_le A (n+1)
  have S := leastRack_successor_grid A (n+1)
  have S' : ∃ j,relativeWallIndex a (a*η)=a*(j+1) := S
  obtain ⟨a1,ai⟩ := admissible_epsilon A
  constructor
  · rintro ⟨ξ,H,l,len,G,W⟩
    by_contra! N
    obtain ⟨e,ep',Q⟩ := muVal_exists_opow hR aA A
    have F : e<η+1 := (opow_lt_opow_iff_right one_lt_omega0).1 (Q.symm.trans_lt N)
    have E : e<η := by
      rcases (Order.lt_add_one_iff.1 F).lt_or_eq with H|H
      · exact H
      · rw [H] at Q
        exact False.elim (terminal_limit_no_successor_grid hR aA A lim Q.symm S')
    have fa : a*e<(ω:O)^d := (mul_lt_mul_of_pos_left E ap).trans_eq PE.symm
    let s := l.toFinset.sup id
    have X (x) (hx : x∈l) : x<p := by
      rcases H.lt_or_eq with J|J
      · have Rw := W x hx
        unfold blockJBar at Rw
        rw [if_pos J,←nuWidth_endpoint hR aA A J] at Rw
        have ex : logend ξ≤e := by
          rcases eq_zero_or_pos ξ with rfl|P
          · simp [logend]
          · exact ((opow_lt_opow_iff_right one_lt_omega0).1
              (((opow_logend P.ne').trans_le (tEnd_le P.ne')).trans_lt (J.trans_eq Q))).le
        have j : (ω:O)^logend ξ<muVal R a := by
          rcases eq_zero_or_pos ξ with rfl|P
          · rw [show logend (0:O)=0 by simp [logend],opow_zero]
            exact one_lt_omega0.trans_le (omega0_le_muVal hR aA A)
          · exact ((opow_logend P.ne').trans_le (tEnd_le P.ne')).trans_lt J
        have B := native_cap_below_principal hR aA A (apt.trans_eq PE.symm) (PE.trans_le pc.le)
          ((mul_le_mul_right ex a).trans_lt fa) j
        exact ((add_lt_add_iff_left _).1 Rw.2).trans
          ((normalized_native_width hR aA A K J).trans_lt B) |>.trans_eq PE
      · have Rw := W x hx
        unfold blockJBar at Rw
        rw [if_neg J.not_lt,J] at Rw
        have B := native_terminal_offset_lt_principal hR aA A K (apt.trans_eq PE.symm)
          (PE.trans_le pc.le) fa Q.symm
        exact ((add_lt_add_iff_left _).1 (Rw.2.trans_lt B)).trans_eq PE
    have B : s<p := (Finset.sup_lt_iff (rootPower_pos A _)).2 (fun x hx=>X x (List.mem_toFinset.1 hx))
    have L := grid_chain_minimum_top A (n+1) l s len G
      (fun x hx=>Finset.le_sup (f:=id) (List.mem_toFinset.2 hx))
    exact B.not_ge (T.trans L)
  · intro H
    let ξ : O := (ω:O)^(η+1)
    have nt : (ω:O)^η<muVal R a :=
      ((isNormal_opow one_lt_omega0).strictMono (lt_add_one η)).trans_le H
    have Pc := (nonterminal_limit_cap_exact hR aA A lim nt).1 S'
    have W := powerWidthIdx_mul hR aA A nt
    rw [K,←powerCap,Pc] at W
    obtain ⟨l,len,G,L⟩ := grid_chain_minimum_attained A (n+1)
    refine ⟨ξ,H,l,len,G,?_⟩
    intro x hx
    rcases H.lt_or_eq with J|J
    · unfold blockJBar
      rw [if_pos J,←nuWidth_endpoint hR aA A J]
      have P := successor_power_exact_width_nonterminal hR aA A J
      rw [←W,K] at P
      exact ⟨le_self_add,(add_lt_add_iff_left _).2
        ((L x hx).trans_lt (P.symm ▸ lt_add_of_pos_right _ ap))⟩
    · unfold blockJBar
      rw [if_neg J.not_lt]
      obtain ⟨r,_,T⟩ := successor_power_terminal_residue hR aA A J
      rw [←W] at T
      exact ⟨le_self_add,((add_le_add_iff_left _).2 (L x hx)).trans
        (le_self_add.trans_eq T.symm)⟩

#print axioms native_grid_fan_exact_cut
end
end LogicUnity.CrossRepo.DotWilkenBridgeExactNativeGridFanCut
