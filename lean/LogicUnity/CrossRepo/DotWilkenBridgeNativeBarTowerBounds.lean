import LogicUnity.CrossRepo.DotWilkenBridgeRelativeGridChainTowers
import LogicUnity.CrossRepo.DotWilkenBridgeAllNonterminalWidths

namespace LogicUnity.CrossRepo.DotWilkenBridgeNativeBarTowerBounds
open Ordinal Order OriginalProblems.Patterns Wilken2021
open scoped Classical Ordinal
open DotAnswerCoreWall (O A admissible_epsilon)
open RnKappaRecursion RnCarlsonRow2Recurrence DotWilkenHeight
open DotWilkenBridgeRelativeWallAdd DotWilkenBridgeEpsilonHullReach
open DotWilkenBridgeEpsilonTowerEnvelope
open DotWilkenBridgePowerCapBaseChange DotWilkenBridgeAllNonterminalWidths
open HeightStopsTerminalCaps (nextEps nextEps_isEps lt_nextEps)
noncomputable section
set_option maxHeartbeats 1150000

private theorem base_lt_tower {a : O} (E : (ω:O)^a=a) (n : Nat) : a<tower a n :=
  (lt_add_one a).trans_le ((tower_strict E).monotone (Nat.zero_le n))

private theorem marked_mul_below_tower {a e : O} (E : (ω:O)^a=a) (n : Nat)
    (H : e<tower a (n+1)) : a*e<tower a (n+2) := by
  have P : IsPrincipal (·+·) (tower a (n+1)) := isPrincipal_add_omega0_opow _
  have J : a+e<tower a (n+1) := P (base_lt_tower E _) H
  have Q : a*(ω:O)^e=(ω:O)^(a+e) := by rw [opow_add,E]
  exact ((mul_le_mul_right (Ordinal.right_le_opow e one_lt_omega0) a).trans_eq Q).trans_lt
    ((isNormal_opow one_lt_omega0).strictMono J)

theorem native_power_cap_below_tower {R : Rows} (hR : presents (·≤2) false R)
    {a e : O} (aA : a<A) (E : (ω:O)^a=a) (n : Nat)
    (B : e<tower a (n+1)) (H : (ω:O)^e<muVal R a) :
    powerCap R a e<tower a (n+2) := by
  have P : IsPrincipal (·+·) (tower a (n+2)) := isPrincipal_add_omega0_opow _
  induction e using Ordinal.limitRecOn with
  | zero =>
    rw [powerCap_below_base hR aA E (admissible_epsilon E).1.pos H,zero_add,mul_one]
    exact base_lt_tower E _
  | add_one e IH =>
    have L := (lt_add_one e).trans B
    have N := ((isNormal_opow one_lt_omega0).strictMono (lt_add_one e)).trans H
    rw [powerCap_succ hR aA E H]
    exact P (IH L N) (base_lt_tower E _)
  | limit e L _ =>
    have W : relativeWallIndex a (a*e)<tower a (n+2) :=
      wall_below_principal E (marked_mul_below_tower E n B) (tower_below_next (n+2)).le
    have G := nonterminal_limit_cap_exact hR aA E L H
    by_cases D : ∃ j, relativeWallIndex a (a*e)=a*(j+1)
    · exact (G.1 D).trans_lt W
    · exact (G.2 D).trans_lt (P W (base_lt_tower E _))

theorem bounded_mu_bounds_raw_native_bar {R : Rows} (hR : presents (·≤2) false R)
    {a ξ y : O} (aA : a<A) (E : (ω:O)^a=a) (K : kappaVal R a=a)
    (n : Nat) (H : muVal R a≤tower a n) (D : ξ≤muVal R a)
    (X : y∈blockJBar R a ξ) :
    y-nuVal R a ξ<tower a (n+2) := by
  obtain ⟨a1,ai⟩ := admissible_epsilon E
  have HM := H.trans_lt ((tower_strict E) (Nat.lt_succ_self n))
  have ap := a1.pos
  have P : IsPrincipal (·+·) (tower a (n+2)) := isPrincipal_add_omega0_opow _
  rcases D.lt_or_eq with N|Eq
  · unfold blockJBar at X
    rw [if_pos N,←nuWidth_endpoint hR aA E N] at X
    have v := (Ordinal.sub_lt_of_le X.1).2 X.2
    have xg : (ω:O)^logend ξ<muVal R a := by
      rcases eq_zero_or_pos ξ with rfl|Z
      · rw [show logend (0:O)=0 by simp [logend],opow_zero]
        exact one_lt_omega0.trans_le (omega0_le_muVal hR aA E)
      · exact ((opow_logend Z.ne').trans_le (tEnd_le Z.ne')).trans_lt N
    have lt := ((Ordinal.right_le_opow (logend ξ) one_lt_omega0).trans_lt xg).trans HM
    exact v.trans ((normalized_native_width hR aA E K N).trans_lt
      (native_power_cap_below_tower hR aA E n lt xg))
  · rw [Eq] at X ⊢
    unfold blockJBar at X
    rw [if_neg (lt_irrefl _)] at X
    obtain ⟨e,ep,H⟩ := muVal_exists_opow hR aA E
    have Et : e<tower a (n+1) := (Ordinal.right_le_opow e one_lt_omega0).trans_lt (H.symm.trans_lt HM)
    have old (z : O) (zH : z<e) : powerCap R a z<tower a (n+2) :=
      native_power_cap_below_tower hR aA E n (zH.trans Et)
        (((isNormal_opow one_lt_omega0).strictMono zH).trans_eq H.symm)
    let v := nuVal R a (muVal R a)
    have V := (nuVal_mem_nuSet hR a1 aA ai le_rfl).1.2
    have bound : lhVal a<v+tower a (n+2) := by
      rcases Ordinal.zero_or_succ_or_isSuccLimit e with Z|⟨g,Z⟩|L
      · rw [Z,opow_zero] at H
        exact False.elim (one_lt_omega0.not_ge ((omega0_le_muVal hR aA E).trans_eq H))
      · subst e
        rw [Order.succ_eq_add_one] at H
        have J := ((isNormal_opow one_lt_omega0).strictMono (lt_add_one g)).trans_eq H.symm
        obtain ⟨r,Z,T⟩ := successor_power_terminal_residue hR aA E H.symm
        have W := powerWidthIdx_mul hR aA E J
        rw [K,←powerCap] at W
        rw [H.symm] at T
        rw [←W] at T
        change lhVal a=v+powerCap R a g+r at T
        rw [K] at Z
        rw [T,add_assoc]
        exact (add_lt_add_iff_left _).2 (P (old g (Order.lt_succ g)) (Z.trans (base_lt_tower E _)))
      · let w := relativeWallIndex a (a*e)
        have W : w<tower a (n+2) :=
          wall_below_principal E (marked_mul_below_tower E n Et) (tower_below_next (n+2)).le
        obtain ⟨u,U,_,B⟩ := terminal_limit_root_wall hR aA E L H.symm
        rw [U] at B
        have J : w+a=a*(w/a+1) := by
          calc
            _=(a*(w/a)+w%a)+a := congrArg (·+a) (Ordinal.div_add_mod w a).symm
            _=_ := by rw [add_assoc,(principal_of_eps E).add_eq_right (Ordinal.mod_lt w ap.ne'),mul_add_one]
        have Eq : liftChart R a v (w+a)=v+(w+a) := by
          rw [J,←add_zero (a*(w/a+1)),lift_mul_add ap,kappaVal_zero hR,add_zero,K]
          simp only [add_zero]
        have G : lhVal a<v+(w+a) := by
          rw [←Eq]
          apply lt_of_not_ge
          intro F
          have F' := (chart_adjunction hR aA E V).1 F
          change w+a≤lowerChart R a v (lhVal a) at F'
          rw [show v=nuVal R a ((ω:O)^e) from congrArg (nuVal R a) H] at F'
          exact B.not_ge F' 
        exact G.trans ((add_lt_add_iff_left _).2 (P W (base_lt_tower E _)))
    exact (Ordinal.sub_lt_of_le X.1).2 (X.2.trans_lt bound)

#print axioms native_power_cap_below_tower
#print axioms bounded_mu_bounds_raw_native_bar
end
end LogicUnity.CrossRepo.DotWilkenBridgeNativeBarTowerBounds
