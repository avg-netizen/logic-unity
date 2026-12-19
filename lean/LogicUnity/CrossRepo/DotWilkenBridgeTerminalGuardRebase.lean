import LogicUnity.CrossRepo.DotWilkenBridgePowerCapBaseChange
import LogicUnity.CrossRepo.DotWilkenHeightCyclePower

namespace LogicUnity.CrossRepo.DotWilkenBridgeTerminalGuardRebase
open Ordinal Order OriginalProblems.Patterns Wilken2021
open scoped Classical Ordinal
open DotAnswerCoreWall (O A admissible_epsilon)
open RnKappaRecursion RnCarlsonRow2Recurrence DotWilkenHeight
open DotWilkenBridgeRelativeWallAdd DotWilkenBridgePowerCapBaseChange
open DotWilkenBridgeEpsilonHullArithmetic DotWilkenBridgeEpsilonHullOrdinalOps
open DotWilkenBridgeEpsilonHullCharts DotWilkenBridgeEpsilonHullWalls
open HeightStopsTerminalCaps (nextEps nextEps_isEps lt_nextEps)
noncomputable section
set_option maxHeartbeats 1150000

theorem power_cap_below_next {R : Rows} (hR : presents (·≤2) false R)
    {a e : O} (aA : a<A) (E : (ω:O)^a=a) (D : e<nextEps a) (H : (ω:O)^e<muVal R a) :
    powerCap R a e<nextEps a := by
  induction e using Ordinal.limitRecOn with
  | zero =>
    rw [powerCap_below_base hR aA E (admissible_epsilon E).1.pos H,zero_add,mul_one]
    exact lt_nextEps a
  | add_one z IH =>
    have za := (lt_add_one z).trans D
    have zp := ((isNormal_opow one_lt_omega0).strictMono (lt_add_one z)).trans H
    rw [powerCap_succ hR aA E H]
    exact (principal_of_eps (nextEps_isEps a)) (IH za zp) (lt_nextEps a)
  | limit e L _ =>
    have x : a*e<nextEps a := (epsMult₁₉ (nextEps_isEps a)).1 (lt_nextEps a) D
    have Y := RelativeBelowEpsilon.relLh_lt_nextEps (RelativeBelowEpsilonCaps.addIndec_of_eps E)
      (NativeMuFirstLevel.nextEps_spec a) x
    have T := nonterminal_limit_cap_exact hR aA E L H
    let w := relativeWallIndex a (a*e)
    by_cases G : ∃ j,w=a*(j+1)
    · exact (T.1 G).trans_lt Y
    · exact (T.2 G).trans_lt ((principal_of_eps (nextEps_isEps a)) Y (lt_nextEps a))

/-- Any terminal bar with index below the next epsilon can be placed
strictly inside a donor's later successor-power bar. Using the next
power, rather than the same index, avoids identifying a terminal grid
edge with a genuine boundary between two different ν-bars. -/
theorem guard_terminal_bar {R : Rows} (hR : presents (·≤2) false R)
    {a e : O} (aA : a<A) (E : (ω:O)^a=a) (K : kappaVal R a=a)
    (D : e<nextEps a) (H : (ω:O)^e=muVal R a) :
    ∃ z<nextEps a, lhVal a<nuVal R a ((ω:O)^e)+z ∧
      ∀ {b k f : O}, b<A → ∀ (S : Setup a b k), 1<k →
        Linked a b k e f → (ω:O)^(f+1)<muVal R b →
        ∃ z', Linked a b k z z' ∧ z'≤powerCap R b (f+1) := by
  obtain ⟨a1,ai⟩ := admissible_epsilon E
  let v := nuVal R a ((ω:O)^e)
  have V := (nuVal_mem_nuSet hR a1 aA ai H.le).1.2
  rcases Ordinal.zero_or_succ_or_isSuccLimit e with Z|⟨g,Z⟩|L
  · subst e
    rw [opow_zero] at H
    exact False.elim (one_lt_omega0.not_ge ((omega0_le_muVal hR aA E).trans_eq H.symm))
  · subst e
    rw [Order.succ_eq_add_one] at D H
    have G := ((isNormal_opow one_lt_omega0).strictMono (lt_add_one g)).trans_eq H
    have ground : g<nextEps a := (lt_add_one g).trans D
    let z := powerCap R a g+a
    have Za := (principal_of_eps (nextEps_isEps a)) (power_cap_below_next hR aA E ground G) (lt_nextEps a)
    obtain ⟨r,rA,W⟩ := successor_power_terminal_residue hR aA E H
    have PC := powerWidthIdx_mul hR aA E G
    rw [K,←powerCap] at PC
    rw [←PC] at W
    change lhVal a=nuVal R a ((ω:O)^(g+1))+powerCap R a g+r at W
    refine ⟨z,Za,?_,?_⟩
    · rw [K] at rA
      rw [W,←add_assoc]
      exact (add_lt_add_iff_left _).2 rA
    · intro b k f bA S k1 F FH
      rw [Order.succ_eq_add_one] at F
      obtain ⟨u,rfl,U⟩ := linked_succ S k1 F
      have BC := ((isNormal_opow one_lt_omega0).strictMono (lt_add_one (u+1))).trans FH
      have B := ((isNormal_opow one_lt_omega0).strictMono (lt_add_one u)).trans BC
      refine ⟨powerCap R b u+b,linked_add S (linked_power_cap hR aA bA S k1 g u U G B) linked_mark,?_⟩
      rw [powerCap_succ hR bA S.B FH,powerCap_succ hR bA S.B BC]
      exact le_self_add
  · let w := relativeWallIndex a (a*e)
    have aE : a*e<nextEps a := (epsMult₁₉ (nextEps_isEps a)).1 (lt_nextEps a) D
    have Wa := RelativeBelowEpsilon.relLh_lt_nextEps (RelativeBelowEpsilonCaps.addIndec_of_eps E)
      (NativeMuFirstLevel.nextEps_spec a) aE
    have Wa' : w+a<nextEps a := (principal_of_eps (nextEps_isEps a)) Wa (lt_nextEps a)
    refine ⟨w+a,Wa',?_,?_⟩
    · obtain ⟨u,U,_,T⟩ := terminal_limit_root_wall hR aA E L H
      rw [U] at T
      have ap := a1.pos
      have J : w+a=a*(w/a+1) := by
        calc
          w+a=(a*(w/a)+w%a)+a := congrArg (·+a) (Ordinal.div_add_mod w a).symm
          _=a*(w/a+1) := by
            rw [add_assoc,(principal_of_eps E).add_eq_right (Ordinal.mod_lt w ap.ne'),mul_add_one]
      have Eq : liftChart R a v (w+a)=v+(w+a) := by
        rw [J,←add_zero (a*(w/a+1)),lift_mul_add ap,kappaVal_zero hR,add_zero,K]
        simp only [add_zero]
      change lhVal a<v+(w+a)
      rw [←Eq]
      exact lt_of_not_ge (fun l=>T.not_ge ((chart_adjunction hR aA E V).1 l))
    · intro b k f bA S k1 F FH
      have m := linked_limit S k1 F L
      have ft := ((isNormal_opow one_lt_omega0).strictMono (lt_add_one f)).trans FH
      have T := nonterminal_limit_cap_exact hR bA S.B m ft
      let z' := relativeWallIndex b (b*f)+b
      refine ⟨z',linked_add S (linked_wall S (linked_mul_mark S F)) linked_mark,?_⟩
      rw [powerCap_succ hR bA S.B FH]
      by_cases Q : ∃ j, relativeWallIndex b (b*f)=b*(j+1)
      · rw [T.1 Q]
      · rw [T.2 Q]
        exact le_self_add

#print axioms power_cap_below_next
#print axioms guard_terminal_bar
end
end LogicUnity.CrossRepo.DotWilkenBridgeTerminalGuardRebase
