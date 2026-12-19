import LogicUnity.CrossRepo.DotWilkenBridgeEpsilonHullOrdinalOps
import LogicUnity.CrossRepo.DotWilkenHeightPowerRecurrence

namespace LogicUnity.CrossRepo.DotWilkenBridgePowerCapBaseChange
open Ordinal Order OriginalProblems.Patterns Wilken2021
open scoped Classical Ordinal
open DotAnswerCoreWall (O A admissible_epsilon rel1)
open RnKappaIndex (IsLh)
open RnKappaRecursion RnCarlsonRow2Recurrence DotWilkenHeight
open RelativeKappaWallRecurrence
open DotWilkenBridgeRelativeWallAdd
open DotWilkenBridgeEpsilonHullArithmetic DotWilkenBridgeEpsilonHullCharts
open DotWilkenBridgeEpsilonHullOrdinalOps DotWilkenBridgeEpsilonHullWalls
noncomputable section
set_option maxHeartbeats 1000000

theorem limit_cut_is_indexed_relative_root {R : Rows} (hR : presents (·≤2) false R)
    {a e : O} (aA : a<A) (E : (ω:O)^a=a) (L : IsSuccLimit e)
    (H : (ω:O)^e≤muVal R a) :
    limitPowerCut R a e=relKappa a (a*e) := by
  have ⟨_,_,C⟩ := limitPowerCut_roots_cofinal hR aA E L H
  have I := limitPowerCut_index hR aA E L H fun g ge=>
    native_power_root_sandwich hR aA E
      (((isNormal_opow one_lt_omega0).strictMono ge).trans_le H)
  exact (relKappa_eq_of_isKappaIndex (isKappaIndex_iff_relativeIndex.2 ⟨C,I⟩)).symm

theorem nonterminal_limit_cap_exact {R : Rows} (hR : presents (·≤2) false R)
    {a e : O} (aA : a<A) (E : (ω:O)^a=a) (L : IsSuccLimit e)
    (H : (ω:O)^e<muVal R a) :
    let w := relativeWallIndex a (a*e)
    ((∃ j, w=a*(j+1)) → powerCap R a e=w) ∧
    ((¬∃ j, w=a*(j+1)) → powerCap R a e=w+a) := by
  have ⟨_,_,C⟩ := limitPowerCut_roots_cofinal hR aA E L H.le
  have a0 := (admissible_epsilon E).1.pos
  have rt : relRoot a (limitPowerCut R a e)=limitPowerCut R a e := by
    apply le_antisymm (DotAnswerCoreWall.rel1_le (relRoot_reaches _ _))
    exact not_lt.mp (fun h=>C _ h (relRoot_reaches _ _))
  obtain ⟨w,_,W,_,S,T⟩ := native_power_limit_cap hR aA E L H
  rw [rt,limit_cut_is_indexed_relative_root hR aA E L H.le] at W
  have Q : relativeWallIndex a (a*e)=w := relLh_eq_of_isLh W
  change ((∃ j, relativeWallIndex a (a*e)=a*(j+1)) → powerCap R a e=relativeWallIndex a (a*e)) ∧
    ((¬∃ j, relativeWallIndex a (a*e)=a*(j+1)) → powerCap R a e=relativeWallIndex a (a*e)+a)
  rw [Q]
  exact ⟨S,T⟩

theorem terminal_limit_root_wall {R : Rows} (hR : presents (·≤2) false R)
    {a e : O} (aA : a<A) (E : (ω:O)^a=a) (L : IsSuccLimit e)
    (H : (ω:O)^e=muVal R a) :
    ∃ w, w=relativeWallIndex a (a*e) ∧
      w≤terminalCap R a e ∧ terminalCap R a e<w+a := by
  have ⟨_,_,C⟩ := limitPowerCut_roots_cofinal hR aA E L H.le
  have rt : relRoot a (limitPowerCut R a e)=limitPowerCut R a e := by
    apply le_antisymm (DotAnswerCoreWall.rel1_le (relRoot_reaches _ _))
    exact not_lt.mp (fun h=>C _ h (relRoot_reaches _ _))
  obtain ⟨w,W,_,lo,hi⟩ := terminal_finite_tail_cut_bounds hR aA E L 0 (by simpa using H)
  rw [limit_cut_is_indexed_relative_root hR aA E L H.le] at W
  have Q : relativeWallIndex a (a*e)=w := relLh_eq_of_isLh W
  exact ⟨w,Q.symm,by simpa using lo,by simpa using hi⟩

/-- The nonterminal power cap is invariant under arbitrary hereditary
marked substitution below the next epsilon, not just fixed ordinal
phases in the polynomial corridor. Both base caps belong to their
actual native bars. -/
theorem linked_power_cap {R : Rows} (hR : presents (·≤2) false R)
    {a b k : O} (aA : a<A) (bA : b<A) (S : Setup a b k) (K1 : 1<k) :
    ∀ x y : O, Linked a b k x y → (ω:O)^x<muVal R a → (ω:O)^y<muVal R b →
      Linked a b k (powerCap R a x) (powerCap R b y) := by
  intro x
  induction x using WellFoundedLT.induction with
  | ind x IH =>
    intro y L X Y
    rcases Ordinal.zero_or_succ_or_isSuccLimit x with Z|⟨z,Z⟩|M
    · subst x
      have Y0 : y=0 := (linked_eq S L (linked_const S.k0)).1 rfl
      subst y
      rw [powerCap_below_base hR aA S.A (S.k0.trans_le S.KA) X,
        powerCap_below_base hR bA S.B (S.k0.trans_le S.KB) Y,zero_add,mul_one,mul_one]
      exact linked_mark
    · subst x
      rw [Order.succ_eq_add_one] at L X
      obtain ⟨u,rfl,U⟩ := linked_succ S K1 L
      rw [Order.succ_eq_add_one,powerCap_succ hR aA S.A X,powerCap_succ hR bA S.B Y]
      have B := (isNormal_opow one_lt_omega0).strictMono (lt_add_one z) |>.trans X
      have C := (isNormal_opow one_lt_omega0).strictMono (lt_add_one u) |>.trans Y
      exact linked_add S (IH z (Order.lt_succ z) u U B C) linked_mark
    · have N := linked_limit S K1 L M
      have W := linked_wall S (linked_mul_mark S L)
      have G := nonterminal_limit_cap_exact hR aA S.A M X
      have T := nonterminal_limit_cap_exact hR bA S.B N Y
      have a0 := (admissible_epsilon S.A).1.pos
      have V : 0<relativeWallIndex a (a*x) := by
        have P : 0<a*x := mul_pos a0 M.bot_lt
        obtain ⟨F,B⟩ := RelativeBelowEpsilon.has_below_nextEps (RelativeBelowEpsilonCaps.addIndec_of_eps S.A)
          (NativeMuFirstLevel.nextEps_spec a) ((linked_lt_next S (linked_mul_mark S L)).1)
        exact (P.trans_le (le_relKappa F)).trans_le (relKappa_le_relLh a0 B)
      have Q := linked_successor_grid S W V
      by_cases H : ∃ j, relativeWallIndex a (a*x)=a*(j+1)
      · rw [G.1 H,T.1 (Q.1 H)]
        exact W
      · rw [G.2 H,T.2 (fun C=>H (Q.2 C))]
        exact linked_add S W linked_mark

#print axioms limit_cut_is_indexed_relative_root
#print axioms nonterminal_limit_cap_exact
#print axioms terminal_limit_root_wall
#print axioms linked_power_cap
end
end LogicUnity.CrossRepo.DotWilkenBridgePowerCapBaseChange
