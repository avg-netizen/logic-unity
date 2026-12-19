import LogicUnity.CrossRepo.DotWilkenBridgeTerminalGuardRebase
import LogicUnity.CrossRepo.DotWilkenBridgeFullCommonNu

namespace LogicUnity.CrossRepo.DotWilkenBridgeAllNonterminalWidths
open Ordinal Order OriginalProblems.Patterns Wilken2021
open scoped Classical Ordinal
open DotAnswerCoreWall (O A admissible_epsilon)
open RnKappaRecursion RnCarlsonRow2Recurrence DotWilkenHeight
open DotWilkenBridgePowerCapBaseChange DotWilkenBridgeTerminalGuardRebase
open DotWilkenBridgeEpsilonHullArithmetic DotWilkenBridgeEpsilonHullOrdinalOps
open HeightStopsTerminalCaps (nextEps)
noncomputable section
set_option maxHeartbeats 900000

theorem normalized_native_width {R : Rows} (hR : presents (·≤2) false R) {a g : O}
    (aA : a<A) (E : (ω:O)^a=a) (K : kappaVal R a=a) (H : g<muVal R a) :
    nuWidth R a g=powerCap R a (logend g) := by
  obtain ⟨a1,ai⟩ := admissible_epsilon E
  rcases eq_zero_or_pos g with rfl|gp
  · have w0 : nuWidth R a 0=a := by
      rw [nuWidth,nuVal_succ_eq_lh2_add_kappa hR a1 aA ai H,
        lh2_nuVal_zero hR a1 aA ai,nuVal_zero hR a1 aA ai,Ordinal.add_sub_cancel,K]
    have nt : (ω:O)^(0:O)<muVal R a := by
      rw [opow_zero]; exact one_lt_omega0.trans_le (omega0_le_muVal hR aA E)
    rw [w0,show logend (0:O)=0 by simp [logend],powerCap_below_base hR aA E a1.pos nt,
      zero_add,mul_one]
  · have P : (ω:O)^logend g≤g := (opow_logend gp.ne').trans_le (tEnd_le gp.ne')
    have Q := powerWidthIdx_mul hR aA E (P.trans_lt H)
    rw [K] at Q
    rw [powerCap,Q]
    let z := (lastSplit g).1
    have D := lastSplit_spec gp.ne'
    have T : (ω:O)^logend g=(lastSplit g).2 := opow_logend gp.ne'
    have F : z+(ω:O)^logend g=g := (congrArg (z+·) T).trans D.1.symm
    calc
      nuWidth R a g = nuWidth R a (z+(ω:O)^logend g) := congrArg _ F.symm
      _ = _ := nuWidth_shift hR aA E (opow_pos _ omega0_pos) (F.symm ▸ H)

theorem linked_logend {a b k x y : O} (S : Setup a b k) (L : Linked a b k x y) :
    Linked a b k (logend x) (logend y) := by
  rcases eq_zero_or_pos x with rfl|X
  · have Y := (linked_eq S L (linked_const S.k0)).1 rfl
    rw [Y,show logend (0:O)=0 by simp [logend]]
    exact linked_const S.k0
  · have Y : 0<y := (linked_compare S (linked_const S.k0) L).1 X
    have T := linked_tEnd S L X
    have P : 0<tEnd x := (opow_pos (logend x) omega0_pos).trans_eq (opow_logend X.ne')
    have G := linked_log S T P
    rw [←show (ω:O)^logend x=tEnd x from opow_logend X.ne',
    ←show (ω:O)^logend y=tEnd y from opow_logend Y.ne',log_opow one_lt_omega0,log_opow one_lt_omega0] at G
    exact G

theorem linked_native_width {R : Rows} (hR : presents (·≤2) false R)
    {a b k x y : O} (aA : a<A) (bA : b<A) (S : Setup a b k) (K1 : 1<k)
    (Ka : kappaVal R a=a) (Kb : kappaVal R b=b)
    (L : Linked a b k x y) (X : x<muVal R a) (Y : y<muVal R b) :
    Linked a b k (nuWidth R a x) (nuWidth R b y) := by
  rw [normalized_native_width hR aA S.A Ka X,normalized_native_width hR bA S.B Kb Y]
  have ux : (ω:O)^logend x<muVal R a := by
    rcases eq_zero_or_pos x with rfl|P
    · rw [show logend (0:O)=0 by simp [logend],opow_zero]
      exact one_lt_omega0.trans_le (omega0_le_muVal hR aA S.A)
    · exact ((opow_logend P.ne').trans_le (tEnd_le P.ne')).trans_lt X
  have uy : (ω:O)^logend y<muVal R b := by
    rcases eq_zero_or_pos y with rfl|P
    · rw [show logend (0:O)=0 by simp [logend],opow_zero]
      exact one_lt_omega0.trans_le (omega0_le_muVal hR bA S.B)
    · exact ((opow_logend P.ne').trans_le (tEnd_le P.ne')).trans_lt Y
  exact linked_power_cap hR aA bA S K1 _ _ (linked_logend S L) ux uy

theorem nonterminal_width_lt_next {R : Rows} (hR : presents (·≤2) false R)
    {a x : O} (aA : a<A) (A : (ω:O)^a=a) (Ka : kappaVal R a=a)
    (X : x<muVal R a) (B : x<nextEps a) : nuWidth R a x<nextEps a := by
  rw [normalized_native_width hR aA A Ka X]
  rcases eq_zero_or_pos x with rfl|P
  · rw [show logend (0:O)=0 by simp [logend]]
    have Q := one_lt_omega0.trans_le (omega0_le_muVal hR aA A)
    rw [powerCap_below_base hR aA A (admissible_epsilon A).1.pos (by simpa using Q),zero_add,mul_one]
    exact HeightStopsTerminalCaps.lt_nextEps a
  · have E := (opow_logend P.ne').trans_le (tEnd_le P.ne')
    exact power_cap_below_next hR aA A (((Ordinal.right_le_opow _ one_lt_omega0).trans E).trans_lt B)
      (E.trans_lt X)

#print axioms linked_native_width
#print axioms nonterminal_width_lt_next
end
end LogicUnity.CrossRepo.DotWilkenBridgeAllNonterminalWidths
