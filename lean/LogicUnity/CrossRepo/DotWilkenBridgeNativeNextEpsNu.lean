import LogicUnity.CrossRepo.DotWilkenBridgePowerStarts
import LogicUnity.CrossRepo.RelativeBelowEpsilonCaps

namespace LogicUnity.CrossRepo.DotWilkenBridgeNativeNextEpsNu
open Ordinal OriginalProblems.Patterns
open scoped Ordinal
open DotAnswerCoreWall (O A admissible_epsilon)
open RnKappaRecursion RnCarlsonRecurrence RnCarlsonRow2Recurrence
open DotWilkenHeight RelativeBelowEpsilon RelativeBelowEpsilonCaps NativeMuFirstLevel
open HeightStopsTerminalCaps (nextEps nextEps_isEps lt_nextEps)
open DotWilkenBridgePowerStarts
noncomputable section
set_option maxHeartbeats 850000

theorem native_nu_stays_below_nextEps {R : Rows} (hR : presents (·≤2) false R)
    {a y : O} (aA : a<A) (E : (ω:O)^a=a) (K : kappaVal R a=a)
    (C : nextEps a≤muVal R a) (Y : y<nextEps a) :
    nuVal R a y<nextEps a := by
  let c := nextEps a
  have D : (ω:O)^c=c := nextEps_isEps a
  have ac : a<c := lt_nextEps a
  have L := eps_isSuccLimit D
  obtain ⟨a1,ai⟩ := admissible_epsilon E
  have ap := zero_lt_one.trans a1
  let j := a*(y+1+1)
  let T := a*(ω:O)^j
  have J : j<c := eps_mul_lt D ac (L.add_one_lt (L.add_one_lt Y))
  have Tc : T<c := eps_mul_lt D ac (eps_opow_lt D J)
  have aT : a≤T := by
    simpa only [mul_one] using mul_le_mul_of_nonneg_left
      (Order.one_le_iff_pos.2 (opow_pos _ omega0_pos)) (zero_le (a:=a))
  have cap : ∀ x≤y, nuWidth R a x≤T := by
    intro x xy
    have xn := (xy.trans_lt Y).trans_le C
    rcases eq_zero_or_pos x with rfl|xp
    · rw [nuWidth,nuVal_succ_eq_lh2_add_kappa hR a1 aA ai xn,
        lh2_nuVal_zero hR a1 aA ai,nuVal_zero hR a1 aA ai,Ordinal.add_sub_cancel,K]
      exact aT
    obtain ⟨z,g,Eq,small⟩ := exists_add_opow_last x xp
    have Gn := small.trans_lt xn
    have gy : g≤y := (right_le_opow _ one_lt_omega0).trans (small.trans xy)
    have gi : a*(g+1)<j := by
      exact mul_lt_mul_of_pos_left ((Order.succ_mono gy).trans_lt (lt_add_one (y+1))) ap
    have r := (native_power_root_sandwich hR aA E Gn).2
    have B := relative_position_lt (addIndec_of_eps E) (nextEps_spec a) J
      (r.trans_lt (Ordinal.lift_lt.2 gi))
    have W := powerWidthIdx_mul hR aA E Gn
    rw [K] at W
    have Q : nuWidth R a ((ω:O)^g)≤T := by
      change powerCap R a g<T at B
      rw [powerCap,W] at B
      exact B.le
    have nz : z+(ω:O)^g<muVal R a := Eq ▸ xn
    rwa [Eq,nuWidth_shift hR aA E (opow_pos _ omega0_pos) nz]
  have S : ∀ t≤y, nuVal R a t≤a+T*t := by
    intro t
    induction t using Ordinal.limitRecOn with
    | zero =>
      intro _
      simp [nuVal_zero hR a1 aA ai,K]
    | add_one t ih =>
      intro ty
      have t0 := (lt_add_one t).trans_le ty
      rw [←nuWidth_endpoint hR aA E (t0.trans (Y.trans_le C)),mul_add_one,←add_assoc]
      exact add_le_add (ih t0.le) (cap _ t0.le)
    | limit t lim ih =>
      intro ty
      rw [nuVal_isLimit_eq_iSup hR a1 aA ai lim (ty.trans (Y.le.trans C))]
      exact Ordinal.iSup_le fun q =>
        (ih _ q.2 (q.2.le.trans ty)).trans ((add_le_add_iff_left _).2 (mul_le_mul_right q.2.le _))
  exact (S _ le_rfl).trans_lt (eps_add_lt D ac (eps_mul_lt D Tc Y))

theorem native_nu_at_admitted_nextEps {R : Rows} (hR : presents (·≤2) false R)
    {a : O} (aA : a<A) (E : (ω:O)^a=a) (K : kappaVal R a=a)
    (C : nextEps a≤muVal R a) :
    nuVal R a (nextEps a)=nextEps a := by
  let c := nextEps a
  have D : (ω:O)^c=c := nextEps_isEps a
  obtain ⟨a1,ai⟩ := admissible_epsilon E
  apply le_antisymm
  · rw [nuVal_isLimit_eq_iSup hR a1 aA ai (eps_isSuccLimit D) C]
    exact Ordinal.iSup_le fun q => (native_nu_stays_below_nextEps hR aA E K C q.2).le
  · have W := nuVal_grid_lower hR aA E C
    rwa [K,NativeMuFirstLevel.mul_absorb E D (lt_nextEps a)] at W

#print axioms native_nu_stays_below_nextEps
#print axioms native_nu_at_admitted_nextEps
end
end LogicUnity.CrossRepo.DotWilkenBridgeNativeNextEpsNu
