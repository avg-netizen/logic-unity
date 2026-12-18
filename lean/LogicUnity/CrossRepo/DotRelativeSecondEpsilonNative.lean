import LogicUnity.CrossRepo.DotRelativeSecondEpsilonTriple
import LogicUnity.CrossRepo.NativeMuFirstLevelFinal

namespace LogicUnity.CrossRepo.DotRelativeSecondEpsilonNative
open Ordinal OriginalProblems.Patterns
open scoped Ordinal
open DotAnswerCoreWall (O A rel1 rel1_refl admissible_epsilon)
open RnKappaRecursion RnCarlsonRow2Recurrence
open RnChainVeblenCube
open DotWilkenHeight RelativeKappaWallRecurrence RelativeBelowEpsilon RelativeMinShift
open DotRelativeSecondEpsilonTriple
open DotRelativeTripleWall
open NativeMuFirstLevel HeightStopsTerminalCaps RelativeBelowEpsilonCaps

/-- Any epsilon with a fixed relative κ is an exact threshold for the
terminal chart's *offset*: below it precisely when the μ exponent is
below it. Earlier-root comparisons are what prevent the terminal cap
from crossing the threshold early. -/
theorem terminal_cap_iff_exp_below_fixed {R : Rows} (hR : presents (·≤2) false R)
    {α η e : O} (aa : α<A) (ep : (ω:O)^α=α)
    (h : (ω:O)^η=muVal R α) (ae : α<e) (ee : (ω:O)^e=e)
    (K : HasRelKappa α e) (fix : relKappa α e=e) :
    terminalCap R α η<e ↔ η<e := by
  let c := terminalCap R α η
  have M : RnKappaIndex.Min1 (rel1 α) e := fix ▸ relKappa_min1 K
  have I := relKappa_relativeIndex K
  rw [fix] at I
  have ap := zero_lt_one.trans (admissible_epsilon ep).1
  obtain ⟨γ,_,ηγ,low,high⟩ := terminal_rank_window hR aa ep h
  constructor
  · intro ce
    by_contra! eη
    have eγ : e≤γ := by
      by_contra! small
      exact ((eps_isSuccLimit ee).add_one_lt small).not_ge (eη.trans ηγ)
    have ri : Ordinal.lift.{1} e≤relativeIndex α (relRoot α c) :=
      (Ordinal.lift_le.2 (eγ.trans (Ordinal.le_mul_right γ ap))).trans low
    have roots := (relRoot_le (rel1_refl α c)).trans_lt ce
    have before := relativeIndex_strict roots (relRoot_minimal ap)
    rw [I] at before
    exact before.not_ge ri
  · intro ηe
    by_contra! ec
    have root : e≤relRoot α c := by
      by_contra! low
      exact no_rel1_across_min1 M low ec (relRoot_reaches α c)
    have rk := relativeIndex_monotone α root
    rw [I] at rk
    exact (high.trans (Ordinal.lift_lt.2
      (eps_mul_lt ee ae ((eps_isSuccLimit ee).add_one_lt ηe)))).not_ge rk

/-- A terminal chart carrying a relative triple must have μ reaching
the **second** epsilon above its base, not merely the first one. -/
theorem mu_ge_second_next_of_relative_triple {R : Rows} (hR : presents (·≤2) false R)
    {α t : O} (aa : α<A) (ep : (ω:O)^α=α) (P : RelativeChainTop α 1 t)
    (cap : liftChart R α (nuVal R α (muVal R α)) t≤lh2 R (nuVal R α (muVal R α))) :
    nextEps (nextEps α)≤muVal R α := by
  let d := nextEps α
  let e := nextEps d
  let v := nuVal R α (muVal R α)
  have H := nextEps_spec α
  have J := nextEps_spec d
  have hρ := addIndec_of_eps ep
  obtain ⟨K,fix⟩ := kappa_at_secondEps hρ H J
  obtain ⟨η,_,eq⟩ := muVal_exists_opow hR aa ep
  obtain ⟨x,y,T⟩ := (chainTop_one_iff hρ.pos).1 P
  have tx : e≤t := (secondEps_le_triple_source hρ H J T).trans (T.1.trans T.2.1).le
  obtain ⟨a1,ai⟩ := admissible_epsilon ep
  have vi := nuVal_mem_nuSet hR a1 aa ai (show muVal R α≤muVal R α from le_rfl)
  have vL := (nuVal_le_lh2_le_lhVal hR a1 aa ai (show muVal R α≤muVal R α from le_rfl)).2.1
  have tcap := (chart_adjunction hR aa ep vi.1.2).1 (cap.trans vL)
  have tcap' : t≤terminalCap R α η := by simpa only [terminalCap,←eq] using tcap
  have big : e≤η := le_of_not_gt fun lt=>
    (((terminal_cap_iff_exp_below_fixed hR aa ep eq.symm (H.1.trans J.1) J.2.1 K fix).2 lt)).not_ge (tx.trans tcap')
  exact (J.2.1.symm.trans_le
    ((Ordinal.isNormal_opow Ordinal.one_lt_omega0).monotone big)).trans_eq eq.symm

theorem native_four_chain_mu_ge_second_next {R : Rows} (hR : presents (·≤2) false R) :
    let α := nativeChainIndex 2
    nextEps (nextEps α)≤muVal R α := by
  let α := nativeChainIndex 2
  let v := nuVal R α (muVal R α)
  have aa := nativeChainIndex_lt_A 2
  obtain ⟨ep,lh,P⟩ := terminal_data_for_native_chain hR 1
  change lh2 R v=lhVal α at lh
  obtain ⟨a1,ai⟩ := admissible_epsilon ep
  have vi := nuVal_mem_nuSet hR a1 aa ai (show muVal R α≤muVal R α from le_rfl)
  have toprow : liftChart R α v (lowerChart R α v (lhVal α))≤lh2 R v := by
    rw [lh]
    exact (chart_adjunction hR aa ep vi.1.2).2 le_rfl
  exact mu_ge_second_next_of_relative_triple hR aa ep P toprow

#print axioms terminal_cap_iff_exp_below_fixed
#print axioms native_four_chain_mu_ge_second_next
end LogicUnity.CrossRepo.DotRelativeSecondEpsilonNative
