import LogicUnity.CrossRepo.DotWilkenBridgeArithmetic
import LogicUnity.CrossRepo.RelativeEdgeStopsMu
import LogicUnity.CrossRepo.DotSecondEpsilonExactMu

namespace LogicUnity.CrossRepo.DotWilkenBridgeRelativeMu
open Ordinal Wilken2021
open scoped Ordinal
open DotAnswerCoreWall (O)
open RnCarlson2016Part1Sec2 (AddIndec)
open RelativeKappaWallRecurrence RelativeWallWitness RelativeRowTwoSkeleton RelativeRowTwoLaws
open RelativeChartHypBounded
open DotRelativeWitnessedRecurrence (RecData)
open RelativeMuFirstLevel (bundle_of_bounded_smallIntervals)
open HeightStopsTerminalCaps (nextEps nextEps_isEps lt_nextEps)
open NativeMuFirstLevel (nextEps_spec)
open DotSecondEpsilonExactMu (finite_relative_nu)

theorem omega_le_relative_mu {τ α : O} (hτ : AddIndec τ) (τα : τ<α)
    (ep : (ω:O)^α=α) (bd : BoundedExceptions τ α) :
    ω ≤ relMuVal τ (relKappa τ α) (relLh τ (relKappa τ α)) := by
  let K := relKappa τ α
  let L := relLh τ K
  let μ := relMuVal τ K L
  have ex := exceptional_of_later_epsilon hτ τα ep
  have S := exceptional_smallIntervals hτ ex (fun _ x _ y=>bd _ (y.trans x.le))
  obtain ⟨_,_,B,_,double⟩ := bundle_of_bounded_smallIntervals hτ τα ep bd S
  have hrec := recData_of_bounded hτ α bd
  have absorb : K + L = L := (hrec.2.2.2.2 α ex.symm).symm
  have trip : K+K+K≤L := by
    rw [add_assoc,←absorb]
    exact add_le_add_right double K
  obtain ⟨p,ind⟩ := relMuVal_addIndecomp hτ.pos B double
  by_contra! lt
  obtain ⟨n,eq⟩ := Ordinal.lt_omega0.1 lt
  obtain hn | hn := Nat.eq_zero_or_pos n
  · exact p.ne' (by rw [eq,hn,Nat.cast_zero])
  by_cases h : n=1
  · have μ1 : μ=1 := by simpa [h] using eq
    have F := finite_relative_nu hτ.pos B 1 (by simpa only [Nat.cast_one] using (show (1:O)≤μ from μ1.ge))
    have J := relLh2_nuVal_succ_eq_self hτ.pos B (show (0:O)<μ from p)
    rw [zero_add] at J
    have top := L_lt_lh2_muVal_add_kappa hτ.pos B
    change L < relLh2 τ (relNuVal τ K L μ) + K at top
    rw [μ1,J] at top
    have E : relNuVal τ K L 1=K+K := by simpa [mul_add_one] using F
    rw [E] at top
    exact top.not_ge trip
  · have one : (1:O)<μ := by
      change (1:O)<relMuVal τ (relKappa τ α) (relLh τ (relKappa τ α))
      rw [eq]
      exact_mod_cast (show 1<n by omega)
    have E := ind 1 one
    rw [eq,← Nat.cast_one,← Nat.cast_add, Nat.cast_inj] at E
    omega

theorem relative_mu_eq_omega_at_nextEps {τ β : O} (p : AddIndec τ) (tb : τ≤β)
    (bd : BoundedExceptions τ (nextEps β)) :
    relMuVal τ (relKappa τ (nextEps β)) (relLh τ (relKappa τ (nextEps β))) = ω := by
  have tb' := tb.trans_lt (lt_nextEps β)
  have e := nextEps_isEps β
  have H : ∀ η < nextEps β, τ * (ω:O)^η=η → η≤β := by
    intro η l x
    have E := (DotRelativeSecondEpsilon.fixed_index_is_later_epsilon p x).2
    exact le_of_not_gt fun z => (nextEps_spec β).2.2 η z l E
  exact (RelativeEdgeStops.mu_le_omega p tb' e bd (lt_nextEps β) H).antisymm
    (omega_le_relative_mu p tb' e bd)

theorem relative_mu_bridge_nextEps {τ β : O} (p : AddIndec τ) (hτ : IsE1 τ)
    (tb : τ≤β) (bW : β < infOp τ) (bd : BoundedExceptions τ (nextEps β)) :
    relMuVal τ (relKappa τ (nextEps β)) (relLh τ (relKappa τ (nextEps β))) =
    muBase τ (nextEps β) :=
  (relative_mu_eq_omega_at_nextEps p tb bd).trans
    (DotWilkenBridgeArithmetic.muBase_nextEps_at_or_above hτ tb bW).symm

#print axioms omega_le_relative_mu
#print axioms relative_mu_bridge_nextEps
end LogicUnity.CrossRepo.DotWilkenBridgeRelativeMu
