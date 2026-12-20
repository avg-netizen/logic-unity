import LogicUnity.CrossRepo.WilkenIntervalDegree
import LogicUnity.CrossRepo.WilkenIntervalComplete
import LogicUnity.CrossRepo.WilkenBridgeVeblenZeroWalls

/-!
# Complete closed-interval comparison through φ(ω,0)
-/

namespace LogicUnity.CrossRepo.WilkenInterval

open Ordinal Order OriginalProblems.Patterns Wilken2021 Proofs.N27 Proofs.N61
open scoped Classical Ordinal
open DotAnswerCoreWall (O A admissible_epsilon native_kappa_gt_one)
open RnKappaRecursion RnCarlsonRecurrence RnCarlsonRow2Recurrence RnCarlsonIncompressible
open RnKappaIndex (laws Min1)
open DotWilkenHeight
open Wilken2021W98RecursiveEmptyScopeKappa (fixedOps trackingPair)
open WilkenBridgeAllEpsBelowGamma0Walls (all_eps_below_gamma0_bridge)
open WilkenLocation (ExactWall Agreement)

noncomputable section

open LogicUnity.CrossRepo.RnDepthTwo (Ex Ex.lt Ex.le Ex.comp Ex.guard Ex.reflect Ex.lift
  rowOne_of_rowTwo opow_succ_dvd_of_cofinal opow_dvd_of_forall_lt lt_add_cases)
open RnVeblenOmega (ForkPos ForkPos.lt ForkPos.rowTwo ForkPos.ex rowOne_refl
  opow_veblen_of_pos isSuccLimit_veblen_of_pos succ_lt_veblen_of_pos
  iterate_veblen_lt veblen_succ_split veblen_add_one_zero_eq_iSup)
open DotWilkenBridgeFiniteVeblenUpper (forkBase native_mu_lt_power_below_forkBase)
open WilkenBridgeNestedForkGapMu (Ex.and forkPos_at_exact_power_block_explicit forkPos_shift)

set_option maxHeartbeats 750000
open DotWilkenBridgeVeblenLower (native_mu_ge_veblen_below_A)
open DotWilkenBridgePowerStarts (nuVal_power_exact_of_small)
open HeightThetaGammaZero (veblen_lt_gamma0_of_lt omega0_lt_gamma0_local isSuccLimit_gamma0_local)
open WilkenBridgeFiniteVeblenNativeWalls (GapMuBound)
open private veblen_isEps_nat opow_nat_lt_veblen from LogicUnity.CrossRepo.WilkenBridgeFiniteVeblenNativeWalls
open Alexander313.Carlson (coreBound)
open DotWilkenBridgeFirstBandTails (opow_dvd_opow_of_le cofinal_opow_dvd)
open DotWilkenBridgePowerTerminal (powerTail terminal_wall_power_bounds)
open DotWilkenBridgePowerCopy (power_tail_succ_of_cofinal_copy)
open private dvd_pos_le lhVal_succ_eq opow_logend_dvd from LogicUnity.CrossRepo.WilkenBridgeFiniteVeblenNativeWalls
open DotWilkenBridgeBelowGamma (last_veblen_level_of_eps_below_gamma wilken_mu_at_shifted_veblen)
open HeightThetaGammaZero (veblenShift)
open DotWilkenBridgeBelowGamma (exists_veblenShift_of_not_fixed)
open HeightThetaGammaZero (veblenShift_zero veblenShift_add_one veblenShift_strictMono
  veblenShift_lt_of_isSuccLimit lt_veblen_veblenShift le_veblenShift isVeblenFixAddNat)
open WilkenBridgeAllEpsBelowGamma0Walls (shifted_veblen_repaired_global_wall_exact)
open WilkenBridgeTransfiniteVeblenZeroWalls (lastExp lastExp_add_one)
open WilkenBridgeFiniteVeblenBands (wilken_lambda_at_shifted_veblen)

open WilkenBridgeVeblenZeroWalls (limit_veblen_zero_full_repaired_comparison)
open WilkenBridgeNonEpsWallReduction (all_walls_below_gamma0_iff_limit_eps)

variable {R : Rows} (hR : presents (· ≤ 2) false R)

theorem finite_total (n : ℕ) {t : O} (l : t < veblen ((n+1:ℕ) : O) t)
    (g : veblen ((n+1:ℕ) : O) t < Γ₀) :
    let m : O := ((n+1:ℕ) : O)
    let a := veblen m t
    (trackingPair [] a).total =
      a * (ω : O)^m + a * m + (trackingPair [] (logend t)).total := by
  have P : (0 : O) < ((n+1:ℕ) : O) := by exact_mod_cast Nat.succ_pos n
  have J := total_proper P ((natCast_lt_omega0 _).trans omega0_lt_gamma0_local) l g
  have H : (trackingPair [] (0 : O)).total = 0 := by
    have B := WilkenLocation.zero_wall
    unfold ExactWall at B
    rw [lhVal_zero] at B
    exact B.symm
  have Z : lastExp ((n+1:ℕ) : O) = 0 := lastExp_add_one _
  dsimp only at J
  rw [Z,H,add_zero] at J
  exact J

include hR

theorem Earlier.wall_iff {n : ℕ} {t : O} (D : Earlier R n t) :
    ExactWall (veblen ((n+1:ℕ) : O) t) ↔ ExactWall (logend t) := by
  unfold ExactWall
  rw [(D.result hR).2,finite_total n D.proper D.small,add_right_inj]

theorem walls_below {x : O} (h : x < firstLimit) :
    kappaVal R x = fixedOps.kappa [] x ∧ ExactWall x := by
  induction x using Ordinal.lt_wf.induction with
  | h x ih =>
    refine (all_walls_below_gamma0_iff_limit_eps hR
      (Order.add_one_le_of_lt (h.trans firstLimit_small))).2
      (fun a A ep _ => ?_) x (lt_add_one x)
    have ax := Order.lt_add_one_iff.1 A
    have L := ax.trans_lt h
    obtain ⟨n,t,g,rfl,_⟩ := finite_description L ep
    have D : Earlier R n t :=
      ⟨g,L.trans firstLimit_small,fun _ i => realized_below hR (i.trans L)⟩
    have J := (logend_le_self t).trans_lt (g.trans_le ax)
    exact (D.wall_iff hR).2 (ih _ J (J.trans h)).2

/-- Includes the first limit level and all ordinals in the gaps. -/
theorem through_first_limit : CompleteThrough R (veblen ω 0) := by
  intro x h
  rcases h.eq_or_lt with rfl|l
  · obtain ⟨K,M,N,W,_⟩ := limit_veblen_zero_full_repaired_comparison hR
    exact ⟨K,W,fun _ => ⟨K,M,N,W⟩⟩
  have D := walls_below hR l
  refine ⟨D.1,D.2,fun ep => ?_⟩
  obtain ⟨K,M,N⟩ := comparison_below hR l ep
  exact ⟨K,M,N,D.2⟩

#print axioms finite_total
#print axioms Earlier.wall_iff
#print axioms walls_below
#print axioms through_first_limit

end
end LogicUnity.CrossRepo.WilkenInterval
