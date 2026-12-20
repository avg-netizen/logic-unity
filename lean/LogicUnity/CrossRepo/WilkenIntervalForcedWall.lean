import LogicUnity.CrossRepo.WilkenIntervalNormal
import LogicUnity.CrossRepo.WilkenIntervalPhaseDvd

/-!
# Exact native walls from one configuration at the root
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
  rowOne_of_rowTwo lt_add_cases)
open RnVeblenOmega (rowOne_refl)
open WilkenBridgeNestedForkGapMu (Ex.and)
open HeightThetaGammaZero (veblen_lt_gamma0_of_lt omega0_lt_gamma0_local isSuccLimit_gamma0_local
  lt_veblen_zero_of_lt_gamma0)
open WilkenBridgeTransfiniteVeblenZeroWalls (lastExp lastExp_le_self lastExp_zero)

set_option maxHeartbeats 900000
open HeightStopsTernaryVeblen (kappa_fixed_of_eps_le_nativeChainIndex_one)
open DotWilkenBridgeGammaRooms (gamma_epsilon gamma_admits_first_omega_phase)
open DotWilkenBridgeHigherPhaseBar (phase)
open DotWilkenBridgeArbitraryPhaseRooms (crest Room wall_of_room room_of_wall
  higher_room_succ_of_cofinal zero_room phase_crest_gate_exact)
open DotWilkenBridgeFirstBandTails (opow_dvd_opow_of_le cofinal_opow_dvd)
open WilkenBridgeFirstBandNativeWalls (opow_logend_dvd)
open private dvd_pos_le lhVal_succ_eq from LogicUnity.CrossRepo.WilkenBridgeFiniteVeblenNativeWalls

variable {R : Rows} (hR : presents (· ≤ 2) false R) {a η c b t r : O}
include hR

/-- It suffices to exhibit one forcing configuration inside the wall.
The first argument can be anywhere below A where κ is fixed. -/
theorem forced_wall {f : O → O} (N : IsNormal f) (e : a = f t) (l : t < a)
    (E : IsEps a) (U : a < A) (K : kappaVal R a = a)
    (G : ∀ z < a, Realized R z)
    (cp : 0 < c) (d : kappaVal R a ∣ c) (R1 : R 1 c (lhVal a)) (I : c+a ≤ b)
    (J : Shift R b (lhVal (logend t))) (L : b + lhVal (logend t) ≤ lhVal a)
    {F : Shape} (H : Forces R f F) (A : Portable R F) (p : F c b) :
    Realized R a ∧ lhVal a = b + lhVal (logend t) := by
  subst a
  rcases (zero_le : 0 ≤ t).eq_or_lt with X|h
  · subst t
    rw [logend_zero,lhVal_zero,add_zero] at L ⊢
    have B := H.act hR N (flat R)
    have C := (laws hR).between R1 (H.bound p) L
    exact tight_fixed hR U K E B (H.portable (flat R) A (portable_flat R))
      ⟨c,cp,⟨b,p,le_rfl⟩,C⟩ L
  let s := (lastSplit t).1
  let z := logend t
  have Y : t = s + (ω : O)^z := by
    rw [show z = logend t from rfl,opow_logend h.ne']
    exact (lastSplit_spec h.ne').1
  have sa : f s < f t := N.strictMono
    ((lt_add_of_pos_right _ (opow_pos _ omega0_pos)).trans_eq Y.symm)
  rw [K] at d
  obtain ⟨m,g⟩ := d
  obtain ⟨P,T,B,u,i⟩ := (G _ sa).inside_fixed hR U K E sa m
  rw [← g] at u
  have D := ((add_lt_add_iff_left c).2 i).trans_le I
  have za := (logend_le_self t).trans_lt l
  obtain ⟨Q,S,X,q⟩ := G _ za
  have V := X q J
  rw [add_zero] at V
  have W := H.bootstrap hR N T S
  rw [← Y] at W
  have C := (laws hR).between R1 ((H.bound p).trans le_self_add) L
  exact tight_fixed hR U K E W ((H.attach T).portable S (portable_attach A B) X)
    ⟨c,cp,⟨b,⟨p,_,u,D⟩,V⟩,C⟩ L

theorem Phase.exact (D : Phase R a η) (s : r < kappaVal R a)
    (w : lhVal a = crest R a η + r) : muVal R a = phase a η := by
  rcases D.adm.eq_or_lt with m|m
  · exact m.symm
  have U := (add_lt_add_iff_left (crest R a η)).2 s
  rw [phase_crest_gate_exact hR D.answer D.eps D.small m,← w] at U
  obtain ⟨p,i⟩ := admissible_epsilon D.eps
  exact (U.not_ge (nuVal_mem_nuSet hR p D.answer i (Order.add_one_le_of_lt m)).1.2).elim

#print axioms forced_wall
#print axioms Phase.exact

end
end LogicUnity.CrossRepo.WilkenInterval
