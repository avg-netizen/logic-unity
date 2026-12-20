import LogicUnity.CrossRepo.WilkenIntervalForcedWall

/-!
# Sharp first phase at every proper Γ index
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

variable {R : Rows} (hR : presents (· ≤ 2) false R) {i a η t : O}
include hR

theorem gamma_phase (i : O) (s : Ordinal.gamma i ≤ nativeChainIndex 1) :
    Phase R (Ordinal.gamma i) 1 := by
  have E := gamma_epsilon i
  refine ⟨s,E,one_pos,(admissible_epsilon E).1,?_⟩
  rw [phase,opow_one]
  exact gamma_admits_first_omega_phase hR (s.trans_lt (nativeChainIndex_lt_A 1))

theorem Phase.basic_result {f : O → O} (N : IsNormal f) (D : Phase R (f t) η)
    (l : t < f t) (G : ∀ z < f t, Realized R z)
    (L : crest R (f t) η + lhVal (logend t) ≤ lhVal (f t))
    {F : Shape} (H : Forces R f F) (A : Portable R F)
    (p : F (nuVal R (f t) (phase (f t) η)) (crest R (f t) η)) :
    Realized R (f t) ∧ muVal R (f t) = phase (f t) η ∧
    lhVal (f t) = crest R (f t) η + lhVal (logend t) := by
  obtain ⟨u,d,r⟩ := D.root hR
  have k := D.k hR
  have cp := D.ap.trans_le (k.ge.trans u)
  have j := (logend_le_self _).trans_lt l
  have m : f t ≤ kappaVal R (f t) * (f t + η) :=
    k.ge.trans (Ordinal.le_mul_left _ (D.pos.trans_le le_add_self))
  have Z := forced_wall hR N rfl l D.eps D.answer k G cp d r
    ((add_le_add_iff_left _).2 m) (D.translate hR j) L H A p
  exact ⟨Z.1,D.exact hR (lhVal_lt_kappaVal_of_lt hR j D.answer) Z.2,Z.2⟩

theorem gamma_result (s : Ordinal.gamma i ≤ nativeChainIndex 1) (l : i < Ordinal.gamma i)
    (G : ∀ z < Ordinal.gamma i, Realized R z) :
    let a := Ordinal.gamma i
    Realized R a ∧ muVal R a = a*ω ∧
    lhVal a = nuVal R a (a*ω) + a*(a+1) + lhVal (logend i) := by
  dsimp only
  have D := gamma_phase hR i s
  have L := normal_phase_lower hR isNormal_gamma (fun b _ => gamma_phase hR b) D l
  have U := gamma_admits_first_omega_phase hR D.answer
  have g : Ordinal.gamma i < Ordinal.gamma i * ω := by
    simpa only [mul_one] using mul_lt_mul_of_pos_left one_lt_omega0 D.ap
  have V : triple R (nuVal R (Ordinal.gamma i) (phase (Ordinal.gamma i) 1))
      (crest R (Ordinal.gamma i) 1) := by
    rw [crest,phase,opow_one]
    exact marked_crest hR D.eps D.answer (g.trans_le U)
  have J := D.basic_result hR isNormal_gamma l G L (triple_forces hR) (portable_triple hR) V
  simpa only [crest,phase,opow_one,D.k hR] using J

#print axioms gamma_phase
#print axioms Phase.basic_result
#print axioms gamma_result

end
end LogicUnity.CrossRepo.WilkenInterval
