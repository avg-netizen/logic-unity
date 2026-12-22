import LogicUnity.CrossRepo.DotWilkenDegreeExhaustFirst
import LogicUnity.CrossRepo.DotWilkenDegreeExhaustDigits

namespace LogicUnity.CrossRepo.DotWilkenShiftedDegreeAligned
open Ordinal Order OriginalProblems.Patterns Wilken2021
open scoped Ordinal Classical
open DotAnswerCoreWall (O A rel1)
open DotWilkenHeight RnKappaRecursion RnCarlsonRow2Recurrence
open DotWilkenFiniteDegreeGrid DotWilkenPolynomialGrid DotWilkenPolynomialSpan
open DotWilkenDegreeExhaustDigits DotWilkenMixedLeadingTail DotWilkenMixedLeadingWidth
open DotWilkenBridgePowerCapBaseChange DotWilkenBridgeRelativeWallAdd
open DotWilkenBridgeRankedCapRaw (ReachWall)
open DotWilkenBridgeEpsilonHullOrdinalOps
open DotWilkenCubeOuterTail (tailGrid tailExp)
open DotWilkenAckermannEndpointRaw (ackExp pre_ack_grid_wall_bound)
open DotWilkenQuinaryVertexRead (factor_two)
open DotWilkenBridgeDiagonalCapRaw (diagonalExp)
open HeightStopsTerminalCaps (nextEps nextEps_isEps lt_nextEps)
noncomputable section
set_option maxHeartbeats 9000000

open DotWilkenDegreeExhaustCaps
theorem finite_cell_every_high_aligned {a e : O} (E : IsEps a) {N : ℕ}
    (L : ackExp a ≤ e) (U : e < degreeFactor a (N+1)) : ∃ T : FiniteCell a e N,a∣T.p := by
  obtain ⟨w,r,R,OK,_,_,X⟩ := degree_digits E N U
  let p := polysum a 0 w
  have A := (one_lt_of_eps E).pos
  have PA : p ≤ e := le_self_add.trans_eq X.symm
  have W : a < ackExp a := (mul_one a).symm.trans_lt
    ((isNormal_mul_right A).strictMono (one_lt_of_eps E))
  have AP : IsPrincipal (·+·) (ackExp a) := by
    rw [←factor_two E,degreeFactor]; exact isPrincipal_add_omega0_opow _
  have PL : ackExp a ≤ p := le_of_not_gt fun P=>
    (show p+r < ackExp a from AP P (R.trans W)).not_ge (L.trans_eq X)
  obtain ⟨n,c,NP,NB,CP,CA,J⟩ := last_positive_of_nonzero E OK ((A.trans W).trans_le PL)
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero NP.ne'
  exact ⟨⟨p,r,m,logend c,X,PL,PA.trans_lt (U.trans (degree_factor_lt_next E _)),
    polynomial_base_is_limit E PL 0 (polysum_dvd E w OK),
    (logend_le_self c).trans_lt CA,R,NB,J⟩,polysum_dvd E w OK⟩


theorem finite_cell_width_le_aligned {a e G : O} (E : IsEps a) {N : ℕ}
    (T : FiniteCell a e N) (Pa : a∣T.p) (GA : a∣G) (U : e < G) :
    widthIndex T.p T.m T.ρ T.r+1 < G := by
  have ap := (one_lt_of_eps E).pos
  have B : T.p < G := (le_self_add.trans_eq T.exp_eq.symm).trans_lt U
  obtain ⟨i,I⟩ := Pa
  obtain ⟨j,J⟩ := GA
  have K : i < j := (mul_lt_mul_iff_right₀ ap).1 (I.symm.trans_lt (B.trans_eq J))
  have C : T.p+a ≤ G := by
    rw [I,J,←mul_add_one]
    exact mul_le_mul_right (add_one_le_of_lt K) a
  let d : O := if T.r < ω then (T.m:O)+(if 0 < T.ρ then 1 else 0) else 0
  have D : d < a := by
    have M : ((T.m:O)+1) < a :=
      ((natCast_lt_omega0 (T.m+1)).trans_le (omega0_le_of_opow_self E)).trans_eq' (Nat.cast_succ T.m).symm
    unfold d
    split
    · split
      · exact M
      · rw [add_zero]; exact (lt_add_one (T.m:O)).trans M
    · exact ap
  have L := NativeMuFirstLevel.eps_limit E ap
  calc
    _ = T.p+(d+T.r+1) := by simp only [widthIndex,d,add_assoc]
    _ < T.p+a := (add_lt_add_iff_left _).2 (L.add_one_lt ((principal_of_eps E) D T.pos_tail_lt))
    _ ≤ _ := C

#print axioms finite_cell_every_high_aligned
#print axioms finite_cell_width_le_aligned
end
end LogicUnity.CrossRepo.DotWilkenShiftedDegreeAligned
