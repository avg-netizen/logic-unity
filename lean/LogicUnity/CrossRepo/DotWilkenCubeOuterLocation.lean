import LogicUnity.CrossRepo.DotWilkenCubeOuterForward
import LogicUnity.CrossRepo.DotWilkenCubeOuterArithmetic

/-! Global readback at every positive quaternary outer coefficient. -/
namespace LogicUnity.CrossRepo.DotWilkenCubeOuterLocation
open Ordinal Order OriginalProblems.Patterns Wilken2021
open scoped Ordinal Classical
open DotAnswerCoreWall (O A)
open DotWilkenHeight RnKappaRecursion RnCarlsonRow2Recurrence
open AnswerCoreFirstChainThreshold
open FiniteArityVeblen (Sec sec_zero)
open LogicUnity.Lanes.AstraA6 (mem_range_finiteVeblen_leading leadingCoordinates finiteVeblen)
open DotWilkenCubeOuterRaw DotWilkenCubeOuterRoom DotWilkenCubeOuterClosed
open DotWilkenCubeOuterForward DotWilkenCubeOuterArithmetic
open DotWilkenQuaternaryCubeArithmetic (cubeFamily cube_family_normal cube_family_eps)
open DotWilkenQuaternaryIntervalRepair (cubeMode cubePhase)
open DotWilkenCubeInnerGeometry (CInnerHost)
open DotWilkenCubeInnerComplete (cinner_host_iff_range cubePhase_fun)
open WilkenLocation (modeExp modeExp_lt)
open DotWilkenAckermannEndpointRaw (ackExp)
open DotWilkenPostLimitVertexForward (veblen_mode_next)
noncomputable section
set_option maxHeartbeats 5000000

theorem qOuterTower_zero : qOuterTower 0=cubeFamily :=
  sec_zero 1 cube_family_normal (one_lt_of_eps (cube_family_eps 0)).pos

theorem qOuterTower_succ (c : O) :
    qOuterTower (c+1)=deriv (fun δ=>veblenWith (qOuterTower c) δ 0) :=
  RnSmallVeblenOrdinal.sec_succ_eq 0 cube_family_normal (one_lt_of_eps (cube_family_eps 0)).pos c

theorem qOuterTower_outer_pos (c : O) : 0<qOuterTower c 0 := qOuterTower_pos c

theorem q_outerHost_down {R : Rows} {a c d : O} (H : QOuterHost c R a)
    (P : 0<d) (D : d≤c) : QOuterHost d R a := by
  obtain ⟨CP,CA,AH,E,Q⟩ := H
  exact ⟨P,D.trans_lt CA,AH,E,((isNormal_opow one_lt_omega0).monotone
    ((add_le_add_iff_left _).2 (mul_le_mul_right D a))).trans Q⟩

theorem q_outer_modes_below_successor {R : Rows} (hR : presents (·≤2) false R)
    {a c : O} (H : QOuterHost (c+1) R a)
    (Arith : ∀ δ<a,QArbHost c R δ a→a∈Set.range (veblenWith (qOuterTower c) δ)) :
    a∈Set.range (qOuterTower (c+1)) := by
  obtain ⟨CP,CA,AH,E,Q⟩ := H
  have C := (lt_add_one c).trans CA
  have F (δ : O) (D : δ<a) : a∈Set.range (veblenWith (qOuterTower c) δ) := by
    rcases eq_zero_or_pos c with rfl|P
    · rw [qOuterTower_zero,←cubePhase_fun]
      apply (cinner_host_iff_range hR AH D).1
      refine ⟨D,AH,E,?_⟩
      have L : ackExp a+modeExp δ≤outerExp a (0+1) := by
        rw [outerExp,zero_add,mul_one]
        exact (add_le_add_iff_left _).2 (modeExp_lt E D).le
      exact ((isNormal_opow one_lt_omega0).monotone L).trans Q
    · apply Arith δ D
      refine ⟨P,C,D,AH,E,?_⟩
      have X : qArbExp c a δ≤outerExp a (c+1) := by
        simp only [qArbExp,outerExp,mul_add_one,add_assoc]
        exact (add_le_add_iff_left _).2 ((add_le_add_iff_left _).2 (qAdmOffset_lt E D).le)
      exact ((isNormal_opow one_lt_omega0).monotone X).trans Q
  have M : a∈Set.range (veblenWith (qOuterTower c) a) := by
    apply (mem_range_veblenWith (qOuterTower_normal c) (one_lt_of_eps E).pos.ne').2
    intro δ D
    have J := (NativeMuFirstLevel.eps_limit E (one_lt_of_eps E).pos).add_one_lt D
    exact (veblen_mode_next (qOuterTower_normal c) δ a).1 (F (δ+1) J)
  obtain ⟨i,I⟩ := M
  have N := isNormal_veblenWith_zero (qOuterTower_normal c) (qOuterTower_pos c)
  have P := (((isNormal_veblenWith (qOuterTower_normal c) a).monotone zero_le).trans_eq I).antisymm
    (N.strictMono.id_le a)
  rw [qOuterTower_succ]
  exact (mem_range_deriv N).2 P

theorem q_outer_readback {R : Rows} (hR : presents (·≤2) false R) :
    ∀ c a : O,QOuterHost c R a→a∈Set.range (qOuterTower c) := by
  intro c
  induction c using Ordinal.lt_wf.induction with
  | h c IH =>
    intro a H
    rcases Ordinal.zero_or_succ_or_isSuccLimit c with rfl|⟨d,rfl⟩|L
    · exact (lt_irrefl _ H.1).elim
    · rw [Order.succ_eq_add_one] at H ⊢
      apply q_outer_modes_below_successor hR H
      intro δ D J
      apply q_outer_arithmetic_forward hR (nativeChainIndex_lt_A 1) (qOuterTower_normal d)
        ?_ δ a J.2.2.2.1 J
      intro b B U
      exact IH d (lt_add_one d) b ((q_arb_base_iff hR).1 U)
    · rw [qOuterTower,Sec,mem_range_finiteVeblen_leading 0 cube_family_normal
        (one_lt_of_eps (cube_family_eps 0)).pos L.pos.ne']
      intro d D
      have T : a∈Set.range (qOuterTower (d+1)) :=
        IH (d+1) (L.add_one_lt D) a (q_outerHost_down H (lt_add_one d).bot_lt (L.add_one_lt D).le)
      rw [qOuterTower_succ,mem_range_deriv (isNormal_veblenWith_zero (qOuterTower_normal d) (qOuterTower_pos d))] at T
      simpa [qOuterTower,Sec,leadingCoordinates,finiteVeblen] using T

theorem q_outer_tower_iff {R : Rows} (hR : presents (·≤2) false R)
    {a c : O} (H : a≤nativeChainIndex 1) (CP : 0<c) (C : c<a) :
    QOuterHost c R a ↔ a∈Set.range (qOuterTower c) := by
  refine ⟨q_outer_readback hR c a,?_⟩
  rintro ⟨i,rfl⟩
  apply (q_arb_base_iff hR).1
  have P : qOuterPlane c 0 i=qOuterTower c i := by rw [qOuterPlane_fun,veblenWith_zero]
  rw [←P]
  exact q_outer_admitted hR CP (P.trans_le H) (C.trans_eq P.symm)
    ((one_lt_of_eps (qOuterPlane_eps c 0 i)).pos)

theorem q_outer_phase_iff {R : Rows} (hR : presents (·≤2) false R)
    {a c δ : O} (H : a≤nativeChainIndex 1) (CP : 0<c) (C : c<a) (D : δ<a) :
    QArbHost c R δ a ↔ a∈Set.range (qOuterPlane c δ) := by
  refine ⟨?_,?_⟩
  · intro J
    rw [qOuterPlane_fun]
    apply q_outer_arithmetic_forward hR (nativeChainIndex_lt_A 1) (qOuterTower_normal c) ?_ δ a H J
    intro b B U
    exact q_outer_readback hR c b ((q_arb_base_iff hR).1 U)
  · rintro ⟨i,rfl⟩
    exact q_outer_admitted hR CP H C D

#print axioms q_outer_readback
#print axioms q_outer_tower_iff
#print axioms q_outer_phase_iff
end
end LogicUnity.CrossRepo.DotWilkenCubeOuterLocation

