import LogicUnity.CrossRepo.WilkenLocationMixed
import LogicUnity.CrossRepo.DotWilkenBridgeDiagonalCapExact

/-!
# No extra diagonal carriers once the weak enumeration is exact
-/

namespace LogicUnity.CrossRepo.WilkenLocation
open Ordinal Order OriginalProblems.Patterns Wilken2021
open scoped Ordinal Classical
open DotAnswerCoreWall (O)
open DotWilkenHeight RnKappaRecursion RnCarlsonRow2Recurrence
open DotWilkenBridgeMixedCapExact DotWilkenBridgeMixedCapGeometry DotWilkenBridgeRankedCapRaw
open DotWilkenBridgeMixedRoomCopy DotWilkenBridgeMixedRoomRecurrence DotWilkenBridgeMixedRoomOrder
open DotWilkenBridgeMixedRoomRank DotWilkenBridgeMixedRoomWall
open DotWilkenBridgeUniformRestartCore DotWilkenBridgeUniformRestartSuccessor
open DotWilkenBridgeUniformRestartArithmetic DotWilkenBridgeUniformRestartReduction
open DotWilkenBridgeWeakCycleOrder DotWilkenBridgeTransfiniteWeakOrder
open DotWilkenBridgeNativeSecondTower (G G_normal G_eps G_admits_limit)
open DotWilkenBridgeNativeCycleLimitRoom (idx_power)
open WilkenBridgeGeneralRoomClimbing (veblen_G_eta_second_tower)
open AnswerCoreFirstChainThreshold
open private prefixIso from LogicUnity.CrossRepo.DotWilkenBridgeUniformRestartReduction
open DotWilkenBridgeMixedRoomReduction
open DotAnswerCoreWall (admissible_epsilon)
open DotWilkenBridgeDiagonalCapRaw DotWilkenBridgeDiagonalCapExact
open WilkenBridgeGeneralRoomClimbing (sec_omega_succ_second_tower veblen_G_eps)
open RnTernaryVeblen FiniteArityVeblen
noncomputable section
set_option maxHeartbeats 5000000

abbrev nextG : O → O := Sec 1 RnTernaryVeblen.F (ω+1)

theorem nextG_deriv : nextG = deriv (fun α=>veblenWith G α 0) := by
  unfold nextG
  rw [sec_eq_rangeHierarchy,LogicUnity.Lanes.AstraA6.rangeHierarchy_succ,←sec_eq_rangeHierarchy]
  rfl

theorem nextG_normal : IsNormal nextG := by
  rw [nextG_deriv]
  exact isNormal_deriv _

theorem nextG_range (a : O) : a∈Set.range nextG ↔ veblenWith G a 0=a := by
  rw [nextG_deriv]
  exact mem_range_deriv
    (isNormal_veblenWith_zero G_normal (admissible_epsilon (G_eps 0)).1.pos)

theorem nextG_eps (i : O) : IsEps (nextG i) := by
  have H := (nextG_range _).1 ⟨i,rfl⟩
  exact (congrArg ((ω:O)^·) H.symm).trans ((veblen_G_eps _ _).trans H)

def Diagonal (R : Rows) (a : O) : Prop :=
  a ≤ nativeChainIndex 1 ∧ IsEps a ∧ a^(ω+1) ≤ muVal R a

theorem diagonal_weak {R : Rows} {a : O} (D : Diagonal R a) : WeakCycle R a :=
  ⟨D.1,D.2.1,((isNormal_opow (one_lt_of_eps D.2.1)).monotone (lt_add_one ω).le).trans D.2.2⟩

theorem diagonal_iff {R : Rows} (hR : presents (·≤2) false R)
    {B : O} (BH : B≤nativeChainIndex 1)
    (Weak : ∀ a≤B,WeakCycle R a ↔ a∈Set.range G) (a : O) (AB : a≤B) :
    Diagonal R a ↔ a∈Set.range nextG := by
  constructor
  · rintro ⟨TH,TE,TM⟩
    have t1 := one_lt_of_eps TE
    have L := NativeMuFirstLevel.eps_limit TE t1.pos
    have Pow : (ω:O)^(a*ω+a)=a^(ω+1) := by
      rw [←mul_add_one,opow_mul,show (ω:O)^a=a from TE]
    have F : a∈Set.range (veblenWith G a) := by
      apply (mem_range_veblenWith G_normal t1.pos.ne').2
      intro δ DT
      have DT1 := L.add_one_lt DT
      have M0 : MixedHost R (δ+1) a := by
        refine ⟨DT1,TH,TE,?_⟩
        exact ((isNormal_opow one_lt_omega0).monotone
          ((add_le_add_iff_left (a*ω)).2 DT1.le)).trans (Pow.trans_le TM)
      exact (mixed_veblen_range_succ_iff_fixed δ a).1
        ((mixed_iff_above_coefficient hR BH Weak (δ+1) a AB).1 M0).2
    obtain ⟨i,I⟩ := F
    apply (nextG_range a).2
    exact (((isNormal_veblenWith G_normal a).monotone zero_le).trans_eq I).antisymm
      ((isNormal_veblenWith_zero G_normal (admissible_epsilon (G_eps 0)).1.pos).strictMono.id_le a)
  · rintro ⟨i,rfl⟩
    exact ⟨AB.trans BH,nextG_eps i,sec_omega_succ_second_tower hR i (AB.trans BH)⟩

theorem diagonal_iff_of_continue {R : Rows} (hR : presents (·≤2) false R)
    {T : O} (TH : T<nativeChainIndex 1) (D : Diagonal R T) (post : Continue R T) :
    ∀ a≤T, Diagonal R a ↔ a∈Set.range nextG :=
  diagonal_iff hR TH.le (weak_order_of_continue hR TH (diagonal_weak D) post)

#print axioms nextG_deriv
#print axioms nextG_normal
#print axioms nextG_range
#print axioms nextG_eps
#print axioms diagonal_weak
#print axioms diagonal_iff
#print axioms diagonal_iff_of_continue
end
end LogicUnity.CrossRepo.WilkenLocation
