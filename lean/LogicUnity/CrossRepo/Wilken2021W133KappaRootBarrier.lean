import LogicUnity.CrossRepo.Wilken2021W132KappaRegularityPreservation

namespace LogicUnity.CrossRepo.Wilken2021W133KappaRootBarrier
open Ordinal Order Set
open scoped Classical Ordinal
open LogicUnity.CrossRepo.Wilken2021
open LogicUnity.CrossRepo.Wilken2021W31GreedyResolution (floorBase floorBase_IsE1 floorBase_cover)
open LogicUnity.CrossRepo.Wilken2021W43CanonicalLambda
open LogicUnity.CrossRepo.Wilken2021W48IndexSegmentation (O)
open LogicUnity.CrossRepo.Wilken2021W50CriticalKappa
open LogicUnity.CrossRepo.Wilken2021W62GlobalLambdaEndpoints
open LogicUnity.CrossRepo.Wilken2021W76GlobalCriticalCap
open LogicUnity.CrossRepo.Wilken2021W121FreshVirtualFloor (max_root)
noncomputable section
set_option maxHeartbeats 800000

theorem infinity_below_root {a i : O} (A : IsE1 a) (h : a < upsilon i) :
    infOp a ≤ upsilon i := by
  obtain ⟨_,lo,hi⟩ := upsilonSeg_spec a
  let j := (upsilonSeg a).1+((upsilonSeg a).2:O)
  have aq : floorBase a ≤ a := max_le lo (by
    rcases A with rfl | e
    · exact le_rfl
    · exact (one_lt_of_eps e).le)
  have E := infOp_eq_of_mem_Ico (floorBase_IsE1 a) A aq (floorBase_cover a)
  rw [E]
  change infOp (max (upsilon j) 1) ≤ upsilon i
  rw [← upsilon_add_one]
  exact upsilon_strictMono.monotone ((Order.add_one_le_iff).2
    (upsilon_strictMono.lt_iff_lt.1 (lo.trans_lt h)))

theorem eps_root_is_successor {a : O} (E : IsEps a) (N : ¬ IsLimitUpsilonRoot a)
    (A : a∈range upsilon) : ∃ j, a=upsilon (j+1) := by
  obtain ⟨i,rfl⟩ := A
  have nz : i ≠ 0 := fun z => (epsP₁₉ E).2 (by rw [z,upsilon_zero])
  have nl : ¬ IsSuccLimit i := fun L => N ⟨i,L,rfl⟩
  have P : ¬ IsSuccPrelimit i := fun h => nl (isSuccLimit_iff_of_orderBot.2 ⟨nz,h⟩)
  obtain ⟨j,_,R⟩ := not_isSuccPrelimit_iff_succ_eq.1 P
  rw [Order.succ_eq_add_one] at R
  exact ⟨j,congrArg upsilon R.symm⟩

theorem interior_mu_lambda_lt {a : O} (e : IsEps a) (R : a ∉ range upsilon) :
    segmentMu a < infOp a ∧ segmentLambda a < infOp a := by
  let τ := floorBase a
  have eτ := floorBase_IsE1 a
  have L : τ<a := max_lt ((upsilonSeg_spec a).2.1.lt_of_ne (fun h => R ⟨_,h⟩)) (one_lt_of_eps e)
  have I := floorBase_cover a
  have n : ¬ ∃ i, a=upsilon (i+1) := fun ⟨i,h⟩ => R ⟨i+1,h.symm⟩
  have T := evalTheta eτ (epsP₁₉ e) L.le I
  have D := epsilon_delta_ne_zero eτ e L T
  constructor
  · rw [segmentMu,dif_neg n]
    exact (lemma_3_7_bounds (baseLadder eτ) (baseLadder (.inr e)) (baseΩ_zero a) T D).2
  · rw [segmentLambda,if_neg n]
    change lambdaOp (baseΩ τ) (baseΩ a) a < infOp a
    exact lambda_in_segment eτ e L I

theorem segmentMu_le_inf {a : O} (e : IsEps a) (N : ¬ IsLimitUpsilonRoot a) :
    segmentMu a ≤ infOp a := by
  by_cases root : a∈range upsilon
  · obtain ⟨i,rfl⟩ := eps_root_is_successor e N root
    rw [segmentMu_endpoint,upsilon_add_one,max_eq_left (one_lt_of_eps (upsilon_succ_eps _)).le]
  · exact (interior_mu_lambda_lt e root).1.le

private theorem terminal_head_below_root {a z : O} (e : IsE1 a) (low : z < infOp a) :
    rhoExt (baseΩ a) z + a < infOp a := by
  have I : IsEps (infOp a) := opow_infOp e
  have mulP : IsPrincipal (· * ·) (infOp a) := (epsMult₁₉ I).1
  have addP : IsPrincipal (· + ·) (infOp a) := principal_of_eps I
  have al := lt_infOp e
  have g : logend z < infOp a := (logend_le_self z).trans_lt low
  have p : a * logend z < infOp a := mulP al g
  have lo : z < oneInf (baseΩ a) := low
  have b : rhoExt (baseΩ a) z < infOp a := by
    rw [rhoExt_of_ne lo.ne]
    exact (lemma_3_12 (Ω := baseΩ a) z).trans_lt p
  exact addP b al

theorem wide_root_barrier {a b y i : O} (e : IsEps a) (N : ¬ IsLimitUpsilonRoot a)
    (A : a < upsilon i) (B : b ≤ segmentMu a)
    (Y : y < tailCritical a b) (forbid : a < b → IsEps b → y ≠ b) :
    y < upsilon i := by
  have inf := infinity_below_root (.inr e) A
  have i0 : i ≠ 0 := fun z => by simp [z,upsilon_zero] at A
  by_cases root : a∈range upsilon
  · obtain ⟨j,rfl⟩ := eps_root_is_successor e N root
    let a := upsilon (j+1)
    have lam : segmentLambda a=infOp a := segmentLambda_endpoint _
    have mu : segmentMu a=infOp a := by
      change segmentMu (upsilon (j+1))=infOp (upsilon (j+1))
      rw [segmentMu_endpoint,upsilon_add_one,max_eq_left (one_lt_of_eps (upsilon_succ_eps _)).le]
    rw [show tailCritical a b = _ from rfl,tailCritical,mu,lam] at Y
    by_cases bI : b < infOp a
    · rw [if_pos bI] at Y
      apply lt_of_lt_of_le _ inf
      split at Y
      · exact Y.trans (terminal_head_below_root (.inr e) bI)
      · exact Y.trans ((add_le_add_right (one_lt_of_eps e).le _).trans_lt
          (terminal_head_below_root (.inr e) bI))
    · rw [if_neg bI] at Y
      have bl : b=infOp a := le_antisymm (B.trans_eq mu) (le_of_not_gt bI)
      have h := Order.lt_add_one_iff.1 Y
      have E := forbid ((lt_infOp (.inr e)).trans_eq bl.symm) (bl.symm ▸ opow_infOp (.inr e))
      exact (h.lt_of_ne (fun q=>E (q.trans bl.symm))).trans_le inf
  · have lam := (interior_mu_lambda_lt e root).2.trans_le inf
    have T := tailCritical_global (z := b) e N
    rw [globalLambda_nonroot (fun ⟨j,h⟩ => root ⟨j,h.symm⟩)] at T
    exact Y.trans_le (T.trans (Order.add_one_le_iff.2 lam))

end
end LogicUnity.CrossRepo.Wilken2021W133KappaRootBarrier
open LogicUnity.CrossRepo.Wilken2021W133KappaRootBarrier
#print axioms infinity_below_root
#print axioms interior_mu_lambda_lt
#print axioms wide_root_barrier
