import LogicUnity.CrossRepo.DotWilkenHeightSelfExceedingAnchor
import LogicUnity.CrossRepo.DotWilkenHeightGammaNativeMu
import LogicUnity.CrossRepo.DotWilkenHeightGammaMu

namespace LogicUnity.CrossRepo.DotWilkenBridgeSquareThreshold
open Ordinal OriginalProblems.Patterns
open scoped Ordinal
open DotAnswerCoreWall (O A admissible_epsilon native_kappa_gt_one)
open RnKappaRecursion RnCarlsonRow2Recurrence DotWilkenHeight
open Wilken2021

/-- Bound the entire terminal component before κ·α when μ is below α.
This controls the actual wall, rather than just the reduced chart cap. -/
theorem lhVal_lt_kappa_mul_base_of_mu_le {R : Rows} (hR : presents (· ≤ 2) false R)
    {α : O} (aA : α<A) (ep : (ω:O)^α=α) (small : muVal R α≤α) :
    lhVal α < kappaVal R α * α := by
  obtain ⟨a1,ai⟩ := admissible_epsilon ep
  have p := zero_lt_one.trans a1
  have kp := zero_lt_one.trans (native_kappa_gt_one hR aA ep)
  have lim := ep ▸ RnCarlsonRecurrence.isSuccLimit_omega0_opow p
  have addInd : IsPrincipal (·+·) α := ep ▸ isPrincipal_add_omega0_opow α
  have mulInd : IsPrincipal (·*·) α :=
    ((congrArg (fun x : O => ω^x) ep).trans ep) ▸ isPrincipal_mul_omega0_opow_opow α
  let k := kappaVal R α
  let μ := muVal R α
  have μa : μ<α := small.lt_of_ne (epsilon_mu_ne_base hR aA ep)
  have νbd : ∀ ξ≤μ, nuVal R α ξ≤k+(k*(μ+1))*ξ := by
    intro ξ
    induction ξ using Ordinal.limitRecOn with
    | zero => intro _; simp [k,nuVal_zero hR a1 aA ai]
    | add_one j ih =>
      intro js
      have jμ : j<μ := (lt_add_one j).trans_le js
      rw [←nuWidth_endpoint hR aA ep jμ,mul_add_one,←add_assoc]
      exact add_le_add (ih jμ.le)
        ((nuWidth_below_base hR aA ep (jμ.trans μa) jμ).trans
          (mul_le_mul_right (Order.succ_mono jμ.le) k))
    | limit j jl ih =>
      intro js
      rw [nuVal_isLimit_eq_iSup hR a1 aA ai jl js]
      exact Ordinal.iSup_le fun g => (ih _ g.2 (g.2.le.trans js)).trans
        ((add_le_add_iff_left _).2 (mul_le_mul_right g.2.le _))
  obtain ⟨η,_,μe⟩ := muVal_exists_opow hR aA ep
  have ea : η<α := (right_le_opow η one_lt_omega0).trans_lt (μe.symm ▸ μa)
  have cap := terminal_cap_below_base hR aA ep ea μe.symm
  let v := nuVal R α μ
  have vS := (nuVal_mem_nuSet hR a1 aA ai (show μ≤μ from le_rfl)).1
  have wall_L : lhVal α < v + k*(η+1) := by
    by_contra! ge
    have H : liftChart R α v (α*(η+1))≤lhVal α := by
      rw [←add_zero (α*(η+1)),lift_mul_add p,kappaVal_zero hR,add_zero]
      exact ge
    have F := (chart_adjunction hR aA ep vS.2).1 H
    change α*(η+1) ≤ lowerChart R α v (lhVal α) at F
    have e : terminalCap R α η = lowerChart R α v (lhVal α) := by
      unfold terminalCap
      rw [←μe]
    exact cap.not_ge (e.symm ▸ F)
  have UB : 1+(μ+1)*μ+(η+1)<α :=
    addInd (addInd a1 (mulInd (lim.add_one_lt μa) μa)) (lim.add_one_lt ea)
  calc lhVal α < v + k*(η+1) := wall_L
    _ ≤ (k+(k*(μ+1))*μ)+k*(η+1) := add_le_add_left (νbd μ le_rfl) _
    _ = k*(1+(μ+1)*μ+(η+1)) := by rw [mul_add k (1+(μ+1)*μ) (η+1),mul_add k 1 ((μ+1)*μ),mul_one,mul_assoc]
    _ < k*α := (Ordinal.isNormal_mul_right kp).strictMono UB

/-- The μ threshold can be detected with a single row-one edge
at the beginning of the square-length chart. -/
theorem self_exceeding_mu_iff_native_rowOne_square {R : Rows} (hR : presents (· ≤ 2) false R)
    {α : O} (aA : α<A) (ep : (ω:O)^α=α) :
    α<muVal R α ↔ R 1 (kappaVal R α) (kappaVal R α*α) := by
  obtain ⟨a1,ai⟩ := admissible_epsilon ep
  constructor
  · intro high
    have V := nuVal_at_base_of_mu_ge_base hR aA ep high.le
    have member := (nuVal_mem_nuSet hR a1 aA ai high.le).1
    exact (RnKappaIndex.laws hR).between (kappaVal_spec hR aA).2.1.1
      (V ▸ member.1) (V ▸ member.2)
  · intro row
    by_contra! h
    exact (lhVal_lt_kappa_mul_base_of_mu_le hR aA ep h).not_ge
      ((kappaVal_spec hR aA).2.1.2 row)

/-- Γ₀ agreement now needs one pure row-one edge at the square, not
a full signed/row-two fork through Γ₀²·(ω+1)+Γ₀. -/
theorem gamma0_mu_match_iff_native_rowOne_square {R : Rows} (hR : presents (· ≤ 2) false R) :
    muVal R (Γ₀:O) = muBase 1 Γ₀ ↔ R 1 (Γ₀:O) (Γ₀*Γ₀) := by
  have ab := RnGammaZero.gamma0_lt_canonicalAnswer
  have ep := RnGammaZero.omega0_opow_gamma0
  have κ : kappaVal R (Γ₀:O)=Γ₀ := (native_epsilon_fixed_through_gamma0 hR le_rfl ep).1
  have H := self_exceeding_mu_iff_native_rowOne_square hR ab ep
  rw [κ] at H
  have wilk : muBase 1 (Γ₀:O) = Γ₀*ω := by
    rw [muBase,baseΩ_one]
    exact DotWilkenHeightGammaMu.gamma0_wilken_mu
  constructor
  · intro m
    apply H.1
    rw [m,wilk]
    simpa only [mul_one] using
      (Ordinal.isNormal_mul_right (zero_lt_one.trans (admissible_epsilon ep).1)).strictMono one_lt_omega0
  · intro row
    rw [wilk]
    exact (native_Gamma_wall_and_mu_of_self_exceeding hR (H.2 row)).2

#print axioms lhVal_lt_kappa_mul_base_of_mu_le
#print axioms self_exceeding_mu_iff_native_rowOne_square
#print axioms gamma0_mu_match_iff_native_rowOne_square
end LogicUnity.CrossRepo.DotWilkenBridgeSquareThreshold
