import LogicUnity.CrossRepo.DotLinkSixRelativeNormalization
import LogicUnity.CrossRepo.RelativeRowTwoSkeleton

namespace LogicUnity.CrossRepo.DotLinkSixNativeThreshold
open Ordinal OriginalProblems.Patterns
open scoped Ordinal
open DotAnswerCoreWall (O A admissible_epsilon)
open DotWilkenHeight RelativeKappaWallRecurrence DotRelativeCanonicalHost
open RnKappaRecursion RnCarlsonRow2Recurrence DotLinkSixRelativeNormalization
open RelativeBelowEpsilonCaps (addIndec_of_eps)
open NativeMuFirstLevel (eps_limit le_opow_exp_iff)

/-- The native terminal host threshold is the exceptional index of the
first shorter relative chain, not necessarily the relative root.
The index is a limit epsilon, removing the one-exponent ambiguity
without assuming that relative κ fixes its index. -/
theorem terminal_host_iff_mu_ge_exceptional_index {R : Rows} (hR : presents (·≤2) false R)
    {β t : O} {d : ℕ} (ba : β<A) (ep : (ω:O)^β=β)
    (first : IsLeast {z : O | RelativeChainTop β d z} t) :
    ∃ ξ : O, HasRelKappa β ξ ∧ relKappa β ξ=relRoot β t ∧ β<ξ ∧ (ω:O)^ξ=ξ ∧
      ((∃ u, RelativeChainTop β d u ∧
        liftChart R β (nuVal R β (muVal R β)) u≤lh2 R (nuVal R β (muVal R β))) ↔
        ξ≤muVal R β) := by
  obtain ⟨ξ,K,C,ex⟩ := least_relative_chain_exceptional_index (addIndec_of_eps ep) first
  obtain ⟨big,eps⟩ := DotRelativeSecondEpsilon.fixed_index_is_later_epsilon (addIndec_of_eps ep) ex
  refine ⟨ξ,K,C,big,eps,?_⟩
  have p := zero_lt_one.trans (admissible_epsilon ep).1
  have H : CanonicalHost β (relRoot β t) d :=
    ⟨relRoot_minimal p,⟨t,first.1,relRoot_reaches β t⟩,fun _ U=>relative_root_mono β (first.2 U)⟩
  have rank : relativeIndex β (relRoot β t)=Ordinal.lift.{1} (β*ξ) := by
    rw [←C,relKappa_relativeIndex K,show β*ξ=ξ from (congrArg (β*·) eps).symm.trans ex]
  obtain ⟨η,_,mu⟩ := muVal_exists_opow hR ba ep
  have win := terminal_index_quotient_window hR ba ep mu.symm H rank
  constructor
  · intro T
    exact mu.symm ▸ (le_opow_exp_iff eps).2 (win.2.1 T)
  · intro x
    have le := (le_opow_exp_iff eps).1 (x.trans_eq mu)
    rcases le.lt_or_eq with lt|eq
    · exact win.1 lt
    · have L : Order.IsSuccLimit η := eq ▸ eps_limit eps (p.trans big)
      exact (win.2.2 L).2 le

/-- For the actual first native chain, μ has at most two possible
values, determined by the first relative chain's exceptional index. -/
theorem native_chain_mu_two_values {R : Rows} (hR : presents (·≤2) false R) (d : ℕ) :
    let β := nativeChainIndex (d+1)
    let t := lowerChart R β (nuVal R β (muVal R β)) (lhVal β)
    ∃ ξ, HasRelKappa β ξ ∧ relKappa β ξ=relRoot β t ∧ (ω:O)^ξ=ξ ∧
      (muVal R β=ξ ∨ muVal R β=ξ*ω) := by
  intro β t
  have ba : β<A := nativeChainIndex_lt_A _
  have ep : (ω:O)^β=β := (terminal_data_for_native_chain hR d).1
  have least : IsLeast {z : O | RelativeChainTop β d z} t :=
    native_terminal_chain_exact_relative_minimum hR d
  obtain ⟨ξ,K,C,ex⟩ := least_relative_chain_exceptional_index (addIndec_of_eps ep) least
  have eps := (DotRelativeSecondEpsilon.fixed_index_is_later_epsilon (addIndec_of_eps ep) ex).2
  have p := zero_lt_one.trans (admissible_epsilon ep).1
  obtain ⟨η,_,mu⟩ := muVal_exists_opow hR ba ep
  have tc : terminalCap R β η=t := by simp only [terminalCap,←mu,t]
  have rr : relativeIndex β (relRoot β (terminalCap R β η))=Ordinal.lift.{1} (β*ξ) := by
    rw [tc,←C,relKappa_relativeIndex K,(congrArg (β*·) eps).symm.trans ex]
  obtain ⟨γ,_,hg,lo,hi⟩ := terminal_rank_window hR ba ep mu.symm
  rw [rr] at lo hi
  have lo' := (mul_le_mul_iff_right₀ p).1 (Ordinal.lift_le.1 lo)
  have hi' := (mul_lt_mul_iff_right₀ p).1 (Ordinal.lift_lt.1 hi)
  have ηu : η≤ξ+1 := hg.trans (add_le_add lo' le_rfl)
  have ηl : ξ≤η := Order.le_of_lt_succ hi'
  refine ⟨ξ,K,C,eps,?_⟩
  rcases ηl.lt_or_eq with lt|eq
  · rw [mu,ηu.antisymm (Order.add_one_le_of_lt lt),Ordinal.opow_add_one,eps]
    exact Or.inr rfl
  · exact Or.inl (mu.trans ((congrArg (fun x : O => (ω:O)^x) eq.symm).trans eps))

/-- In fact μ is exactly the exceptional index. The successor
alternative would make the terminal chart's divisible target a
successor grid point, which cannot have a proper row-two predecessor. -/
theorem native_chain_mu_eq_relative_index {R : Rows} (hR : presents (·≤2) false R) (d : ℕ) :
    let β := nativeChainIndex (d+1)
    let t := lowerChart R β (nuVal R β (muVal R β)) (lhVal β)
    HasRelKappa β (muVal R β) ∧ relKappa β (muVal R β)=relRoot β t ∧
      (ω:O)^(muVal R β)=muVal R β := by
  intro β t
  obtain ⟨ξ,K,C,eps,alt⟩ := native_chain_mu_two_values hR d
  suffices eq : muVal R β=ξ from eq ▸ ⟨K,C,eps⟩
  rcases alt with eq|eq
  · exact eq
  · exfalso
    have ba : β<A := nativeChainIndex_lt_A _
    have ep : (ω:O)^β=β := (terminal_data_for_native_chain hR d).1
    have p := zero_lt_one.trans (admissible_epsilon ep).1
    have kp := zero_lt_one.trans (DotAnswerCoreWall.native_kappa_gt_one hR ba ep)
    have E : (ω:O)^(ξ+1)=muVal R β := by rw [Ordinal.opow_add_one,eps,eq]
    have lt : (ω:O)^ξ<muVal R β :=
      ((Ordinal.isNormal_opow one_lt_omega0).strictMono (lt_add_one ξ)).trans_eq E
    obtain ⟨j,w⟩ := nuWidth_grid hR ba ep lt
    have pow : powerCap R β ξ = β*(j+1) := by
      unfold powerCap
      rw [(mul_le_mul_iff_right₀ kp).1 ((powerWidthIdx_mul hR ba ep lt).trans w).le |>.antisymm
        ((mul_le_mul_iff_right₀ kp).1 ((powerWidthIdx_mul hR ba ep lt).trans w).ge)]
    obtain ⟨r,rB,D⟩ := terminal_succ_cap hR ba ep E
    have T : t=β*(j+1)+r := by
      simpa only [terminalCap,E,pow,t] using D
    obtain ⟨f,S,rows,last⟩ := (native_terminal_chain_exact_relative_minimum hR d).1
    change f nativeChainLast=t at last
    have td : β∣t := last ▸ (relative_chain_positive_grid p S rows (nativeChainLast (n:=d))).2
    have cap : t ≤ β*(j+1) := RelativeRowTwoSkeleton.le_mul_of_dvd_lt_add td
      (T.trans_lt ((add_lt_add_iff_left _).2 rB))
    have rz : r=0 := by
      by_contra hn
      exact cap.not_gt ((lt_add_of_pos_right (β*(j+1)) (pos_iff_ne_zero.2 hn)).trans_eq T.symm)
    have tS : t=β*(j+1) := by rw [T,rz,add_zero]
    have ab := (S (nativeChainFirst_lt_last d)).trans_eq (last.trans tS)
    have rr := rows nativeChainFirst nativeChainLast (nativeChainFirst_le _)
    exact no_proper_rel2_into_succ_multiple p ab ((last.trans tS) ▸ rr)

#print axioms terminal_host_iff_mu_ge_exceptional_index
#print axioms native_chain_mu_two_values
#print axioms native_chain_mu_eq_relative_index
end LogicUnity.CrossRepo.DotLinkSixNativeThreshold
