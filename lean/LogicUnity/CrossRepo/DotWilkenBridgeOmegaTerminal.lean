import LogicUnity.CrossRepo.DotWilkenBridgeNativePairFold

namespace LogicUnity.CrossRepo.DotWilkenBridgeOmegaTerminal
open Ordinal OriginalProblems.Patterns
open scoped Ordinal
open DotAnswerCoreWall (O A admissible_epsilon native_kappa_gt_one)
open RnKappaRecursion RnCarlsonRow2Recurrence
open DotWilkenHeight DotWilkenBridgeBlockFold DotWilkenBridgeNativeCellFold
open NativeMuFirstLevel (eps_limit)

theorem finite_native_nu_at_mu_omega {R : Rows} (hR : presents (·≤2) false R)
    {α : O} (aA : α<A) (ep : (ω:O)^α=α) (μ : muVal R α=ω) (n : ℕ) :
    nuVal R α (n:O)=kappaVal R α*((n:O)+1) := by
  obtain ⟨a1,ai⟩ := admissible_epsilon ep
  have le (n : ℕ) : (n:O)<muVal R α := μ.symm ▸ Ordinal.natCast_lt_omega0 n
  induction n with
  | zero => simpa only [Nat.cast_zero,zero_add,mul_one] using nuVal_zero hR a1 aA ai
  | succ n ih =>
    rw [Nat.cast_succ,nuVal_succ_eq_lh2_add_kappa hR a1 aA ai (le n),mul_add_one]
    have E : lh2 R (nuVal R α (n:O))=nuVal R α (n:O) := by
      cases n with
      | zero => simpa only [Nat.cast_zero,nuVal_zero hR a1 aA ai] using lh2_nuVal_zero hR a1 aA ai
      | succ m =>
        simpa only [Nat.cast_succ] using lh2_nuVal_succ_eq_self hR a1 aA ai (le m)
    rw [E,ih]

theorem native_nu_omega_exact {R : Rows} (hR : presents (·≤2) false R)
    {α : O} (aA : α<A) (ep : (ω:O)^α=α) (μ : muVal R α=ω) :
    nuVal R α ω=kappaVal R α*ω := by
  obtain ⟨a1,ai⟩ := admissible_epsilon ep
  have kp := zero_lt_one.trans (native_kappa_gt_one hR aA ep)
  let k := kappaVal R α
  rw [nuVal_isLimit_eq_iSup hR a1 aA ai isSuccLimit_omega0 μ.ge]
  apply le_antisymm
  · apply Ordinal.iSup_le
    intro g
    obtain ⟨n,N⟩ := Ordinal.lt_omega0.1 g.2
    rw [N,finite_native_nu_at_mu_omega hR aA ep μ]
    apply mul_le_mul_right
    simpa only [Nat.cast_succ] using (Ordinal.natCast_lt_omega0 (n+1)).le
  · conv_lhs => rw [(Ordinal.isNormal_mul_right kp).apply_of_isSuccLimit isSuccLimit_omega0]
    apply Ordinal.iSup_le
    intro g
    obtain ⟨n,N⟩ := Ordinal.lt_omega0.1 g.2
    have h := Ordinal.le_iSup (fun u : Set.Iio (ω:O)=>nuVal R α u.1) g
    rw [N,finite_native_nu_at_mu_omega hR aA ep μ] at h
    rw [N]
    exact (mul_le_mul_right (lt_add_one (n:O)).le k).trans h

theorem terminal_wall_omega_bounds {R : Rows} (hR : presents (·≤2) false R)
    {α : O} (aA : α<A) (ep : (ω:O)^α=α) (μ : muVal R α=ω) :
    kappaVal R α*(ω+1)≤lhVal α ∧ lhVal α<kappaVal R α*(ω+2) := by
  obtain ⟨a1,ai⟩ := admissible_epsilon ep
  have ap := zero_lt_one.trans a1
  have μe : (ω:O)^(1:O)=muVal R α := (opow_one _).trans μ.symm
  obtain ⟨d,_,C⟩ := terminal_succ_cap hR aA ep (η:=0) (by simpa only [zero_add] using μe)
  have W := powerCap_below_base hR aA ep (show (0:O)<α from ap)
    (by rw [opow_zero,μ]; exact one_lt_omega0)
  rw [W,zero_add,mul_one] at C
  have v := (nuVal_mem_nuSet hR a1 aA ai (ξ:=muVal R α) le_rfl).1.2
  have Hc : α≤terminalCap R α 1 := by rw [C]; exact le_self_add
  unfold terminalCap at Hc
  rw [μe] at Hc
  have Hl := (chart_adjunction hR aA ep v).2 Hc
  change liftChart R α (nuVal R α (muVal R α)) α ≤ lhVal α at Hl
  have lift_one : liftChart R α (nuVal R α (muVal R α)) α =
      nuVal R α (muVal R α)+kappaVal R α := by
    calc liftChart R α (nuVal R α (muVal R α)) α =
        liftChart R α (nuVal R α (muVal R α)) (α*1+0) := by simp
      _ = _ := by rw [lift_mul_add ap,kappaVal_zero hR,add_zero,mul_one]
  rw [lift_one, μ,native_nu_omega_exact hR aA ep μ] at Hl
  have Hr := terminal_wall_before_next_cell hR aA ep a1 μe.symm
  rw [μ,native_nu_omega_exact hR aA ep μ,←mul_add,show (1:O)+1=2 by norm_num] at Hr
  exact ⟨(mul_add_one _ _).le.trans Hl,Hr⟩

/-- The exact ordinary single pair at any epsilon with μ=ω.
This includes arbitrarily late epsilons in the first Veblen band. -/
theorem native_pair_at_mu_omega {R : Rows} (hR : presents (·≤2) false R)
    {α : O} (aA : α<A) (ep : (ω:O)^α=α) (μ : muVal R α=ω) :
    R 2 (kappaVal R α*ω) (kappaVal R α*(ω+1)) := by
  obtain ⟨a1,ai⟩ := admissible_epsilon ep
  have v := native_nu_omega_exact hR aA ep μ
  rw [←v]
  apply (rowTwo_nuVal_iff_mem_bar_dvd hR a1 aA ai μ.ge).2
  refine ⟨?_,dvd_mul_right _ _⟩
  unfold blockJBar
  rw [μ,if_neg (lt_irrefl _),v]
  exact ⟨mul_le_mul_right (lt_add_one _).le _,(terminal_wall_omega_bounds hR aA ep μ).1⟩

/-- The same μ does suffice for a fold if the donor actually reaches
the required terminal remainder, not just the terminal grid point. -/
theorem omega_tail_rebase_address {R : Rows} (hR : presents (·≤2) false R)
    {α β ξ q r j : O} (aA : α<A) (bA : β<A) (ae : (ω:O)^α=α) (be : (ω:O)^β=β)
    (Ma : muVal R α=ω) (Mb : muVal R β=ω) (ξω : ξ≤ω)
    (_ra : r<kappaVal R α) (rb : r<kappaVal R β) (ja : j<kappaVal R α)
    (X : address R α ξ q r∈blockJBar R α ξ)
    (span : address R α ξ q r≤kappaVal R α*(ω+1)+j)
    (donor : kappaVal R β*(ω+1)+j≤lhVal β) :
    q<α ∧ q<β ∧ address R β ξ q r∈blockJBar R β ξ := by
  obtain ⟨a1,ai⟩ := admissible_epsilon ae
  obtain ⟨b1,bi⟩ := admissible_epsilon be
  have ap := zero_lt_one.trans a1
  have kp := zero_lt_one.trans (native_kappa_gt_one hR aA ae)
  let k := kappaVal R α
  let l := kappaVal R β
  rcases ξω.lt_or_eq with lt|e
  · obtain ⟨n,rfl⟩ := Ordinal.lt_omega0.1 lt
    rw [blockJBar,Ma,if_pos lt] at X
    have dx := X.2
    rw [
      ← Nat.cast_succ,finite_native_nu_at_mu_omega hR aA ae Ma (n+1),Nat.cast_succ] at dx
    have core : k*(↑n+1)+k*q < k*((n:O)+1+1) := by
      have z : k*(↑n+1)+k*q≤address R α (n:O) q r := by
        unfold address
        rw [finite_native_nu_at_mu_omega hR aA ae Ma n]
        exact le_self_add
      exact z.trans_lt dx
    rw [mul_add_one k ((n:O)+1)] at core
    have q1 := (mul_lt_mul_iff_right₀ kp).1
      (((add_lt_add_iff_left _).1 core).trans_eq (mul_one k).symm)
    have q0 : q=0 := Order.lt_one_iff.1 q1
    subst q
    refine ⟨ap,zero_lt_one.trans b1,?_⟩
    unfold blockJBar address
    rw [Mb,if_pos lt,mul_zero,add_zero,finite_native_nu_at_mu_omega hR bA be Mb n,
      ← Nat.cast_succ,finite_native_nu_at_mu_omega hR bA be Mb (n+1),Nat.cast_succ,mul_add_one l ((n:O)+1)]
    exact ⟨le_self_add,(add_lt_add_iff_left _).2 rb⟩
  · subst ξ
    have H : k*ω+k*q+r≤k*ω+k+j := by
      simpa only [address,native_nu_omega_exact hR aA ae Ma,mul_add_one] using span
    have H' : k*q+r≤k+j := (add_le_add_iff_left (k*ω)).1 (by simpa only [add_assoc] using H)
    have q2 : q<2 := (mul_lt_mul_iff_right₀ kp).1
      (le_self_add.trans_lt (H'.trans_lt (by rw [Ordinal.mul_two]; exact (add_lt_add_iff_left _).2 ja)))
    have qq : q≤(1:O) := Order.lt_add_one_iff.1 (by rw [show (1:O)+1=2 by norm_num]; exact q2)
    have bound : l*q+r≤l+j := by
      rcases qq.lt_or_eq with lt|e
      · rw [Order.lt_one_iff.1 lt,mul_zero,zero_add]
        exact rb.le.trans le_self_add
      · rw [e,mul_one] at H' ⊢
        exact add_le_add_right ((add_le_add_iff_left _).1 H') _
    have alt : (2:O)<α := (Ordinal.natCast_lt_omega0 2).trans_le ((opow_one (ω:O)).symm.le.trans
      ((opow_le_opow_right omega0_pos a1.le).trans_eq ae))
    have blt : (2:O)<β := (Ordinal.natCast_lt_omega0 2).trans_le ((opow_one (ω:O)).symm.le.trans
      ((opow_le_opow_right omega0_pos b1.le).trans_eq be))
    refine ⟨q2.trans alt,q2.trans blt,?_⟩
    unfold blockJBar address
    rw [Mb,if_neg (lt_irrefl _),native_nu_omega_exact hR bA be Mb]
    refine ⟨le_self_add.trans le_self_add,?_⟩
    exact ((by simpa only [add_assoc] using (add_le_add_right bound (l*ω)) :
      l*ω+l*q+r≤l*ω+l+j)).trans (by simpa only [mul_add_one] using donor)

#print axioms omega_tail_rebase_address
#print axioms native_nu_omega_exact
#print axioms terminal_wall_omega_bounds
#print axioms native_pair_at_mu_omega
end LogicUnity.CrossRepo.DotWilkenBridgeOmegaTerminal
