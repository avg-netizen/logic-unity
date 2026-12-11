import LogicUnity.CrossRepo.OriginalScaledMultipleLower

/-! From a fixed coefficient at the omega-times-two band to the full
next exponent. The successor carry is calibrated by the whole lower
omega-limit, not by one finite-height slice. -/
namespace LogicUnity.CrossRepo

open Ordinal Order OriginalProblems.Patterns Proofs.Dec8 Proofs.N61
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA6
open LogicUnity.Lanes.OpusA4
open scoped Ordinal Classical

private abbrev O := Ordinal.{0}
variable {R : Rows}

private noncomputable def omegaTimesTwoCarry (f : O→O) : O→O :=
  if EpsilonBase f then lowerOmegaLimitRange f else deriv f

private theorem omegaTimesTwoCarry_step : DiagonalStep omegaTimesTwoCarry := by
  constructor
  · intro f _ _
    unfold omegaTimesTwoCarry
    split
    · exact isNormal_derivFamily _
    · exact isNormal_deriv _
  · intro f hn _ i
    by_cases hf : EpsilonBase f
    · rw [omegaTimesTwoCarry,if_pos hf]
      let x := lowerOmegaLimitRange f i
      obtain ⟨j,e⟩ := (lowerOmegaLimit_range hf x).mp ⟨i,rfl⟩ 0
      change finiteOmegaCarry 0 f j=x at e
      change f x=x
      rw [←e]
      exact (finiteOmegaCarry_diagonal 0).fixes hn hf.positive j
    · rw [omegaTimesTwoCarry,if_neg hf]
      exact deriv_fp hn i

noncomputable def omegaTimesTwoCoeffRange (u : O) : O→O :=
  rangeHierarchy omegaTimesTwoCarry omegaTimesTwoRange u

private theorem coeff_stage_bases (hR : presents (·≤1) true R) (u : O) :
    IsNormal (omegaTimesTwoCoeffRange u) ∧ 0<omegaTimesTwoCoeffRange u 0 ∧
      ∀ j<u, ∀ x, omegaTimesTwoCoeffRange j (omegaTimesTwoCoeffRange u x)=omegaTimesTwoCoeffRange u x :=
  rangeHierarchy_stages omegaTimesTwoCarry_step (omegaTimesTwoRange_base hR).normal
    (omegaTimesTwoRange_base hR).positive u

private theorem coeff_stage_eps (hR : presents (·≤1) true R) (u i : O) :
    (ω:O)^omegaTimesTwoCoeffRange u i=omegaTimesTwoCoeffRange u i := by
  rcases eq_zero_or_pos u with rfl|up
  · rw [omegaTimesTwoCoeffRange,rangeHierarchy_zero]; exact omegaTimesTwoRange_epsilon hR i
  · have F := (coeff_stage_bases hR u).2.2 0 up i
    rw [omegaTimesTwoCoeffRange,rangeHierarchy_zero] at F
    exact (omegaTimesTwoRange_base hR).epsilon _ F

private theorem coeff_stage_base (hR : presents (·≤1) true R) (u : O) :
    EpsilonBase (omegaTimesTwoCoeffRange u) :=
  ⟨(coeff_stage_bases hR u).1,(coeff_stage_bases hR u).2.1,
    fun x h=>h ▸ coeff_stage_eps hR u x⟩

private theorem coeff_stage_limit (hR : presents (·≤1) true R)
    {u a : O} (lim : IsSuccLimit u) :
    a∈Set.range (omegaTimesTwoCoeffRange u) ↔ ∀ j<u,a∈Set.range (omegaTimesTwoCoeffRange j) := by
  have unbd : ¬BddAbove {z | ∀ j<u,z∈Set.range (omegaTimesTwoCoeffRange j)} := by
    rintro ⟨b,hb⟩
    let y := omegaTimesTwoCoeffRange u (Order.succ b)
    have lo : Order.succ b≤y := (coeff_stage_bases hR u).1.strictMono.le_apply
    have mem : y∈{z | ∀ j<u,z∈Set.range (omegaTimesTwoCoeffRange j)} := fun j hj=>
      ⟨y,(coeff_stage_bases hR u).2.2 j hj (Order.succ b)⟩
    exact (Order.lt_succ b).not_ge (lo.trans (hb mem))
  rw [omegaTimesTwoCoeffRange,rangeHierarchy_limit _ _ lim]
  exact Set.ext_iff.mp (range_enumOrd unbd) a

private theorem one_add_le_next (u : O) : 1+u≤Order.succ u := by
  rw [Order.succ_eq_add_one]
  by_cases w : ω≤u
  · rw [one_add_of_omega0_le w]; exact le_self_add
  · obtain ⟨n,rfl⟩ := Ordinal.lt_omega0.mp (lt_of_not_ge w)
    exact (show (1:O)+(n:O)=(n:O)+1 by exact_mod_cast Nat.add_comm 1 n).le

theorem original_omega_times_two_coefficient (hR : presents (·≤1) true R)
    (u a : O) (ea : (ω:O)^a=a) (ua : u≤a) :
    R 1 a (a^(ω*2)*(1+u)) ↔ a∈Set.range (omegaTimesTwoCoeffRange u) := by
  revert a
  induction u using WellFoundedLT.induction with
  | ind u ih =>
    intro a ea ua
    rcases Ordinal.zero_or_succ_or_isSuccLimit u with rfl|⟨q,rfl⟩|lim
    · simpa only [add_zero,mul_one,omegaTimesTwoCoeffRange,rangeHierarchy_zero] using
        original_omega_times_two_iff hR ea
    · have qa : q<a := (Order.lt_succ q).trans_le ua
      have ca : 1+q<a := (one_add_le_next q).trans_lt ((epsilon_is_limit ea).isSuccPrelimit.succ_lt qa)
      have hq := coeff_stage_base hR q
      have H := original_scaled_multiple_plus_lower_limit hR (k:=2) (by decide)
        (c₀:=1+q) (zero_lt_one.trans_le le_self_add) hq (coeff_stage_eps hR q)
        (fun {x} ex cx=>by
          simpa only [omegaMultiplePower,Nat.cast_two] using
            ih q (Order.lt_succ _) x ex ((le_add_self : q≤1+q).trans cx.le)) ea ca
      rw [Order.succ_eq_add_one,←add_assoc,mul_add,mul_one,omegaTimesTwoCoeffRange,rangeHierarchy_succ,
        omegaTimesTwoCarry]
      change R 1 a (a^(ω*2)*(1+q)+a^(ω*2)) ↔
        a∈Set.range (if EpsilonBase (omegaTimesTwoCoeffRange q) then
          lowerOmegaLimitRange (omegaTimesTwoCoeffRange q) else deriv (omegaTimesTwoCoeffRange q))
      rw [if_pos hq]
      simpa only [omegaMultiplePower,Nat.cast_two] using H
    · rw [coeff_stage_limit hR lim,one_add_of_omega0_le (omega0_le_of_isSuccLimit lim)]
      let B := a^((ω:O)*2)
      let M := isNormal_mul_right (opow_pos _ (epsilon_pos ea) : 0<B)
      have lb : a<B := omegaMultiplePower_gt_source ea (k:=2) (by decide)
      constructor
      · intro reach j ju
        have J : 1+j<u := (one_add_le_next j).trans_lt (lim.isSuccPrelimit.succ_lt ju)
        have lo : a≤B*(1+j) := by
          have W := M.monotone (show (1:O)≤1+j from le_self_add)
          exact lb.le.trans (by simpa only [mul_one,Function.comp_apply] using W)
        exact (ih j ju a ea (ju.le.trans ua)).mp (rowOne_between hR le_rfl lo (M.monotone J.le) reach)
      · intro stages
        have above : a<B*u := by
          have W := M.monotone (Order.one_le_iff_pos.mpr lim.bot_lt)
          exact lb.trans_le (by simpa only [mul_one,Function.comp_apply] using W)
        have L := M.map_isSuccLimit lim
        apply rowOne_right_at_limit hR le_rfl above (fun _ h=>L.isSuccPrelimit.lt_iff_exists_lt.mp h)
        intro x ax xu
        obtain ⟨j,ju,xj⟩ := (M.lt_iff_exists_lt lim).mp xu
        exact rowOne_between hR le_rfl ax (xj.le.trans (M.monotone (le_add_self : j≤1+j)))
          ((ih j ju a ea (ju.le.trans ua)).mpr (stages j ju))

noncomputable def omegaTimesTwoSuccDiag (u : O) : O := omegaTimesTwoCoeffRange u 0

theorem omegaTimesTwoSuccDiag_normal (hR : presents (·≤1) true R) : IsNormal omegaTimesTwoSuccDiag :=
  rangeHierarchy_diag_normal omegaTimesTwoCarry_step (omegaTimesTwoRange_base hR).normal
    (omegaTimesTwoRange_base hR).positive

noncomputable def omegaTimesTwoSuccRange : O→O := deriv omegaTimesTwoSuccDiag

theorem original_omega_times_two_successor_iff (hR : presents (·≤1) true R) {a : O}
    (ea : (ω:O)^a=a) :
    R 1 a (a^(ω*2+1)) ↔ a∈Set.range omegaTimesTwoSuccRange := by
  have H := original_omega_times_two_coefficient hR a a ea le_rfl
  rw [one_add_of_omega0_le (omega_lt_of_epsilon ea).le] at H
  rw [opow_add_one,H,omegaTimesTwoSuccRange,mem_range_deriv (omegaTimesTwoSuccDiag_normal hR)]
  refine ⟨?_,fun fix=>⟨0,fix⟩⟩
  rintro ⟨i,e⟩
  have G := ((coeff_stage_bases hR a).1.monotone (zero_le : (0:O) ≤ i)).trans_eq e
  exact le_antisymm G (omegaTimesTwoSuccDiag_normal hR).strictMono.le_apply

theorem omegaTimesTwoSuccessor_least (hR : presents (·≤1) true R) :
    IsLeast {a : O | (ω:O)^a=a ∧ R 1 a (a^(ω*2+1))} (omegaTimesTwoSuccRange 0) := by
  let a := omegaTimesTwoSuccRange 0
  have N := omegaTimesTwoSuccDiag_normal hR
  have fix : omegaTimesTwoSuccDiag a=a := deriv_fp N 0
  have ep := coeff_stage_eps hR a 0
  change (ω:O)^omegaTimesTwoSuccDiag a=omegaTimesTwoSuccDiag a at ep
  rw [fix] at ep
  refine ⟨⟨ep,(original_omega_times_two_successor_iff hR ep).mpr ⟨0,rfl⟩⟩,?_⟩
  rintro b ⟨eb,reach⟩
  obtain ⟨i,rfl⟩ := (original_omega_times_two_successor_iff hR eb).mp reach
  exact (isNormal_deriv _).monotone zero_le

theorem doubledOmegaTimesTwoMinimum_lt_successor (hR : presents (·≤1) true R) :
    doubledOmegaTimesTwoRange 0<omegaTimesTwoSuccRange 0 := by
  let a := omegaTimesTwoSuccRange 0
  have ep := (omegaTimesTwoSuccessor_least hR).1.1
  have fix : omegaTimesTwoCoeffRange a 0=a := deriv_fp (omegaTimesTwoSuccDiag_normal hR) 0
  have one : (1:O)<a := one_lt_omega0.trans (omega_lt_of_epsilon ep)
  have H := (coeff_stage_bases hR a).2.2 1 one 0
  rw [fix] at H
  have E : omegaTimesTwoCoeffRange 1=doubledOmegaTimesTwoRange := by
    rw [omegaTimesTwoCoeffRange,show (1:O)=0+1 by simp,rangeHierarchy_succ,rangeHierarchy_zero,
      omegaTimesTwoCarry,if_pos (omegaTimesTwoRange_base hR),doubledOmegaTimesTwoRange]
  exact E ▸ (((coeff_stage_bases hR 1).1.strictMono (epsilon_pos ep)).trans_eq H)

theorem omegaTimesTwoSuccessorMinimum_le_of_iv6 {a : O} (ha : iv6 a) :
    omegaTimesTwoSuccRange 0≤a := by
  obtain ⟨R,hR,h⟩ := ha
  obtain ⟨ep,b,nb,reach⟩ := h.1 1
  have eb : (ω:O)^b=b := nb.1.1
  have ab : a<b := nb.1.2
  have en : (ω:O)*2+1<ω*3 := by
    rw [show (3:O)=2+1 by norm_num,mul_add,mul_one]
    exact (isNormal_add_right _).strictMono one_lt_omega0
  have high : a^(ω*2+1)<b := ((isNormal_opow (one_lt_omega0.trans
    (omega_lt_of_epsilon ep))).strictMono en).trans
    (by simpa only [omegaMultiplePower,Nat.cast_ofNat] using omegaMultiplePower_lt_epsilon ep eb ab 3)
  have lo : a≤a^(ω*2+1) :=
    (omegaMultiplePower_gt_source ep (k:=2) (by decide)).le.trans
      ((isNormal_opow (one_lt_omega0.trans (omega_lt_of_epsilon ep))).monotone le_self_add)
  exact (omegaTimesTwoSuccessor_least hR).2 ⟨ep,rowOne_between hR le_rfl lo high.le reach⟩

end LogicUnity.CrossRepo

#print axioms LogicUnity.CrossRepo.original_omega_times_two_coefficient
#print axioms LogicUnity.CrossRepo.original_omega_times_two_successor_iff
#print axioms LogicUnity.CrossRepo.omegaTimesTwoSuccessorMinimum_le_of_iv6
