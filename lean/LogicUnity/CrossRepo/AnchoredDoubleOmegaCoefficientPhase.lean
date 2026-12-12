import LogicUnity.CrossRepo.AnchoredDoubleOmegaAbove

/-! Iterate the double-omega carry on the coefficient of the preceding
omega-power, with the original successor-power anchor held fixed. -/
namespace LogicUnity.CrossRepo

open Ordinal Order OriginalProblems.Patterns Proofs.Dec8 Proofs.N61
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA6
open LogicUnity.Lanes.OpusA4
open scoped Ordinal Classical

private abbrev O := Ordinal.{0}
variable {R : Rows}

noncomputable def anchoredDoubleOmegaStep (f : O→O) : O→O :=
  if EpsilonBase f then anchoredDoubleOmegaRange f else deriv f

theorem anchoredDoubleOmegaStep_diagonal : DiagonalStep anchoredDoubleOmegaStep := by
  constructor
  · intro f N pos
    by_cases hf : EpsilonBase f
    · rw [anchoredDoubleOmegaStep,if_pos hf,anchoredDoubleOmegaRange]
      exact isNormal_derivFamily _
    · rw [anchoredDoubleOmegaStep,if_neg hf]
      exact isNormal_deriv f
  · intro f N pos i
    by_cases hf : EpsilonBase f
    · rw [anchoredDoubleOmegaStep,if_pos hf]
      obtain ⟨j,e⟩ := (anchoredDoubleOmegaRange_iff hf _).mp ⟨i,rfl⟩ 0
      rw [←e]
      exact (finiteOmegaCarry_diagonal 0).2 N pos j
    · rw [anchoredDoubleOmegaStep,if_neg hf]
      exact deriv_fp N i

private theorem one_add_le_next (u : O) : 1+u≤Order.succ u := by
  rw [Order.succ_eq_add_one]
  by_cases w : ω≤u
  · rw [one_add_of_omega0_le w]; exact le_self_add
  · obtain ⟨n,rfl⟩ := Ordinal.lt_omega0.mp (lt_of_not_ge w)
    exact (show (1:O)+(n:O)=(n:O)+1 by exact_mod_cast Nat.add_comm 1 n).le

theorem anchored_original_double_omega_coefficient_phase (hR : presents (·≤1) true R) :
    ∀ u a : O, (ω:O)^a=a → u≤a →
      (R 1 a (multipleSuccessorPower a 2 1+a^(ω*2)*(1+u)) ↔
        a∈Set.range (upperStages anchoredDoubleOmegaStep omegaTimesTwoSuccRange u)) := by
  let S := anchoredDoubleOmegaStep
  let f := omegaTimesTwoSuccRange
  have hS : DiagonalStep S := anchoredDoubleOmegaStep_diagonal
  have hf : EpsilonBase f := omegaTimesTwoSuccRange_base hR
  intro u
  induction u using WellFoundedLT.induction with
  | ind u ih=>
    intro a ea ua
    rcases Ordinal.zero_or_succ_or_isSuccLimit u with rfl|⟨q,rfl⟩|lim
    · rw [add_zero,mul_one,upperStages,rangeHierarchy_zero,anchoredDoubleOmegaStep,if_pos hf]
      simpa only [multipleSuccessorPower,Nat.cast_two,Nat.cast_one] using
        original_omega_times_two_successor_plus_double_omega hR ea
    · let p : O := 1+q
      have qa : q<a := (Order.lt_succ q).trans_le ua
      have pa : p<a := (one_add_le_next q).trans_lt ((epsilon_is_limit ea).isSuccPrelimit.succ_lt qa)
      have pp : 0<p := zero_lt_one.trans_le le_self_add
      have G : EpsilonBase (upperStages S f q) := upperStage_base hS hf q
      have H := anchored_double_omega_successor_coefficient hR (j:=1) (by decide) pp
        G (upperStage_eps hS hf q)
        (fun {x} ex px=>ih q (Order.lt_succ _) x ex ((le_add_self : q≤1+q).trans px.le)) ea pa
      rw [Order.succ_eq_add_one,←add_assoc,upperStages,rangeHierarchy_succ]
      change (R 1 a (multipleSuccessorPower a 2 1+a^(ω*2)*(p+1)) ↔
        a∈Set.range (S (upperStages S f q)))
      have eq : S (upperStages S f q)=anchoredDoubleOmegaRange (upperStages S f q) := by
        change anchoredDoubleOmegaStep (upperStages S f q)=_
        rw [anchoredDoubleOmegaStep,if_pos G]
      rw [eq]
      exact H
    · rw [upperStage_limit hS hf lim,one_add_of_omega0_le (omega0_le_of_isSuccLimit lim)]
      let A := multipleSuccessorPower a 2 1
      let B := a^(ω*2)
      let M := (isNormal_add_right A).comp (isNormal_mul_right (opow_pos ((ω:O)*2) (epsilon_pos ea)))
      have lo : a≤A := (epsilon_lt_multipleSuccessorPower ea (by decide : 0<(2:ℕ)) 1).le
      constructor
      · intro reach j ju
        have J : 1+j<u := (one_add_le_next j).trans_lt (lim.isSuccPrelimit.succ_lt ju)
        exact (ih j ju a ea (ju.le.trans ua)).mp
          (rowOne_between hR le_rfl (lo.trans le_self_add) (M.monotone J.le) reach)
      · intro all
        have above : a<A+B*u := by
          have h := M.strictMono (lim.bot_lt : (0:O)<u)
          change A+B*0<A+B*u at h
          rw [mul_zero,add_zero] at h
          exact lo.trans_lt h
        have L := M.map_isSuccLimit lim
        apply rowOne_right_at_limit hR le_rfl above (fun _ h=>L.isSuccPrelimit.lt_iff_exists_lt.mp h)
        intro x ax xu
        obtain ⟨j,ju,xj⟩ := (M.lt_iff_exists_lt lim).mp xu
        exact rowOne_between hR le_rfl ax (xj.le.trans (M.monotone (le_add_self : j≤1+j)))
          ((ih j ju a ea (ju.le.trans ua)).mpr (all j ju))

noncomputable def ownDoubleOmegaLimitRange (f : O→O) : O→O :=
  deriv (higherCarryDiag anchoredDoubleOmegaStep f)

theorem original_omega_times_two_successor_double_anchor (hR : presents (·≤1) true R) {a : O}
    (ea : (ω:O)^a=a) :
    R 1 a (a^(ω*2+1)+a^(ω*2+1)) ↔ a∈Set.range (ownDoubleOmegaLimitRange omegaTimesTwoSuccRange) := by
  have hS := anchoredDoubleOmegaStep_diagonal
  have hf := omegaTimesTwoSuccRange_base hR
  have H := anchored_original_double_omega_coefficient_phase hR a a ea le_rfl
  rw [one_add_of_omega0_le (omega_lt_of_epsilon ea).le,←opow_succ] at H
  simp only [multipleSuccessorPower,Nat.cast_two,Nat.cast_one,Order.succ_eq_add_one] at H
  rw [H,ownDoubleOmegaLimitRange,mem_range_deriv (higherCarryDiag_normal hS hf)]
  refine ⟨?_,fun e=>⟨0,e⟩⟩
  rintro ⟨i,e⟩
  have lo : a≤higherCarryDiag anchoredDoubleOmegaStep omegaTimesTwoSuccRange a :=
    (higherCarryDiag_normal hS hf).strictMono.le_apply
  exact le_antisymm (((upperStage_normal hS hf a).monotone zero_le).trans_eq e) lo

end LogicUnity.CrossRepo

#print axioms LogicUnity.CrossRepo.original_omega_times_two_successor_double_anchor
